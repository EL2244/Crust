//! The commitment, the ring switch and the opening of the whole forms at category 1, whose coins lie in the
//! subfield of two words. They are the outer proof's, run over that field: moraine-flat.md, section 7,
//! steps 1, 2 and 11, with aggregate-proof-system.md, section 7, step 4 and section 7.3.
use super::Prover as Aggregator;
use super::Stage;
use super::link_to_primes;
use crate::SlotOracle;
use crate::primes::Digested;
use crate::writer::Writer;
use crate::writer::from_engine;
use aggregate_verify::outer::shared as outer;
use engine::boolean::field::E;
use engine::boolean::transcript::Outer;
use flat_verify::claims::Claim;
use flat_verify::pins::GRIND_EACH;
use flat_verify::pins::Pin;
use flat_verify::statement::Statement;
use flat_verify::transcript::down;
use rayon::prelude::*;
use two::outer::field::E as E2;
use two::outer::layout::Layout;
use two::outer::open_outer;
use two::outer::opening;
use two::outer::params;
use two::outer::pool::Buf;
use two::outer::simd::E8;
use two::outer::transcript::Prover;
use two::outer::transcript::ProverGrind;
use two::outer::weight_outer;

/// The outer proof's transcript, seen as the engine's, with the map `lam_rho` of the current coin `rho` and the
/// grinding value that Stage::Started named.
struct Framed(Prover, outer::Projection, Option<u32>);
impl Outer for Framed {
    fn send(&mut self, w: &[u64]) {
        self.0.send(w)
    }
    fn word(&mut self) -> u64 {
        self.0.chal_k()
    }
    fn nonce(&mut self, grind: u32) {
        if self.2.take_if(|idle| *idle == grind).is_none() {
            return self.0.nonce(grind as usize);
        }
        self.0.pack_nonce(0, outer::width(grind));
        self.0.d.absorb(0);
        self.0.d.grind_ok(grind as usize);
    }
    // `emb` of aggregate-proof-system.md, section 1.
    fn embed(&self, z: [u64; 2]) -> E {
        E(outer::embed(z))
    }
    fn set_map(&mut self, rho: [u64; 2]) {
        self.1 = outer::Projection::new(rho)
    }
    fn project(&self, e: E) -> [u64; 2] {
        self.1.of(e.0)
    }
    fn into_any(self: Box<Self>) -> Box<dyn core::any::Any> {
        self
    }
}
/// C1 in the order of the commitment, with its tree and the points and halves of its first fold.
struct Committed {
    /// The layout and the levels of the opening.
    params: params::Params,
    /// The table `W`: word `i` of slot `j0 + 2^lo j1` at entry `j0 + 2^lo i + 2^(lo+13) j1`.
    words: Vec<u64>,
    /// The tree of level 0.
    tree: opening::Committed,
    /// The points and halves drawn and sent after the root.
    first: open_outer::First,
}
/// The opening's parameters: `mu = n + 13` variables, the zero columns cut, and the levels of the pin.
fn params(pin: &Pin, slots: usize) -> params::Params {
    let (mu, rows) = (pin.n + pin.form.log_words(), pin.log_rows());
    let level =
        |[k, rate, grind, t]: outer::Shape| params::Level { k, rate, fam: vec![0; t], grind, ecap: 0 };
    params::Params {
        lay: Layout {
            mu,
            // The opening computes with mu and cut alone. The next five need only pass `Layout::valid`.
            lu: 3,
            nb: 0,
            na: 0,
            mi: 5,
            sl: 6,
            // Columns from ceil(s' / 2^lo) on are zero and are not sent.
            cut: (1 << mu) - (pin.columns(slots) << rows),
        },
        levels: pin.shapes().into_iter().map(level).collect(),
        format: params::ProofFormat::Outer(params::Frame { class: pin.byte, gm: 1 }),
    }
}
/// Starts the transcript, commits C1 and sends the halves at the first points (section 7, steps 1 and 2).
fn commit(
    pin: &Pin,
    st: &Statement,
    counter: u64,
    c1: &SlotOracle,
    idle: Option<u32>,
) -> (Writer, Committed) {
    let (n, low, params) = (pin.n, pin.opening.row_slot_bits, params(pin, st.slots()));
    let mut words = vec![0; c1.words.data.len()];
    // The slot oracle lists word by word, 2^n slots each; column j takes slots j 2^lo to (j + 1) 2^lo - 1.
    let used = words.par_chunks_mut(1 << pin.log_rows()).take(pin.columns(st.slots()));
    used.enumerate().for_each(|(j, column)| {
        for (to, word) in column.chunks_mut(1 << low).zip(c1.words.data.chunks(1 << n)) {
            to.copy_from_slice(&word[j << low..][..1 << low])
        }
    });
    // The key st and the known words come first, then the prover's counter.
    let mut tr = Prover::keyed(pin.byte, false, &st.words());
    tr.send(&[counter]);
    let tree = opening::commit(&params, &words, &mut tr);
    let first = open_outer::first(&params, &words, &mut tr);
    let framed = Framed(tr, outer::Projection::new([0; 2]), idle);
    (Writer::over(Box::new(framed), GRIND_EACH), Committed { params, words, tree, first })
}
/// Runs the ring switch and the opening of section 7, step 11, and returns the words of the proof.
///
/// `slices` holds the claim's value on each of the 64 bits of a word.
fn open(tr: Writer, pin: &Pin, c: Committed, claim: &Claim, slices: &[E]) -> Vec<u64> {
    let outer = tr.into_outer().expect("a transcript over the outer one");
    let mut tr = outer.into_any().downcast::<Framed>().expect("the transcript that commit made").0;
    let slices: Vec<E2> = slices.iter().map(|x| E2(down(from_engine(*x)))).collect();
    tr.send_list(&slices);
    tr.pow(weight_outer::SWITCH_COINS);
    let delta = tr.chals(weight_outer::SWITCH_COINS);
    // rp = zo[0..lo] || pj || zo[lo..n], the point in the commitment's order.
    let (low, high) = claim.slot.split_at(pin.opening.row_slot_bits);
    let point: Vec<E2> = [low, &claim.word, high].concat().into_iter().map(|x| E2(down(x))).collect();
    let mut weight = Buf::<E8>::pooled(c.words.len() / 8);
    weight_outer::switch(&point, &delta, &mut weight);
    open_outer::open(&c.params, c.tree, &c.words, &mut weight, c.first, &mut tr);
    tr.into_outer_words()
}
impl Aggregator {
    /// Proves a whole form at category 1 and returns the words of the proof (moraine-flat.md, section 7).
    ///
    /// `tamper` sees C1 after its commitment.
    pub(super) fn prove(
        &self,
        st: &Statement,
        counter: u64,
        mut c1: SlotOracle,
        digested: &Digested,
        tamper: &dyn Fn(Stage),
    ) -> Vec<u64> {
        let pin = st.pin;
        let mut idle = None;
        tamper(Stage::Started(&mut idle));
        let (mut tr, committed) = commit(pin, st, counter, &c1, idle);
        tamper(Stage::Committed(&mut c1));
        let tail = self.slot.tail(&c1);
        let bits = link_to_primes(&mut tr, st, &c1, digested);
        let (claim, mut slices) = self.slot.prove(&mut tr, &c1, &tail, st.mu, &bits, None);
        tamper(Stage::Sliced(&claim, &mut slices));
        open(tr, pin, committed, &claim, &slices)
    }
}
