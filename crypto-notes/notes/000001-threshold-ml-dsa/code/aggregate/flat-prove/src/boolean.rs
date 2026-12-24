//! The prover's slot circuit and witness, the sample of C1, link 1 and the Boolean half.
//! The slots follow moraine-flat.md, section 4. The Boolean half follows section 5, step 10, and "The Boolean half".
//! At category 1, section 7, step 10 applies.
//! The registered form follows moraine-flat-registered.md, section 3, step 13.
use crate::Signature;
use crate::SlotOracle;
use crate::writer::Writer;
use crate::writer::from_engine;
use crate::writer::to_engine;
use engine::boolean::circuit::Circuit;
use engine::boolean::circuit::Witness;
use engine::boolean::field::E;
#[cfg(not(feature = "gf192"))]
use engine::boolean::field::K;
use engine::boolean::field::eq_table;
use engine::boolean::linear_check::Link;
use engine::boolean::rounds;
use engine::boolean::rounds::Prepared;
use engine::boolean::rounds::ProverLink;
use engine::boolean::rounds::SlotSample;
use engine::boolean::slot;
use engine::boolean::tail::Tail;
#[cfg(not(feature = "gf192"))]
use engine::boolean::transcript::Challenger;
use engine::lattice::inner::ring_check::KeyRows;
use engine::lattice::inner::witness;
use flat_verify::boolean::fixed;
#[cfg(not(feature = "gf192"))]
use flat_verify::boolean::mu_value;
use flat_verify::claims::BitWeights;
use flat_verify::claims::Claim;
use flat_verify::link::BitClaim;
use flat_verify::mldsa::KEY_BYTES;
use flat_verify::planes;
#[cfg(not(feature = "gf128"))]
use flat_verify::registered::statement::PUBLIC_WORDS;
use rayon::prelude::*;

/// Returns the whole form's slot circuit and its layout (moraine-flat.md, section 4).
pub fn slot_circuit() -> (Circuit, slot::Layout) {
    let options = slot::SlotOptions::with_mu(fixed::BLOCK_AT);
    slot::slot_circuit_with(&[], &options)
}
/// Returns the registered form's slot circuit and its layout, with constant 0 at the message positions.
#[cfg(not(feature = "gf128"))]
pub fn registered_circuit() -> (Circuit, slot::Layout) {
    let options = slot::SlotOptions::with_tr(fixed::BLOCK_AT);
    let (mut c, layout) = slot::slot_circuit_with(&[], &options);
    // The message enters through public words, so the circuit's own constants there are cleared.
    for p in layout.public_lanes() {
        c.public_expr_mut(p).konst = 0
    }
    (c, layout)
}
/// The slot circuit, prepared for proving, with its layout. A prover makes it once.
#[derive(Clone)]
pub struct Slot {
    /// The circuit in the form that the prover of the Boolean half takes.
    pub prepared: Prepared,
    layout: slot::Layout,
}
/// Maps a point of the engine's field to the verifier's field E.
fn down(p: &[E]) -> Vec<flat_verify::e::E> {
    p.iter().map(|x| from_engine(*x)).collect()
}
/// Builds link 0 on the plane block, whose weight is eq at the word point times eq at the bit point.
fn on_block(link: &BitClaim) -> ProverLink {
    let up = |p: &[flat_verify::e::E]| p.iter().map(|x| to_engine(*x)).collect::<Vec<_>>();
    let bit = eq_table(&up(&link.bit));
    ProverLink {
        link: Link {
            tau: up(&link.slot),
            base: fixed::BLOCK_AT,
            log_len: planes::LOG_WORDS,
            value: to_engine(link.value),
        },
        m: eq_table(&up(&link.word)).par_iter().flat_map_iter(|w| bit.iter().map(move |b| *w * *b)).collect(),
        g: None,
    }
}
/// Makes the whole form's slot circuit, prepared for proving.
#[cfg(not(feature = "gf192"))]
impl Default for Slot {
    fn default() -> Self {
        let (circuit, layout) = slot_circuit();
        Self { prepared: Prepared::new(circuit), layout }
    }
}
impl Slot {
    /// Fills C1 for 2^n slots with signer j in slot j, or returns the index of a signature that the circuit refuses.
    #[cfg(not(feature = "gf192"))]
    pub fn witness(
        &self,
        n: usize,
        keys: &[&[u8; KEY_BYTES]],
        mu: &[[u8; 64]],
        signatures: &[&Signature],
    ) -> Result<SlotOracle, usize> {
        self.fill(n, keys, |rows, order, circuit, words| {
            witness::build_pairs(rows, order, signatures, mu, circuit, &self.layout, words)
        })
    }
    /// Makes the registered form's slot circuit, prepared with its message positions as public words.
    #[cfg(not(feature = "gf128"))]
    pub fn registered() -> Self {
        let (circuit, layout) = registered_circuit();
        Self { prepared: Prepared::with_public(circuit, layout.public_lanes()), layout }
    }
    /// Returns a copy of the registered form's circuit that holds the public words of one message.
    #[cfg(not(feature = "gf128"))]
    pub fn with_public(&self, public: &[u64; PUBLIC_WORDS]) -> Self {
        let mut slot = self.clone();
        slot.prepared.set_public(public);
        slot
    }
    /// Fills C1 as `witness` does, for the registered form's circuit on the formatted message.
    #[cfg(not(feature = "gf128"))]
    pub fn witness_registered(
        &self,
        n: usize,
        keys: &[&[u8; KEY_BYTES]],
        message: &[u8],
        signatures: &[&Signature],
    ) -> Result<SlotOracle, usize> {
        self.fill(n, keys, |rows, order, circuit, words| {
            witness::build(rows, order, signatures, message, circuit, &self.layout, words)
        })
    }
    /// Runs a builder of slot words on the keys' rows, with signer j in slot j.
    fn fill<T>(
        &self,
        n: usize,
        keys: &[&[u8; KEY_BYTES]],
        build: impl FnOnce(&[KeyRows], &[usize], &Circuit, &mut Witness) -> Result<T, usize>,
    ) -> Result<SlotOracle, usize> {
        let rows: Vec<KeyRows> = keys.par_iter().map(|k| KeyRows::from_pk(k)).collect();
        let order: Vec<usize> = (0..keys.len()).collect();
        let circuit = &self.prepared.circuit;
        let mut words = Witness::new(n, circuit.log_words());
        build(&rows, &order, circuit, &mut words)?;
        Ok(SlotOracle { words, block_at: self.layout.plane_base })
    }
    /// Proves the registered form's Boolean half for s signers, with link 0 and the sample.
    /// Returns the claim that the opening proves.
    #[cfg(not(feature = "gf128"))]
    pub fn prove_registered(
        &self,
        tr: &mut Writer,
        c1: &SlotOracle,
        tail: &Tail,
        s: usize,
        link: &BitClaim,
        sample: (SlotSample, Vec<E>),
    ) -> Claim {
        self.half(tr, c1, tail, s, vec![on_block(link)], Some(sample)).0
    }
    /// Computes the tail of C1 over the circuit's used words, which the sample and the Boolean half take.
    pub fn tail(&self, c1: &SlotOracle) -> Tail {
        Tail::of(&c1.words, &self.prepared.circuit.used)
    }
    /// Draws the sample's point (p1s, p1w) and writes its value v1. The result goes on to the Boolean half.
    #[cfg(not(feature = "gf128"))]
    pub fn sample(&self, tr: &mut Writer, c1: &SlotOracle, tail: &Tail) -> (SlotSample, Vec<E>) {
        rounds::prove_sample(&self.prepared, &c1.words, tail, tr)
    }
    /// Proves link 1 on the digests μ and the whole form's Boolean half.
    /// Returns the claim that the opening proves, with the column table.
    #[cfg(not(feature = "gf192"))]
    pub fn prove(
        &self,
        tr: &mut Writer,
        c1: &SlotOracle,
        tail: &Tail,
        mu: &[[u8; 64]],
        link: &BitClaim,
        sample: Option<(SlotSample, Vec<E>)>,
    ) -> (Claim, Vec<E>) {
        // In the whole forms at category 1 a nonce precedes cs and cw (moraine-flat.md, section 7, step 10).
        #[cfg(feature = "gf128")]
        tr.grind(flat_verify::pins::GRIND_MU);
        let (slot, word) = (tr.challenges(c1.words.n), tr.challenges(fixed::MU_LOG_WORDS));
        // Link 1 weighs bit b of word i with eq(cw, i) X^b.
        let on_mu = ProverLink {
            m: eq_table(&word).iter().flat_map(|w| (0..64).map(move |b| *w * K(1 << b))).collect(),
            link: Link {
                value: to_engine(mu_value(mu, &down(&slot), &down(&word))),
                tau: slot,
                base: fixed::MU_AT,
                log_len: fixed::MU_LOG_WORDS,
            },
            g: None,
        };
        self.half(tr, c1, tail, mu.len(), vec![on_block(link), on_mu], sample)
    }
    /// Runs the Boolean half on the given links and, if present, the sample.
    /// Returns its claim on C1 and the column table.
    fn half(
        &self,
        tr: &mut Writer,
        c1: &SlotOracle,
        tail: &Tail,
        s: usize,
        links: Vec<ProverLink>,
        sample: Option<(SlotSample, Vec<E>)>,
    ) -> (Claim, Vec<E>) {
        // In the whole forms at category 1 the Boolean half runs over E_2, with U in place of Y (moraine-flat.md, section 7).
        // The map makes each round's messages those of the same round over E_2.
        #[cfg(feature = "gf128")]
        let skip_pow = {
            tr.set_map([0, 1]);
            tr.grind_next(flat_verify::pins::GRIND_ZEROCHECK);
            flat_verify::pins::GRIND_SKIP
        };
        #[cfg(not(feature = "gf128"))]
        let skip_pow = 0;
        let options = rounds::Options { skip_pow, log_row: fixed::LOG_WORDS };
        let end =
            rounds::prove_with_tail(&self.prepared, &c1.words, tail, sample, links, options, Some(s), tr);
        let c = end.claim;
        let claim = Claim {
            slot: down(&c.out),
            word: down(&c.p_j),
            bits: BitWeights::Eq(down(&c.p_s)),
            value: from_engine(c.value),
        };
        (claim, end.col_table)
    }
}
