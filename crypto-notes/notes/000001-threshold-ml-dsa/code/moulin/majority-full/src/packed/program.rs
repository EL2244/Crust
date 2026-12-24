//! The program of a packed batch. Each party of S runs the majority Moulin batch program on its shares of the
//! working values, which all of S hold as packed values of degree f + κ - 1. Each signer runs a second
//! program on its shares of the output values, which the signers W hold at degree f. Each value that the
//! first program reveals hides under a full-degree mask of its own, with no pad (PackedReveal, section 3 of
//! the packed form), and returned shares enter as received values or new wires. The second program reveals
//! u' less output masks, under pads over the dealers. The coordinator runs both programs with no shares.
use super::check::Own;
use super::claims::Reveals;
use super::deal::hidden_place;
use super::reveal::{Kind, Reveal};
use crate::engine::check::fit_sum;
use crate::field::{Element, Fp, Fq, Kp, Kq};
use crate::program::{By, Dealt, Program, Wire, Wires};
use crate::secret::{Secret, Tidy};

/// Where the full-degree masks and the dealt values of a packed batch lie.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Layout {
    /// The slots `k` of each packed value, and the number of attempts K of the batch.
    pub k: usize,
    pub attempts: usize,
    /// The outputs of each dealing of the mask deal, and its number of dealings in the mixing section and in
    /// the tied section of unpacking masks.
    pub width: usize,
    pub mixing: usize,
    pub tied: usize,
    /// The number of unpacking masks of the nonce masks x̂ of all rounding pairs, which come first in the
    /// tied section.
    pub cx: usize,
    /// The number of full-degree masks, of all working values modulo P and of all output values modulo P.
    pub covers: usize,
    pub plain: usize,
    pub kept: usize,
    /// The number of sources a of signs, which come first among the working values after the mixing region.
    pub signs: usize,
}

impl Layout {
    /// The working values of the mixing region, which come first in the working deal.
    pub fn mixing_values(&self) -> usize {
        self.width * self.mixing
    }

    /// The output values of the tied region, which come first in the output deal.
    pub fn tied_values(&self) -> usize {
        self.width * self.k * self.tied
    }

    /// The number of the first zero mask, after the mixing and tied sections.
    pub fn first_zero(&self) -> usize {
        self.width * (self.mixing + self.tied)
    }

    /// The number of the first Keep mask, after the masks of the nonce masks.
    pub fn first_tie(&self) -> usize {
        self.width * self.mixing + self.cx
    }
}

/// How the values of an opening that this program named end once its round is received. The type has unused
/// bytes, so its lists are `Tidy`.
#[derive(Clone, Copy, Debug)]
enum Ends {
    /// A square: the root enters as a received value, and its inverse `delta` enters as a wire of its own.
    Roots,
    /// A product returned to S, which enters as received.
    Receives,
    /// A mixed product returned to S, which enters as received and is added to its mask, at these wires of
    /// `wide`.
    Mixed(Wires),
    /// Values in the common part from an opening of the majority Moulin program with no products, which the program
    /// keeps by their place.
    Bits,
    /// Nonce values returned to W, which are added to the output values that their unpacking masks hide, as
    /// the output of this number.
    Kept(usize),
    /// Keep values in the common part, which are added to the hidden output values, as the output of this
    /// number.
    Clear(usize),
}

/// The program of a packed batch at a party of S, or at the coordinator.
pub struct Packed {
    /// The majority Moulin program on the working values over S, and the second program on the output values over W.
    pub wide: Program,
    pub summed: Program,
    pub layout: Layout,
    /// The party's shares of the full-degree masks. It is empty at the coordinator and at a party outside S.
    covers: Secret<Vec<Fp>>,
    /// A signer's shares of the output values modulo q. It is empty at a helper and at the coordinator.
    pub kept_q: Secret<Vec<Fq>>,
    /// A signer's shares of the output values modulo P in the second program's order, kept once the check
    /// takes that program.
    kept: Secret<Vec<Fp>>,
    /// The zero masks and Keep masks taken so far, and one bit for each mask of the mixing and tied sections,
    /// set once it has served, since a mask hides one revealed value alone.
    zeros: usize,
    ties: usize,
    served: Vec<u64>,
    /// All openings that this program named, in order: the first place of their values among the revealed
    /// values of `wide`, the opening, and how it ends. Those from `next` on wait for the next round.
    named: Tidy<(usize, Reveal, Ends)>,
    /// The next named opening to schedule, and the openings of the round in transit, with the first place of
    /// their values.
    next: usize,
    in_transit: Tidy<(usize, Reveal, Ends)>,
    /// The number of values of `wide` received so far.
    places: usize,
    /// All openings in the order revealed, for the check.
    pub reveals: Vec<Reveal>,
    /// The shares returned to S and to W, in the order of rounds, which the Comb sums of the check read.
    pub given: Secret<Vec<Fp>>,
    pub given_kept: Secret<Vec<Fp>>,
    /// The inverse root of each square, as wires of `wide`, once round 3 is received.
    pub delta: Wires,
    /// The values returned in the common part for openings of the majority Moulin program with no products, by their
    /// first place among the revealed values of `wide`, with `k` values for each revealed value.
    clear: Vec<(usize, Vec<Fp>)>,
    /// The outputs on W of this program's openings, by number, once their rounds are received.
    outs: Vec<Wires>,
    /// The coordinator's interpolated values of each opening, by the first place of its values, once its
    /// round is received.
    reads: Vec<(usize, Vec<Fp>)>,
    /// A party's shares of each opening's output, in the order revealed. A square has the root of each value
    /// and then its inverse. Values returned to W or in the common part have `k` values each, slot s of value
    /// p at k p + s. Other openings have one value each. The coordinator holds none.
    pub outputs: Vec<Secret<Vec<Fp>>>,
    /// Whether the check has closed both programs, after which no opening is scheduled.
    closed: bool,
}

impl Packed {
    /// The programs of a party on its shares of the working values, the output values and the full-degree
    /// masks, each in the order of the deal. The coordinator, or a party that holds none of them, passes
    /// empty vectors. The majority Moulin program takes the sources a of the squares first, so the mixing region of
    /// the working values and the tied region of the output values go last.
    pub fn new(
        layout: Layout,
        plain: Secret<Vec<Fp>>,
        kept: Secret<Vec<Fp>>,
        kept_q: Secret<Vec<Fq>>,
        covers: Secret<Vec<Fp>>,
        room: usize,
    ) -> Self {
        let wide = if plain.is_empty() {
            Program::public(layout.signs, [layout.plain, 0], room)
        } else {
            Program::new(last_first(&plain, layout.mixing_values()), layout.signs, [layout.plain, 0], room)
        };
        drop(plain);
        let summed = if kept.is_empty() {
            Program::public(0, [0, layout.kept], room)
        } else {
            Program::new(last_first(&kept, layout.tied_values()), 0, [0, layout.kept], room)
        };
        drop(kept);
        let mut packed = Self {
            wide,
            summed,
            layout,
            covers,
            kept_q,
            kept: Secret::default(),
            zeros: 0,
            ties: 0,
            served: vec![0; layout.first_zero().div_ceil(64)],
            named: Tidy::new(),
            next: 0,
            in_transit: Tidy::new(),
            places: 0,
            reveals: Vec::new(),
            given: Secret::default(),
            given_kept: Secret::default(),
            delta: Wires::dealt(0..0),
            clear: Vec::new(),
            outs: Vec::new(),
            reads: Vec::new(),
            outputs: Vec::new(),
            closed: false,
        };
        // The majority Moulin program first reveals the squares of the sources of signs, each under a zero mask.
        let covers = packed.take(layout.signs, false);
        packed.named.push((0, Reveal { kind: Kind::Square, covers }, Ends::Roots));
        packed
    }

    /// The next zero masks, or the next Keep masks, by number.
    fn take(&mut self, count: usize, ties: bool) -> Vec<u32> {
        let first =
            if ties { self.layout.first_tie() + self.ties } else { self.layout.first_zero() + self.zeros };
        let end = if ties { self.layout.first_zero() } else { self.layout.covers };
        assert!(first + count <= end, "the covers deal gave this many covers");
        if ties {
            self.ties += count;
        } else {
            self.zeros += count;
        }
        let mut numbers = Vec::with_capacity(count);
        for i in 0..count {
            numbers.push((first + i) as u32);
        }
        numbers
    }

    /// Marks masks of the mixing and tied sections as served. A second use panics.
    fn serve_once(&mut self, covers: &[u32]) {
        for i in 0..covers.len() {
            let number = covers[i] as usize;
            assert!(number < self.layout.first_zero(), "a cover of a mixing or tied section");
            let (word, bit) = (number / 64, 1u64 << (number % 64));
            assert!(self.served[word] & bit == 0, "a cover serves once");
            self.served[word] |= bit;
        }
    }

    /// Whether the mask of this number has served an opening. Only masks of the mixing and tied sections are
    /// marked.
    pub fn served(&self, number: u32) -> bool {
        let number = number as usize;
        number < self.layout.first_zero() && self.served[number / 64] & (1u64 << (number % 64)) != 0
    }

    /// The output values that the unpacking masks at these numbers hide, as wires of the second program: slot
    /// s of value p at place k p + s.
    pub fn hidden(&mut self, covers: &[u32]) -> Wires {
        let (k, width, mixing) = (self.layout.k, self.layout.width, self.layout.mixing);
        let first = self.layout.kept - self.layout.tied_values();
        let mut wires = Vec::with_capacity(k * covers.len());
        for p in 0..covers.len() {
            let number = covers[p] as usize;
            assert!(
                number >= self.layout.mixing_values() && number < self.layout.first_zero(),
                "a tied cover hides kept values"
            );
            for s in 0..k {
                wires.push(Wire((first + hidden_place(width, k, mixing, number, s)) as u32));
            }
        }
        self.summed.list(&wires)
    }

    /// A mixed product: the products of pairs, with no mask, revealed under the mixing masks at these
    /// numbers, which are also the places of the product masks among the working values. It returns each mask
    /// plus the value that the coordinator returns, which waits for the round.
    pub fn mixed(&mut self, pairs: [Wires; 2], at: &[u32]) -> Wires {
        self.serve_once(at);
        let places = self.wide.reveal_products(pairs, None, at.len());
        let first = self.layout.plain - self.layout.mixing_values();
        let mut masks = Vec::with_capacity(at.len());
        for i in 0..at.len() {
            assert!(
                (at[i] as usize) < self.layout.mixing_values(),
                "a mixing cover lies in the mixing region"
            );
            masks.push(Wire((first + at[i] as usize) as u32));
        }
        let masks = self.wide.list(&masks);
        self.named.push((
            places.start,
            Reveal { kind: Kind::Mixed, covers: at.to_vec() },
            Ends::Mixed(masks),
        ));
        self.wide.unmasked(masks, &places)
    }

    /// The nonce: the products of pairs revealed under the unpacking masks of x̂ at these numbers, with the
    /// values returned to W. It returns the number of its output, which `on_w` gives once the round is
    /// received, and the first place of its values, by which the coordinator reads them.
    pub fn nx(&mut self, pairs: [Wires; 2], at: &[u32]) -> (usize, usize) {
        for i in 0..at.len() {
            let number = at[i] as usize;
            assert!(
                number >= self.layout.mixing_values() && number < self.layout.first_tie(),
                "nx hides under covers of cx"
            );
        }
        self.serve_once(at);
        let places = self.wide.reveal_products(pairs, None, at.len());
        let number = self.outs.len();
        self.outs.push(Wires::dealt(0..0));
        self.named.push((places.start, Reveal { kind: Kind::Nx, covers: at.to_vec() }, Ends::Kept(number)));
        (number, places.start)
    }

    /// A Keep: values revealed under the next Keep masks, which return in the common part. It returns the
    /// number of its output, each hidden output value plus its value from the common part, which `on_w` gives
    /// once the round is received.
    pub fn tie(&mut self, x: Wires) -> usize {
        let covers = self.take(x.len(), true);
        self.serve_once(&covers);
        let places = self.wide.reveal(x);
        let number = self.outs.len();
        self.outs.push(Wires::dealt(0..0));
        self.named.push((places.start, Reveal { kind: Kind::Tie, covers }, Ends::Clear(number)));
        number
    }

    /// The output on W of the opening of this number: slot s of value p at place k p + s of the second
    /// program.
    pub fn on_w(&self, number: usize) -> Wires {
        assert!(!self.outs[number].is_empty(), "an output on W comes with the reply to its round");
        self.outs[number]
    }

    /// The values in the common part of an opening with no products, from this first place among the revealed
    /// values: slot s of value p at place k p + s.
    pub fn clear_at(&self, place: usize) -> &[Fp] {
        let mut i = 0;
        while i < self.clear.len() && self.clear[i].0 != place {
            i += 1;
        }
        assert!(i < self.clear.len(), "a reveal with no products came back in clear at this place");
        &self.clear[i].1
    }

    /// The coordinator's interpolated values of the opening at this first place: slot s of value p at place k
    /// p + s. A party reads none.
    pub fn read_at(&self, place: usize) -> Vec<Fp> {
        let mut i = 0;
        while i < self.reads.len() && self.reads[i].0 != place {
            i += 1;
        }
        if i < self.reads.len() { self.reads[i].1.clone() } else { Vec::new() }
    }
}

impl Packed {
    /// The check's own dealt values once the last opening is received, for its sizes k1 and k2. First come
    /// 32 + 16 k1 + 16 k2 output values of the second program (the coins γ_c, ς, γ'_c and γ''_c, the masks of
    /// the first fold, the pair (x'_0, y'_0) and the masks of the second fold), then the next 16 working
    /// values (x_0 and y_0), then the last 16 output values modulo q (γ_q). A helper holds no output values,
    /// and the coordinator holds none at all.
    pub fn take_check(&mut self, [k1, k2]: [usize; 2]) -> Own {
        let own = self.summed.take(Dealt::Kept, 32 + 16 * k1 + 16 * k2);
        let wide = self.wide.take(Dealt::Plain, 16);
        let q = self.kept_q.len();
        let rq = Secret::new(if q < 16 { Vec::new() } else { self.kept_q[q - 16..].to_vec() });
        (self.summed.points_at(own), self.wide.points_at(wide), rq)
    }

    /// The three Comb sums of the check's opening step: of all working values and the shares returned to S on
    /// `r0`, of all output values and the shares returned to W on `r0`, and of the output values modulo q
    /// except γ_q on `rq`. Each takes the last extension element of its values as its blind, and all values
    /// before it in the order of the deal, with the returned shares in the order of rounds. A helper has the
    /// first sum alone, and the coordinator none.
    pub fn fits(&self, r0: Kp, rq: Kq) -> [Secret<Vec<u8>>; 3] {
        let mut out = [Secret::default(), Secret::default(), Secret::default()];
        let plain = self.wide.plain();
        if plain.is_empty() {
            return out;
        }
        // The program holds the working values after the mixing region first, and the blind ends them.
        let rest = plain.len() - self.layout.mixing_values();
        let first = in_order(&plain[rest..], &plain[..rest - Kp::DEGREE], &self.given);
        out[0] = fit_sum(r0, &first, &plain[rest - Kp::DEGREE..rest]);
        if self.kept_q.is_empty() {
            return out;
        }
        let kept = if self.kept.is_empty() {
            self.summed.points_at(Wires::dealt(0..self.layout.kept))
        } else {
            self.kept.clone()
        };
        // The second program holds the output values after the tied region first, and the blind ends them.
        let rest = kept.len() - self.layout.tied_values();
        let first = in_order(&kept[rest..], &kept[..rest - Kp::DEGREE], &self.given_kept);
        out[1] = fit_sum(r0, &first, &kept[rest - Kp::DEGREE..rest]);
        let q = &self.kept_q[..self.kept_q.len() - 16];
        out[2] = fit_sum(rq, &q[..q.len() - Kq::DEGREE], &q[q.len() - Kq::DEGREE..]);
        out
    }

    /// Starts the packed check at each party once `take_check` has run. No opening of either program waits,
    /// and the first program has taken each Keep mask and each zero mask that the deal gave for an opening.
    /// The blind and the mixing region of the working values serve the Comb sum and the masks of the mixed
    /// products, and the blind and the tied region of the output values serve the Comb sums and the hidden
    /// values. They are read by place, so they count as taken here. Each program must then have taken each of
    /// its values, as the majority Moulin check requires, and no later opening is scheduled.
    pub fn close(&mut self) {
        assert!(
            self.next == self.named.len() && self.in_transit.is_empty(),
            "no reveal of the packed batch waits"
        );
        // The deal gives 242 Keep masks for each group of `k` attempts. The rest of the tied section pads it
        // to whole dealings and serves no opening.
        let groups = self.layout.attempts.div_ceil(self.layout.k);
        assert!(self.ties == 242 * groups, "each cover of a tie has served");
        assert!(self.zeros == self.layout.covers - self.layout.first_zero(), "each zero cover has served");
        let _ = self.wide.take(Dealt::Plain, Kp::DEGREE + self.layout.mixing_values());
        let _ = self.summed.take(Dealt::Kept, Kp::DEGREE + self.layout.tied_values());
        let _ = (self.wide.closed(), self.summed.closed());
        self.closed = true;
    }

    /// The second program, for weighing the check's second part, once `close` has run. The packed program
    /// keeps an empty one in its place, and keeps the output shares for the Comb sums.
    pub fn take_summed(&mut self) -> Program {
        self.kept = self.summed.points_at(Wires::dealt(0..self.layout.kept));
        core::mem::replace(&mut self.summed, Program::public(0, [0, 0], 0))
    }
}

/// What the first part of the check reads of each opening, on a party's shares. Opening 0 holds the squares,
/// and the openings follow the forms of the majority Moulin program one for one.
impl Reveals for Packed {
    fn reveals(&self) -> usize {
        self.reveals.len()
    }

    fn kind(&self, reveal: usize) -> Kind {
        self.reveals[reveal].kind
    }

    fn values(&self, reveal: usize) -> usize {
        self.reveals[reveal].len()
    }

    fn pairs(&self, reveal: usize) -> usize {
        self.wide.per(reveal)
    }

    fn pair(&self, reveal: usize, p: usize, side: usize, i: usize) -> Fp {
        self.wide.product(reveal, i, p)[side]
    }

    fn v(&self, reveal: usize, i: usize) -> Fp {
        self.wide.added_at(reveal, i)
    }

    /// A helper holds no outputs on W and reads 0 for them. The check's target z is whole only at a signer.
    fn out(&self, reveal: usize, i: usize) -> Fp {
        if i < self.outputs[reveal].len() { self.outputs[reveal][i] } else { Fp::ZERO }
    }
}

/// Concatenates three runs of values.
fn in_order(first: &[Fp], second: &[Fp], third: &[Fp]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(Vec::with_capacity(first.len() + second.len() + third.len()));
    out.extend_from_slice(first);
    out.extend_from_slice(second);
    out.extend_from_slice(third);
    out
}

/// The values from `first` on, then those before it.
fn last_first(values: &[Fp], first: usize) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(Vec::with_capacity(values.len()));
    out.extend_from_slice(&values[first..]);
    out.extend_from_slice(&values[..first]);
    out
}

impl Packed {
    /// The openings that wait for the next round, with the party's entry: the value of each relation on its
    /// shares less its full-degree mask's share, as in PackedReveal. The majority Moulin program's own relations
    /// take the next zero masks, as masked products if they have products, and as values returned in the
    /// common part if not. The entry is empty at a party with no shares.
    pub fn schedule(&mut self) -> (Vec<Reveal>, Secret<Vec<Fp>>) {
        assert!(!self.closed, "no reveal starts once the check has closed the programs");
        let forms = self.wide.forms_waiting();
        let (mut reveals, mut place) = (Vec::with_capacity(forms.len()), self.places);
        for f in 0..forms.len() {
            let [len, products] = forms[f];
            // The openings that this program named go out in the order named, since their places rise.
            let named = self.next < self.named.len() && self.named[self.next].0 == place;
            let (reveal, ends) = if named {
                self.next += 1;
                (self.named[self.next - 1].1.clone(), self.named[self.next - 1].2)
            } else if products > 0 {
                (Reveal { kind: Kind::Masked, covers: self.take(len, false) }, Ends::Receives)
            } else {
                (Reveal { kind: Kind::Good, covers: self.take(len, false) }, Ends::Bits)
            };
            assert!(reveal.len() == len, "a reveal names one cover for each value");
            self.in_transit.push((place, reveal.clone(), ends));
            reveals.push(reveal);
            place += len;
        }
        let claims = self.wide.outbound();
        let mut entry = Secret::new(Vec::with_capacity(claims.len()));
        if !claims.is_empty() {
            clearing!({
                for s in 0..reveals.len() {
                    for v in 0..reveals[s].len() {
                        let at = entry.len();
                        entry.push(claims[at] - self.covers[reveals[s].covers[v] as usize]);
                    }
                }
            });
        }
        (reveals, entry)
    }

    /// Takes what the round of the scheduled openings returned: the party's shares returned to S and to W,
    /// each filled with 0 where the party gets none, the values in the common part, and at the coordinator
    /// the interpolated values of each opening. A party that gets no shares on a side passes an empty vector.
    /// It passes the values to the first program, and forms `delta` and the outputs on W.
    pub fn receive(&mut self, to_s: &[Fp], to_w: &[Fp], clear: &[Fp], reads: &[Vec<Fp>]) {
        let (in_transit, k) = (core::mem::take(&mut self.in_transit), self.layout.k);
        let (mut s, mut w, mut c, mut total) = (0, 0, 0, 0);
        let mut values = Secret::new(Vec::new());
        let mut later = Tidy::new();
        for i in 0..in_transit.len() {
            let (place, n, ends) = (in_transit[i].0, in_transit[i].1.len(), in_transit[i].2);
            match ends {
                Ends::Roots => {
                    values.extend_from_slice(&part(to_s, s, n));
                    later.push((ends, s + n, n, i));
                    s += 2 * n;
                }
                Ends::Receives | Ends::Mixed(_) => {
                    values.extend_from_slice(&part(to_s, s, n));
                    later.push((ends, s, n, i));
                    s += n;
                }
                Ends::Kept(_) => {
                    values.extend_from_slice(&vec![Fp::ZERO; n]);
                    later.push((ends, w, k * n, i));
                    w += k * n;
                }
                Ends::Clear(_) => {
                    values.extend_from_slice(&vec![Fp::ZERO; n]);
                    later.push((ends, c, k * n, i));
                    c += k * n;
                }
                Ends::Bits => {
                    values.extend_from_slice(&vec![Fp::ZERO; n]);
                    self.clear.push((place, clear[c..c + k * n].to_vec()));
                    later.push((ends, c, k * n, i));
                    c += k * n;
                }
            }
            if i < reads.len() {
                self.reads.push((place, reads[i].clone()));
            }
            total += n;
        }
        assert!(c == clear.len(), "each value in clear belongs to a reveal");
        assert!(
            (to_s.is_empty() || s == to_s.len()) && (to_w.is_empty() || w == to_w.len()),
            "each share belongs to a reveal"
        );
        self.wide.receive(&values);
        self.places += total;
        // Only a party of S holds shares of the masks, and only such a party keeps outputs.
        let holds = !self.covers.is_empty();
        let first = self.outputs.len();
        for _ in 0..in_transit.len() {
            self.outputs.push(Secret::default());
        }
        for j in 0..later.len() {
            let (ends, at, count, i) = later[j];
            let covers = &in_transit[i].1.covers;
            match ends {
                Ends::Roots => {
                    let delta = part(to_s, at, count);
                    self.delta = self.wide.given(count, if holds { &delta } else { &delta[..0] });
                    if holds {
                        self.outputs[first + i] = Secret::new(to_s[at - count..at + count].to_vec());
                    }
                }
                Ends::Receives => {
                    if holds {
                        self.outputs[first + i] = Secret::new(to_s[at..at + count].to_vec());
                    }
                }
                Ends::Mixed(masks) => {
                    let mut out = self.wide.points_at(masks);
                    for v in 0..out.len() {
                        out[v] = out[v] + to_s[at + v];
                    }
                    self.outputs[first + i] = out;
                }
                Ends::Bits => {
                    if holds {
                        self.outputs[first + i] = Secret::new(clear[at..at + count].to_vec());
                    }
                }
                Ends::Kept(number) => {
                    let points = part(to_w, at, count);
                    let given =
                        self.summed.given(count, if to_w.is_empty() { &points[..0] } else { &points });
                    let hidden = self.hidden(covers);
                    self.outs[number] = self.summed.combine(hidden, Fp::ONE, given, Fp::ONE);
                    self.outputs[first + i] = self.summed.points_at(self.outs[number]);
                }
                Ends::Clear(number) => {
                    let numbers = self.summed.keep(&clear[at..at + count]);
                    let (hidden, one) = (self.hidden(covers), Wires::repeat(self.summed.one(), count));
                    self.outs[number] =
                        self.summed.lanes(&[(hidden, By::ONE), (one, By::kept(Fp::ONE, numbers))]);
                    self.outputs[first + i] = self.summed.points_at(self.outs[number]);
                }
            }
        }
        for i in 0..in_transit.len() {
            self.reveals.push(in_transit[i].1.clone());
        }
        self.given.extend_from_slice(to_s);
        self.given_kept.extend_from_slice(to_w);
    }
}

/// `count` values from place `at` of a vector, or zeros where the party got none.
fn part(values: &[Fp], at: usize, count: usize) -> Secret<Vec<Fp>> {
    if values.is_empty() {
        Secret::new(vec![Fp::ZERO; count])
    } else {
        Secret::new(values[at..at + count].to_vec())
    }
}
