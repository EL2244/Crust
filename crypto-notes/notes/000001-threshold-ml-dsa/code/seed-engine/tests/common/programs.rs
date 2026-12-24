//! Small programs, each with a check of its outputs against the values in the clear.
use super::{End, Play, numbers, plane};
use mldsa::{Q, ring};
use seed_engine::fq::{self, F};
use seed_engine::k::{self, K};
use seed_engine::keys::Terms;
use seed_engine::program::{
    Cut, Factors, Family, Form, Parties, Place, Plan, Program, Public, Ring, SUMS, Tie, Wire, members,
};
use seed_engine::roots::{self, SPARES};
use seed_engine::run::Run;
use seed_engine::small::Small;
use seed_engine::{Abort, Set};

/// The first f + 1 and the last f + 1 targets.
fn ends(terms: &Terms, end: &End) -> [Set; 2] {
    let set = |ids: &[usize]| ids.iter().fold(0, |s, j| s | 1 << j);
    [set(&end.ids[..terms.f + 1]), set(&end.ids[end.ids.len() - terms.f - 1..])]
}

/// Layers of products: z_0 = x y, and z_i = z_(i - 1) w_i.
pub struct Products {
    pub terms: Terms,
    pub plan: Plan,
    pub x: Wire,
    pub factors: Vec<Wire>,
    pub z: Vec<Wire>,
}

impl Products {
    pub fn new(terms: &Terms, parties: Parties, lanes: usize, layers: usize) -> Result<Products, Abort> {
        let mut p = Program::new(terms, parties);
        let x = p.source(Family::All, Ring::Bit, lanes);
        let factors: Vec<_> = (0..layers).map(|_| p.source(Family::All, Ring::Bit, lanes)).collect();
        let mut z = Vec::new();
        for &w in &factors {
            z.push(p.keep(Form::product(*z.last().unwrap_or(&x), w, None), parties.wide, 0));
        }
        [x].iter().chain(&factors).chain(&z).for_each(|&w| p.output(w));
        Ok(Products { terms: *terms, plan: p.finish()?, x, factors, z })
    }

    /// The count of false products.
    pub fn wrong(&self, end: &End) -> u32 {
        let [a, _] = ends(&self.terms, end);
        let read = |w| end.bits(self.terms.n, w, a);
        let mut before = read(self.x);
        let mut count = 0;
        for (&w, &z) in self.factors.iter().zip(&self.z) {
            let (w, z) = (read(w), read(z));
            count += (0..z.len()).map(|i| (before[i] & w[i] ^ z[i]).count_ones()).sum::<u32>();
            before = z;
        }
        count
    }
}

impl Play for Products {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

/// The larger preimage under gamma.
pub fn larger(x: u32) -> u32 {
    let b = x.wrapping_add(((x as u64).wrapping_mul(1074791426) >> 40) as u32);
    b.wrapping_sub(b >> 23)
}

pub fn gamma() -> Vec<u32> {
    (0..23).map(|i| if i < 10 { 1 << i } else { (1 << i) - (1 << (i - 10)) }).collect()
}

/// The top digits that a summand gives the adder.
pub const DIGITS: usize = 5;

/// One summand: a residue, its 23 bits and the product of its two lowest bits.
pub struct Summand {
    pub xi: Wire,
    pub bits: Vec<Wire>,
    pub both: Wire,
}

/// f leaders and their set give residues with their bits. An adder sums the top digits and the claimed products, a
/// public number that reads the opened top digit joins in, and a loose place tags the lowest digit toward each target.
pub struct Adder {
    pub terms: Terms,
    pub plan: Plan,
    pub lanes: usize,
    pub leaders: Vec<usize>,
    pub summands: Vec<Summand>,
    pub ties: Vec<(Wire, Tie)>,
    pub digits: Vec<Wire>,
    pub carries: Vec<Wire>,
    pub top: Public,
    pub flipped: Public,
    pub picked: Wire,
    pub keys: Vec<Wire>,
    pub tags: Vec<(Place, Wire)>,
}

/// Adds columns of bits modulo 2^len, and gives the digits and the carries.
pub fn add(p: &mut Program, mut columns: Vec<Vec<Wire>>, panel: Set) -> (Vec<Wire>, Vec<Wire>) {
    let (mut out, mut carries) = (Vec::new(), Vec::new());
    for i in 0..columns.len() {
        while columns[i].len() > 1 {
            let (x, y) = (columns[i].remove(0), columns[i].remove(0));
            let (mut sum, mut form) = (p.xor(x, y), Form::product(x, y, None));
            if !columns[i].is_empty() {
                let z = columns[i].remove(0);
                form = Form::product(p.xor(x, z), p.xor(y, z), Some(z));
                sum = p.xor(sum, z);
            }
            if i + 1 < columns.len() {
                let carry = p.keep(form, panel, 0);
                columns[i + 1].push(carry);
                carries.push(carry);
            }
            columns[i].push(sum);
        }
        out.push(columns[i][0]);
    }
    (out, carries)
}

impl Adder {
    pub fn new(terms: &Terms, parties: Parties, lanes: usize) -> Result<Adder, Abort> {
        Adder::late(terms, parties, lanes, 0)
    }

    /// The same, where the sides of the ties stand only after this round.
    pub fn late(terms: &Terms, parties: Parties, lanes: usize, round: usize) -> Result<Adder, Abort> {
        let mut p = Program::new(terms, parties);
        let all = members(parties.preparers);
        let leaders = all[all.len() - terms.f..].to_vec();
        let (mut summands, mut ties, mut within) = (Vec::new(), Vec::new(), 0);
        for &l in &leaders {
            let xi = p.source(Family::Known(l, within), Ring::Residue, lanes);
            let bits: Vec<_> = (0..23).map(|_| p.input(l, Ring::Bit, lanes, 1)).collect();
            let both = p.input(l, Ring::Bit, lanes, 1);
            p.claim(Form::product(bits[0], bits[1], Some(both)));
            let side = p.given(Ring::Residue, lanes, round, 0);
            let tie = p.tie(side);
            ties.push((side, tie));
            let weighed: Vec<_> = bits.iter().copied().zip(gamma()).collect();
            p.numbers(l, &weighed, Factors::Direct(tie, 1));
            summands.push(Summand { xi, bits, both });
            within |= 1 << l;
        }
        let xi = p.source(Family::One(within), Ring::Residue, lanes);
        let bits = (0..23).map(|_| p.of_set(within, lanes, 0)).collect();
        summands.push(Summand { xi, bits, both: p.of_set(within, lanes, 0) });
        let column = |i: usize| summands.iter().map(move |s| s.bits[23 - DIGITS + i]);
        let mut columns: Vec<Vec<_>> = (0..DIGITS).map(|i| column(i).collect()).collect();
        columns[0].extend(summands.iter().map(|s| s.both));
        let (digits, carries) = add(&mut p, columns, parties.wide);
        let top = p.open(Form::linear(digits[DIGITS - 1]), parties.narrow, 0);
        let flipped = p.given_public(lanes, p.ready_public(top));
        let (a, b) = (p.and(digits[0], top), p.and(digits[1], flipped));
        let (half, not) = (lanes / 2, p.not(digits[2]));
        let (sum, turned) = (p.xor(a, b), p.concat(&[(not, half, lanes - half), (not, 0, half)]));
        let moved = p.flip(turned, top);
        let picked = p.keep(Form::product(sum, moved, None), parties.wide, 0);
        let (mut keys, mut tags, round) = (Vec::new(), Vec::new(), p.ready(picked) + 1);
        for &v in &members(parties.preparers | parties.outsiders) {
            let family = if parties.preparers >> v & 1 == 1 { Family::Known(v, 0) } else { Family::All };
            keys.push(p.source(family, Ring::K, 1));
            tags.push(p.loose(Ring::K, 2, v, parties.wide, round));
        }
        digits.iter().chain([&picked]).for_each(|&w| p.output(w));
        summands.iter().flat_map(|s| s.bits.iter().chain([&s.both])).for_each(|&w| p.output(w));
        let plan = p.finish()?;
        Ok(Adder {
            terms: *terms,
            plan,
            lanes,
            leaders,
            summands,
            ties,
            digits,
            carries,
            top,
            flipped,
            picked,
            keys,
            tags,
        })
    }

    /// Enters the bits of these residues for a summand.
    pub fn enter(&self, run: &mut Run, s: usize, xi: &[u32]) {
        let b: Vec<u32> = xi.iter().map(|&x| larger(x)).collect();
        (0..23).for_each(|i| run.enter_bits(self.summands[s].bits[i], plane(&b, i)));
        run.enter_bits(self.summands[s].both, plane(&b.iter().map(|x| x & x >> 1).collect::<Vec<_>>(), 0));
    }

    /// The packed first 256 lanes of the picked bits and of the lowest digit.
    fn tagged(&self, run: &Run) -> [K; 2] {
        let e = Small::of(self.terms.n);
        [self.picked, self.digits[0]]
            .map(|w| k::pack(&K::powers(e), e.m, run.bits(w), self.lanes.div_ceil(64), 0))
    }

    /// The count of lanes whose digits are not those of the shared residues.
    pub fn wrong(&self, end: &End) -> usize {
        let ([a, _], n) = (ends(&self.terms, end), self.terms.n);
        let digits = numbers(&self.digits.iter().map(|&w| end.bits(n, w, a)).collect::<Vec<_>>(), self.lanes);
        let mut sum = vec![0; self.lanes];
        for s in &self.summands {
            let part = |x: u32| (larger(x) >> (23 - DIGITS)) + (larger(x) & larger(x) >> 1 & 1);
            end.residues(s.xi, a).iter().zip(&mut sum).for_each(|(&x, s)| *s += part(x));
        }
        (0..self.lanes).filter(|&i| digits[i] != sum[i] % (1 << DIGITS)).count()
    }

    /// Panics unless all outputs are true.
    pub fn check(&self, end: &End) {
        let ([a, b], n, lanes) = (ends(&self.terms, end), self.terms.n, self.lanes);
        assert_eq!(self.wrong(end), 0);
        let digits = numbers(&self.digits.iter().map(|&w| end.bits(n, w, b)).collect::<Vec<_>>(), lanes);
        let top = |i: usize| digits[i] >> (DIGITS - 1);
        let pick = |i: usize| {
            let moved = digits[(i + lanes / 2) % lanes] >> 2 ^ 1 ^ top(i);
            digits[i] >> (1 - top(i)) & moved & 1
        };
        let picked = plane(&(0..lanes).map(pick).collect::<Vec<_>>(), 0);
        assert_eq!(end.bits(n, self.picked, a), picked);
        assert_eq!(end.relay.public_bits(self.top), plane(&digits, DIGITS - 1));
        let whole = |w: &[u64]| K(core::array::from_fn(|i| w.get(i).copied().unwrap_or(0)));
        for (rank, &v) in end.ids.iter().enumerate() {
            let (key, (place, mask)) = (end.k(n, self.keys[rank], b)[0], self.tags[rank]);
            let (masks, shown) = (end.k(n, mask, a), end.run(v).private_k(place));
            assert_eq!(masks[0].plus(&shown[0]), key.times(&whole(&picked)));
            assert_eq!(masks[1].plus(&shown[1]), key.times(&whole(&plane(&digits, 0))));
            assert!(end.run(v).known_k(self.keys[rank]).iter().all(|x| ct::open(*x) == key));
        }
    }
}

impl Play for Adder {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        for s in (0..self.summands.len()).filter(|_| run.done() == 0).collect::<Vec<_>>() {
            let xi = run.known_residues(self.summands[s].xi).to_vec();
            if !xi.is_empty() {
                self.enter(run, s, &xi);
            }
        }
        for (s, &(side, _)) in self.summands.iter().zip(&self.ties) {
            if run.done() == self.plan.ready(side) {
                run.give_residues(side, run.residues(s.xi).to_vec());
            }
        }
        if run.done() == self.plan.ready_public(self.top) {
            let top = numbers(&[run.public_bits(self.top).to_vec()], self.lanes);
            run.give_public(self.flipped, plane(&top.iter().map(|x| x ^ 1).collect::<Vec<_>>(), 0));
        }
        if run.done() + 1 == self.plan.round(self.tags[0].0) && self.plan.parties().wide >> me & 1 == 1 {
            let tagged = self.tagged(run);
            for (&key, &(place, _)) in self.keys.iter().zip(&self.tags) {
                let key = run.k(key)[0];
                run.hand_k(place, tagged.iter().map(|x| x.times(&key)).collect());
            }
        }
        Ok(())
    }
}

/// A sender's number 8 v + u, from two input bits and three bits known to it.
pub struct Own {
    pub party: usize,
    pub known: Vec<Wire>,
    pub entered: Vec<Wire>,
}

/// Bits and trits from squares and cubes, an exact sum D_l = core_l + 5 bit_l + trit_l + sum of 3 V_l + 7 V_(l + 1)
/// over the senders, a cut sum with voids, and a kept product over F.
pub struct Exact {
    pub terms: Terms,
    pub plan: Plan,
    pub lanes: usize,
    pub senders: Set,
    pub own: Vec<Own>,
    pub core: Wire,
    pub roots: [Wire; 3],
    pub squares: Public,
    pub cubes: Public,
    pub joint: [Wire; 2],
    pub sum: (Place, Public),
    pub side: Wire,
    pub tie: Tie,
    pub factors: Factors,
    pub cut: (Place, Public, Public),
    pub whole: [Wire; 3],
}

pub const CUT: Cut = Cut { group: 4, bits: 11, kept: 9, offset: 64 };

impl Exact {
    pub fn new(terms: &Terms, parties: Parties, lanes: usize) -> Result<Exact, Abort> {
        let mut p = Program::new(terms, parties);
        let (senders, wide) = ((1 << (terms.f + 1)) - 1, parties.wide);
        let core = p.source(Family::All, Ring::Residue, lanes);
        let [a, b] = [0; 2].map(|_| p.source(Family::All, Ring::Residue, lanes + SPARES));
        let squares = p.open(Form::product(a, a, None), wide, 0);
        let kept = p.keep(Form::product(b, b, None), wide, 0);
        let cubes = p.open(Form::product(b, kept, None), wide, 0);
        let joint = [1, 2].map(|ready| p.given(Ring::Residue, lanes, ready, 0));
        let sum = p.sum(senders, lanes, 3);
        let side = p.given(Ring::Residue, lanes, 3, 0);
        let (tie, factors, mut own) = (p.tie(side), p.factors(lanes, 0), Vec::new());
        for party in members(senders) {
            let known: Vec<_> = (0..3).map(|_| p.source(Family::Known(party, 0), Ring::Bit, lanes)).collect();
            let entered: Vec<_> = (0..2).map(|_| p.input(party, Ring::Bit, lanes, 1)).collect();
            let weighed: Vec<_> = known.iter().chain(&entered).copied().zip([1, 2, 4, 8, 16]).collect();
            p.numbers(party, &weighed, factors);
            p.numbers(party, &weighed, Factors::Direct(tie, 3));
            own.push(Own { party, known, entered });
        }
        let cut = p.cut(senders, lanes, CUT, 2);
        let key = p.source(Family::Known(0, 0), Ring::F, lanes / 11);
        let packed = p.given(Ring::F, lanes / 11, 2, 0);
        let whole = [key, packed, p.keep(Form::product(key, packed, None), wide, 0)];
        let (plan, roots) = (p.finish()?, [a, b, kept]);
        let terms = *terms;
        Ok(Exact {
            terms,
            plan,
            lanes,
            senders,
            own,
            core,
            roots,
            squares,
            cubes,
            joint,
            sum,
            side,
            tie,
            factors,
            cut,
            whole,
        })
    }

    /// A party's point of core + 5 bit + trit.
    fn shared(&self, run: &Run) -> Vec<u32> {
        let (core, bits, trits) =
            (run.residues(self.core), run.residues(self.joint[0]), run.residues(self.joint[1]));
        (0..self.lanes).map(|i| ring::add(core[i], ring::add(ring::mul(5, bits[i]), trits[i]))).collect()
    }

    /// A sender's numbers.
    pub fn number(&self, own: &Own, run: &Run) -> Vec<u32> {
        numbers(
            &own.known.iter().chain(&own.entered).map(|&w| run.known_bits(w).to_vec()).collect::<Vec<_>>(),
            self.lanes,
        )
    }

    fn mapped(&self, v: &[u32], i: usize) -> u32 {
        ring::add(ring::mul(3, v[i]), ring::mul(7, v[(i + 1) % self.lanes]))
    }

    /// The count of lanes at which the sum is false.
    pub fn wrong(&self, end: &End) -> usize {
        let [a, _] = ends(&self.terms, end);
        let (core, bits, trits) =
            (end.residues(self.core, a), end.residues(self.joint[0], a), end.residues(self.joint[1], a));
        let all: Vec<_> = self.own.iter().map(|o| self.number(o, end.run(o.party))).collect();
        all.iter().for_each(|v| ct::open_slice(v));
        let sum = |i: usize| {
            (core[i] + 5 * bits[i] + trits[i] + all.iter().map(|v| self.mapped(v, i)).sum::<u32>()) % Q
        };
        (0..self.lanes).filter(|&i| end.run(0).public_residues(self.sum.1)[i] != sum(i)).count()
    }

    /// The count of bits and trits out of their ranges.
    pub fn outside(&self, end: &End) -> usize {
        let [_, b] = ends(&self.terms, end);
        let bits = end.residues(self.joint[0], b).iter().filter(|&&x| x > 1).count();
        bits + end.residues(self.joint[1], b).iter().filter(|&&x| (x + 1) % Q > 2).count()
    }

    /// Panics unless all outputs are true.
    pub fn check(&self, end: &End) {
        let [a, b] = ends(&self.terms, end);
        assert_eq!((self.wrong(end), self.outside(end)), (0, 0));
        let (core, cell, t) = (end.residues(self.core, b), (Q - 1) >> CUT.bits, self.terms.f as u32 + 1);
        let voids = end.run(0).public_bits(self.cut.2);
        assert_eq!(voids, end.relay.public_bits(self.cut.2));
        for (i, &j) in end.run(0).public_residues(self.cut.1).iter().enumerate() {
            let groups = self.lanes / CUT.group;
            let gap = (core[i] + Q + cell * CUT.offset - 4 * cell * j + 3 * cell) % Q;
            let void = (0..t as usize).any(|s| super::bit(voids, s * groups + i / CUT.group) == 1);
            // t remainders under cell, one to four cells from the rounding, less 1 for each of up to t wraps
            assert!(void || (cell - t..=(t + 4) * cell - t).contains(&gap), "a cell lies far from its sum");
        }
        let [key, packed, product] = self.whole.map(|w| end.f(w, a));
        assert!((0..key.len()).all(|i| product[i] == key[i].times(&packed[i])));
        assert_eq!(end.f(self.whole[2], b), product);
    }
}

impl Play for Exact {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        let (own, weight) = (self.own.iter().find(|o| o.party == me), fq::lagrange(self.senders, me));
        let [a, b, kept] = self.roots;
        match (run.done(), own) {
            (0, Some(own)) => {
                let bits = run.known_bits(own.known[0]).to_vec();
                own.entered.iter().for_each(|&w| run.enter_bits(w, bits.clone()));
            }
            (1, _) => {
                let bits = roots::bits(run.residues(a), run.public_residues(self.squares), self.lanes)?;
                run.give_residues(self.joint[0], bits.to_vec());
                if own.is_some() {
                    run.hand_residues(
                        self.cut.0,
                        run.residues(self.core).iter().map(|&x| ring::mul(weight, x)).collect(),
                    );
                }
            }
            (2, _) => {
                let cubes = run.public_residues(self.cubes);
                let trits = roots::trits(run.residues(b), run.residues(kept), cubes, self.lanes)?;
                run.give_f(self.whole[1], trits.as_chunks().0.iter().map(|c| F(*c)).collect());
                run.give_residues(self.joint[1], trits.to_vec());
                if let Some(own) = own {
                    let (v, shared) = (self.number(own, run), self.shared(run));
                    let term = |i| ring::add(ring::mul(weight, shared[i]), self.mapped(&v, i));
                    run.hand_residues(self.sum.0, (0..self.lanes).map(term).collect());
                }
            }
            (3, _) => {
                let (shared, reply) = (self.shared(run), run.public_residues(self.sum.1));
                let side = (0..self.lanes).map(|i| ring::sub(reply[i], shared[i])).collect();
                run.give_residues(self.side, side);
            }
            _ => {}
        }
        if Some(run.done()) == self.plan.weights_ready() {
            let moved = |l: &Vec<u32>| {
                (0..self.lanes).map(|i| ring::mul(7, l[(i + self.lanes - 1) % self.lanes])).collect()
            };
            let factors: Vec<Vec<u32>> = run.weights(self.tie).iter().map(moved).collect();
            assert_eq!(factors.len(), SUMS);
            run.give_factors(self.factors, factors);
        }
        Ok(())
    }
}

/// Terms with 3f + 1 holders and f + 1 slots.
pub fn spare(f: usize) -> Terms {
    Terms { slots: f + 1, ..super::terms(3 * f + 1, f) }
}

/// All holders prepare, with no folds.
pub fn all(t: &Terms) -> Parties {
    let preparers = (1 << t.n) - 1;
    Parties { preparers, outsiders: 0, wide: preparers, narrow: (1 << (t.f + 1)) - 1, folds: false }
}

/// In each slot a product x y = z, the opened sum of z and a bit of the last holder, and the tie of its bits.
pub struct Part {
    pub x: Wire,
    pub y: Wire,
    pub z: Wire,
    pub xi: Wire,
    pub bits: Vec<Wire>,
    pub shown: Public,
    pub root: Wire,
    pub square: Public,
}

pub struct Spread {
    pub terms: Terms,
    pub plan: Plan,
    pub parts: Vec<Part>,
}

impl Spread {
    pub fn new(t: &Terms, lanes: usize) -> Spread {
        let (mut p, mut parts, dealer) = (Program::new(t, all(t)), Vec::new(), t.n - 1);
        for s in 0..t.slots {
            p.turn_to(s);
            let lanes = lanes - s;
            let [x, y] = [0; 2].map(|_| p.source(Family::All, Ring::Bit, lanes));
            let z = p.keep(Form::product(x, y, None), all(t).preparers, 0);
            let xi = p.source(Family::Known(dealer, 0), Ring::Residue, lanes);
            let bits: Vec<_> = (0..23).map(|_| p.input(dealer, Ring::Bit, lanes, 1)).collect();
            let tie = p.tie(xi);
            p.numbers(
                dealer,
                &bits.iter().copied().zip(gamma()).collect::<Vec<_>>(),
                Factors::Direct(tie, 1),
            );
            let sum = p.xor(z, bits[22]);
            let shown = p.open(Form::linear(sum), all(t).preparers, 0);
            [x, y, z, bits[22]].iter().for_each(|&w| p.output(w));
            let (root, here) = p.paired(30 + s);
            let square = p.open(Form::product(here, here, None), all(t).preparers, 0);
            parts.push(Part { x, y, z, xi, bits, shown, root, square });
        }
        Spread { terms: *t, plan: p.finish().unwrap(), parts }
    }

    /// The values of a wire of slot s, from the points of a set.
    pub fn read(&self, end: &End, s: usize, w: Wire, from: Set) -> Vec<u64> {
        let e = self.terms.small();
        let mut sum = vec![0; end.run(0).bits(w).len()];
        let words = sum.len() / e.m;
        for j in members(from) {
            e.add_scaled(&mut sum, end.run(j).bits(w), words, e.lagrange_at(from, j, self.terms.slot(s)));
        }
        ct::open_slice(&sum);
        assert!(sum[words..].iter().all(|&x| x == 0), "a value is no bit");
        sum[..words].to_vec()
    }

    /// The false products, and the false opened bits and squares.
    pub fn wrong(&self, end: &End) -> (u32, u32) {
        let (from, mut out) = ((1 << (self.terms.f + 1)) - 1, (0, 0));
        for (s, p) in self.parts.iter().enumerate() {
            let [x, y, z, b] = [p.x, p.y, p.z, p.bits[22]].map(|w| self.read(end, s, w, from));
            assert_eq!(z, self.read(end, s, p.z, from << (self.terms.n - self.terms.f - 1)));
            let squares = end.residues(p.root, from).into_iter().zip(end.run(0).public_residues(p.square));
            out.1 += squares.filter(|(a, x)| ring::mul(*a, *a) != **x).count() as u32;
            for i in 0..z.len() {
                out.0 += (x[i] & y[i] ^ z[i]).count_ones();
                out.1 += (z[i] ^ b[i] ^ end.run(0).public_bits(p.shown)[i]).count_ones();
            }
        }
        out
    }

    pub fn planes(&self, run: &Run, s: usize) -> Vec<Vec<u64>> {
        let b: Vec<u32> = run.known_residues(self.parts[s].xi).iter().map(|&x| larger(x)).collect();
        (0..23).map(|i| plane(&b, i)).collect()
    }
}

impl Play for Spread {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        for s in
            (0..self.terms.slots).filter(|_| me + 1 == self.terms.n && run.done() == 0).collect::<Vec<_>>()
        {
            self.planes(run, s).into_iter().zip(&self.parts[s].bits).for_each(|(x, &w)| run.enter_bits(w, x));
        }
        Ok(())
    }
}
