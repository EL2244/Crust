//! Programs on values modulo 2^n and P, each with a count of its false outputs against the values in the clear.
use super::{End, Play, bit, parties, terms};
use seed_engine::keys::{Terms, sets};
use seed_engine::prime::{self, P};
use seed_engine::program::{Family, Form, Parties, Plan, Program, Public, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, gr, lifts};

/// A program whose caller gives nothing.
pub struct Bare(pub Plan);

impl Play for Bare {
    fn plan(&self) -> &Plan {
        &self.0
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

/// All holders prepare, on these slots and with no folds.
pub fn flat(n: usize, f: usize, slots: usize) -> (Terms, Parties) {
    (Terms { slots, ..terms(n, f) }, Parties { folds: false, ..parties(f, n, n) })
}

/// The values modulo 2^n of a wire in slot s, from the points of the first f + 1 holders.
pub fn values(t: &Terms, points: &dyn Fn(usize) -> Vec<u64>, s: usize, n: usize) -> Vec<u64> {
    let (e, from) = (t.small(), (1 << (t.f + 1)) - 1);
    let mut sum = vec![0; points(0).len()];
    for j in members(from) {
        gr::add_scaled(e, &mut sum, &points(j), &gr::lagrange(e, from, j, t.slot(s)), n);
    }
    lifts::cut(&mut sum, n);
    ct::open_slice(&sum);
    assert!(sum[sum.len() / e.m..].iter().all(|&x| x == 0), "a value lies outside the ring of values");
    sum[..sum.len() / e.m].to_vec()
}

/// Coefficient i of the star of x and s.
pub fn star(x: &[u64], s: &[u64], i: usize) -> u64 {
    let term = |t: usize| {
        let (k, at) = (t % 256 + i % 256, 1280 * (i / 256) + t / 256 * 256);
        x[at + k % 256].wrapping_mul(s[t]).wrapping_mul(if k < 256 { 1 } else { u64::MAX })
    };
    (0..1280).map(term).fold(0, u64::wrapping_add)
}

/// In one slot: x = 2 a b + c for bits a, b and c, the star of x and a drawn s less r, a kept product modulo 2^13, and
/// r' less a number of lifted bits.
pub struct Slot {
    pub bits: [Wire; 3],
    pub rho: [Wire; 2],
    pub squares: [Public; 2],
    pub kept: Public,
    pub x: Wire,
    pub s: Wire,
    pub r: (Wire, Wire),
    pub minus: Wire,
    pub star: Public,
    pub product: [Wire; 3],
    pub down: Option<Down>,
}

pub struct Down {
    pub r: (Wire, Wire),
    pub beta: Vec<(Wire, Public)>,
    pub covered: Wire,
    pub reply: Public,
}

pub struct Rings {
    pub terms: Terms,
    pub plan: Plan,
    pub slots: Vec<Slot>,
}

fn square(p: &mut Program, n: usize, count: usize, panel: u32) -> (Wire, Public) {
    let rho = p.source(Family::All, Ring::Z(n), count);
    (rho, p.open(Form::product(rho, rho, Some(rho)), panel, 0))
}

impl Rings {
    /// With wide the check ring has 41 bits, and else 17.
    pub fn new(terms: &Terms, parties: Parties, wide: bool) -> Rings {
        Rings::of(Program::new(terms, parties), terms, parties.preparers, wide)
    }

    /// The same, after the calls so far.
    pub fn of(mut p: Program, terms: &Terms, all: u32, wide: bool) -> Rings {
        let mut slots = Vec::new();
        for s in 0..terms.slots {
            p.turn_to(s);
            let lanes = 1280 * (1 + s % 2);
            let (a, b) = (p.source(Family::All, Ring::Bit, lanes), p.source(Family::All, Ring::Bit, lanes));
            let (first, second) = (square(&mut p, 16, lanes, all), square(&mut p, 17, lanes, all));
            let (c, kept) = (p.low(second.0), p.keep_under(Form::product(a, b, None), all, 0, first.0).1);
            [a, b, c].iter().for_each(|&w| p.output(w));
            let (x, s, r) = (
                p.given(Ring::Z(17), lanes, 1, 0),
                p.source(Family::All, Ring::Z(17), 1280),
                p.source_up(lanes / 5),
            );
            let minus = p.given(Ring::Z(17), lanes / 5, 0, 0);
            let star = p.open(Form { products: Vec::new(), linear: Some(minus), star: Some((x, s)) }, all, 0);
            let [u, v] = [0; 2].map(|_| p.source(Family::All, Ring::Z(13), 70));
            let product = [u, v, p.keep(Form::product(u, v, None), all, 0)];
            let down = wide.then(|| {
                let (r, beta) = (p.source_down(5), (0..41).map(|i| square(&mut p, 41 - i, 5, all)).collect());
                let covered = p.given(Ring::Z(41), 5, 1, 0);
                Down { r, beta, covered, reply: p.open(Form::linear(covered), all, 0) }
            });
            let (rho, squares) = ([first.0, second.0], [first.1, second.1]);
            slots.push(Slot { bits: [a, b, c], rho, squares, kept, x, s, r, minus, star, product, down });
        }
        Rings { terms: *terms, plan: p.finish().unwrap(), slots }
    }

    fn bits(&self, end: &End, w: Wire, s: usize) -> Vec<u64> {
        let (e, from) = (self.terms.small(), (1 << (self.terms.f + 1)) - 1);
        let mut sum = vec![0; end.run(0).bits(w).len()];
        let words = sum.len() / e.m;
        for j in members(from) {
            e.add_scaled(&mut sum, end.run(j).bits(w), words, e.lagrange_at(from, j, self.terms.slot(s)));
        }
        ct::open_slice(&sum);
        sum[..words].to_vec()
    }

    fn residues(&self, end: &End, w: Wire) -> Vec<u64> {
        let from = (1 << (self.terms.f + 1)) - 1;
        let term =
            |i: usize| move |s, j| prime::add(s, prime::mul(prime::lagrange(from, j), end.run(j).wide(w)[i]));
        (0..end.run(0).wide(w).len()).map(|i| ct::open(members(from).into_iter().fold(0, term(i)))).collect()
    }

    /// The count of false values and replies. It panics if a second form lies far from its first form.
    pub fn wrong(&self, end: &End) -> usize {
        let (sets, mut out) = (sets(self.terms.n, self.terms.f, 0).len() as i128, 0);
        let near = |a: u64, b: u64, modulus: u64| {
            ((a + modulus - b + modulus / 2) % modulus) as i128 - (modulus / 2) as i128
        };
        for (s, l) in self.slots.iter().enumerate() {
            let read = |w, n| values(&self.terms, &|j| end.run(j).wide(w).to_vec(), s, n);
            let [a, b, c] = l.bits.map(|w| self.bits(end, w, s));
            let ([x, key, r], [u, v, z]) =
                ([l.x, l.s, l.r.0].map(|w| read(w, 17)), l.product.map(|w| read(w, 13)));
            out +=
                (0..x.len()).filter(|&i| x[i] != (2 * bit(&a, i) * bit(&b, i) + bit(&c, i)) as u64).count();
            out += (0..z.len()).filter(|&i| z[i] != (u[i] * v[i]) & gr::mask(13)).count();
            let (shown, up) = (end.run(0).public_wide(l.star), self.residues(end, l.r.1));
            for i in 0..r.len() {
                out += (star(&x, &key, i).wrapping_sub(r[i]) & gr::mask(17) != shown[i]) as usize;
                assert!(near(up[i], prime::up(r[i]), P).abs() <= sets);
            }
            if let Some(d) = &l.down {
                let (r, low, shown) =
                    (self.residues(end, d.r.0), read(d.r.1, 41), end.run(0).public_wide(d.reply));
                let beta: Vec<_> = d.beta.iter().enumerate().map(|(i, b)| read(b.0, 41 - i)).collect();
                for i in 0..5 {
                    let number: u64 = (0..41).map(|b| (beta[b][i] & 1) << b).sum();
                    out += (low[i].wrapping_sub(number) & gr::mask(41) != shown[i]) as usize;
                    assert!((0..=sets).contains(&near(prime::down(r[i]), low[i], 1 << 41)));
                }
            }
        }
        out
    }
}

impl Play for Rings {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        for l in &self.slots {
            if run.done() == 0 {
                run.give_wide(l.minus, run.wide(l.r.0).iter().map(|x| x.wrapping_neg()).collect());
            }
            if run.done() == 1 {
                let mut x = vec![0; run.wide(l.rho[0]).len()];
                let kept = Some(run.public_bits(l.kept));
                lifts::add(&mut x, run.wide(l.rho[0]), run.public_wide(l.squares[0]), kept, 2)?;
                lifts::add(&mut x, run.wide(l.rho[1]), run.public_wide(l.squares[1]), None, 1)?;
                run.give_wide(l.x, x);
            }
            if let (Some(d), 1) = (&l.down, run.done()) {
                let mut x = run.wide(d.r.1).to_vec();
                for (i, b) in d.beta.iter().enumerate() {
                    let weight = (1u64 << i).wrapping_neg();
                    lifts::add(&mut x, run.wide(b.0), run.public_wide(b.1), None, weight)?;
                }
                run.give_wide(d.covered, x);
            }
        }
        Ok(())
    }
}

/// In each slot a kept product z = x y modulo 2^n. A drawn w modulo 2^n opens in the last slot, in the round after.
pub struct Product {
    pub terms: Terms,
    pub plan: Plan,
    pub n: usize,
    pub wires: Vec<[Wire; 3]>,
    pub late: Option<(Wire, Public)>,
}

impl Product {
    pub fn new(terms: &Terms, parties: Parties, n: usize, lanes: usize, late: bool) -> Product {
        let (mut p, mut wires) = (Program::new(terms, parties), Vec::new());
        for s in 0..terms.slots {
            p.turn_to(s);
            let [x, y] = [0; 2].map(|_| p.source(Family::All, Ring::Z(n), lanes));
            wires.push([x, y, p.keep(Form::product(x, y, None), parties.preparers, 0)]);
        }
        let late = late.then(|| {
            let w = p.source(Family::All, Ring::Z(n), lanes);
            (w, p.open(Form::linear(w), parties.preparers, 1))
        });
        Product { terms: *terms, plan: p.finish().unwrap(), n, wires, late }
    }

    /// The check ring.
    pub fn ring(&self) -> (Ring, usize) {
        let wide = if self.n > 17 { 41 } else { 17 };
        (Ring::L(wide), wide)
    }

    /// The count of false products.
    pub fn wrong(&self, end: &End) -> usize {
        let slot = |(s, w): (usize, &[Wire; 3])| {
            let [x, y, z] = w.map(|w| values(&self.terms, &|j| end.run(j).wide(w).to_vec(), s, self.n));
            (0..z.len()).filter(|&i| x[i].wrapping_mul(y[i]) & gr::mask(self.n) != z[i]).count()
        };
        self.wires.iter().enumerate().map(slot).sum()
    }
}

impl Play for Product {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, _: &mut Run) -> Result<(), Abort> {
        Ok(())
    }
}

/// Modulo P, c = a b + a is kept, a c opens, the star of x and s is kept on 100 lanes, and twice c opens.
pub struct Primes {
    pub plan: Plan,
    pub f: usize,
    pub drawn: [Wire; 5],
    pub kept: [Wire; 2],
    pub twice: Wire,
    pub shown: [Public; 2],
}

impl Primes {
    pub fn new(terms: &Terms, parties: Parties) -> Primes {
        let (mut p, wide) = (Program::new(terms, parties), parties.wide);
        let drawn = [500, 500, 512, 512, 100].map(|count| p.source(Family::All, Ring::P, count));
        let [a, b, x, s, y] = drawn;
        let c = p.keep(Form::product(a, b, Some(a)), wide, 0);
        let star = p.keep(Form { products: Vec::new(), linear: Some(y), star: Some((x, s)) }, wide, 0);
        let twice = p.given(Ring::P, 500, 1, 0);
        let shown =
            [p.open(Form::product(a, c, None), wide, 0), p.open(Form::linear(twice), parties.narrow, 0)];
        Primes { plan: p.finish().unwrap(), f: terms.f, drawn, kept: [c, star], twice, shown }
    }

    fn values(&self, end: &End, w: Wire) -> Vec<u64> {
        let from = (1 << (self.f + 1)) - 1;
        let term =
            |i: usize| move |s, j| prime::add(s, prime::mul(prime::lagrange(from, j), end.run(j).wide(w)[i]));
        (0..end.run(0).wide(w).len()).map(|i| ct::open(members(from).into_iter().fold(0, term(i)))).collect()
    }

    /// The false values in each kept and opened vector.
    pub fn wrong(&self, end: &End) -> [usize; 4] {
        let ([a, b, x, s, y], [c, star]) =
            (self.drawn.map(|w| self.values(end, w)), self.kept.map(|w| self.values(end, w)));
        let term = |i: usize, t: usize| {
            let product = prime::mul(x[t / 256 * 256 + (t + i) % 256], s[t]);
            if t % 256 + i < 256 { product } else { prime::sub(0, product) }
        };
        let shown = self.shown.map(|p| end.run(0).public_wide(p));
        let count = |len: usize, differs: &dyn Fn(usize) -> bool| (0..len).filter(|&i| differs(i)).count();
        [
            count(500, &|i| c[i] != prime::add(prime::mul(a[i], b[i]), a[i])),
            count(100, &|i| star[i] != (0..512).fold(y[i], |sum, t| prime::add(sum, term(i, t)))),
            count(500, &|i| shown[0][i] != prime::mul(a[i], c[i])),
            count(500, &|i| shown[1][i] != prime::add(c[i], c[i])),
        ]
    }
}

impl Play for Primes {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 1 && !run.wide(self.kept[0]).is_empty() {
            run.give_primes(self.twice, run.wide(self.kept[0]).iter().map(|&x| prime::add(x, x)).collect());
        }
        Ok(())
    }
}
