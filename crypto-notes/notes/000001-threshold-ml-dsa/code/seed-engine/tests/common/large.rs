//! A program on residues modulo the large prime, with a check ring of 22 bits and a long star beside them.
use super::{End, Play};
use seed_engine::keys::Terms;
use seed_engine::large::{self, P};
use seed_engine::program::{Family, Form, Parties, Plan, Program, Public, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, gr, lifts};

/// a^2 is kept and a^3 opens. A star of a on b is kept, 5 a + 1 opens, and a star modulo 2^18 opens in the last slot.
pub struct Large {
    terms: Terms,
    pub plan: Plan,
    sources: [Wire; 2],
    kept: [Wire; 2],
    given: [Wire; 2],
    shown: [Public; 3],
    ring: [Wire; 3],
}

impl Large {
    pub fn new(terms: &Terms, parties: Parties) -> Large {
        let (mut p, wide) = (Program::new(terms, parties), parties.wide);
        p.check_ring(22);
        let sources = [0, 1].map(|_| p.source(Family::All, Ring::Large, 512));
        let given = [p.given(Ring::Large, 100, 0, 0), p.given(Ring::Large, 512, 0, 0)];
        let square = p.keep(Form::product(sources[0], sources[0], None), wide, 0);
        let cube = p.open(Form::product(sources[0], square, None), parties.preparers, 0);
        let star =
            Form { products: Vec::new(), linear: Some(given[0]), star: Some((sources[0], sources[1])) };
        let (kept, line) =
            ([square, p.keep(star, wide, 0)], p.open(Form::linear(given[1]), parties.narrow, 0));
        p.turn_to(terms.slots - 1);
        let ring = [2 * 2816, 2816, 512].map(|count| p.source(Family::All, Ring::Z(18), count));
        let star = Form { products: Vec::new(), linear: Some(ring[2]), star: Some((ring[0], ring[1])) };
        let shown = [cube, line, p.open(star, parties.preparers, 0)];
        Large { terms: *terms, plan: p.finish().unwrap(), sources, kept, given, shown, ring }
    }

    fn values(&self, end: &End, w: Wire, from: u32) -> Vec<u64> {
        let term =
            |i: usize| move |s, j| large::add(s, large::mul(large::lagrange(from, j), end.run(j).wide(w)[i]));
        (0..end.run(0).wide(w).len()).map(|i| ct::open(members(from).into_iter().fold(0, term(i)))).collect()
    }

    pub fn check(&self, end: &End) {
        let (e, from) = (self.terms.small(), (1 << (self.terms.f + 1)) - 1);
        let ([a, b], [square, star]) = (
            self.sources.map(|w| self.values(end, w, from)),
            self.kept.map(|w| self.values(end, w, from << 1)),
        );
        let [cube, line, shown] = self.shown.map(|p| end.relay.public_wide(p));
        assert!(
            (0..512).all(|i| square[i] == large::mul(a[i], a[i]) && cube[i] == large::mul(a[i], square[i]))
        );
        assert!((0..512).all(|i| line[i] == large::add(large::mul(5, a[i]), 1) && a[i] != b[i]));
        let [x, s, r] = self.ring.map(|w| {
            let mut sum = vec![0; end.run(0).wide(w).len()];
            for j in members(from) {
                let weight = gr::lagrange(e, from, j, self.terms.slot(self.terms.slots - 1));
                gr::add_scaled(e, &mut sum, end.run(j).wide(w), &weight, 18);
            }
            lifts::cut(&mut sum, 18);
            ct::open_slice(&sum);
            sum
        });
        let turn = |k: usize, i: usize| (k - k % 256 + (k + i) % 256, k % 256 + i < 256);
        for i in 0..100 {
            let term =
                |k| large::mul(large::mul(a[turn(k, i).0], b[k]), if turn(k, i).1 { 1 } else { P - 1 });
            assert_eq!(star[i], (0..512).map(term).fold(7, large::add));
        }
        for i in [0, 1, 255, 256, 400] {
            let sign = |k| if turn(k, i % 256).1 { 1 } else { u64::MAX };
            let term = |k| (x[2816 * (i / 256) + turn(k, i % 256).0] * s[k]).wrapping_mul(sign(k));
            assert_eq!(shown[i], (0..2816).map(term).fold(r[i], u64::wrapping_add) & gr::mask(18));
        }
    }
}

impl Play for Large {
    fn plan(&self) -> &Plan {
        &self.plan
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 0 {
            let line = run.wide(self.sources[0]).iter().map(|&x| large::add(large::mul(5, x), 1)).collect();
            run.give_large(self.given[0], vec![7; 100]);
            run.give_large(self.given[1], line);
        }
        Ok(())
    }
}
