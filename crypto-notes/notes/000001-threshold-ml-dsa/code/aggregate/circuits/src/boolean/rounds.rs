//! Setup for the Boolean half of the inner proof (specs/aggregate-inner-proof.md, sections 2 and 8). It
//! checks and hashes the slot circuit and pairs the circuit with its public positions and linear check plan.
//! It also holds the sample of slot oracle O1, the order of the carried claims and the absorption of a link.
use crate::boolean::circuit::*;
use crate::boolean::field::*;
use crate::boolean::linear_check::*;
use crate::boolean::transcript::*;
use crate::boolean::zerocheck::Carried;

/// Hashes the slot circuit's shape, terms and constants into a digest, under the label
/// `aggregate/slot-circuit`.
///
/// The constants at the `public` positions enter as zero, so they can change without changing the digest.
pub fn circuit_digest(c: &Circuit, public: &[(usize, usize)]) -> crate::boolean::merkle::Digest {
    let mut s = Sponge::new(0);
    s.absorb_bytes(b"aggregate/slot-circuit");
    let expr = |s: &mut Sponge, e: &WordExpr, hide: bool| {
        s.absorb(e.terms.len() as u64);
        s.absorb(if hide { 0 } else { e.konst });
        for t in &e.terms {
            match *t {
                Term::Rot { word, mask, rot } => {
                    s.absorb(word as u64 | (rot as u64) << 32);
                    s.absorb(mask);
                }
                Term::Spread { word, bit, mask } => {
                    s.absorb(word as u64 | (bit as u64) << 32 | 1 << 40);
                    s.absorb(mask);
                }
            }
        }
    };
    for x in [c.tl, c.units.len(), c.gen_rows.len(), c.used.len(), public.len()] {
        s.absorb(x as u64);
    }
    for (k, u) in c.units.iter().enumerate() {
        s.absorb(u.t0 as u64);
        s.absorb(u.rc.len() as u64);
        for r in &u.rc {
            s.absorb(*r);
        }
        for (l, e) in u.input.iter().enumerate() {
            expr(&mut s, e, public.contains(&(k, l)));
        }
    }
    let u = c.units.len();
    for (n, g) in c.gen_rows.iter().enumerate() {
        for (x, e) in [&g.a1, &g.b1, &g.c1, &g.a2, &g.b2, &g.c2].into_iter().enumerate() {
            expr(&mut s, e, public.contains(&(u + n, x)));
        }
    }
    // A unit has 25 inputs and a generic row has 6, so each position gets its own number.
    for p in public {
        s.absorb((p.0 * 25 + p.1) as u64);
    }
    for u in &c.used {
        s.absorb(u.0 as u64);
        s.absorb(u.1 as u64);
    }
    crate::boolean::arr::from_fn(|_| s.squeeze())
}
/// Panics unless the circuit is well formed.
///
/// Each unit has a round, its state words are used words, and units do not share steps.
/// Used ranges are disjoint and in range, and each term reads a used word with a rotation or bit below 64.
pub fn validate(c: &Circuit) {
    let mut seen = vec![false; 1 << c.tl];
    for u in &c.units {
        assert!(!u.rc.is_empty(), "a unit needs a round");
        for l in 0..25 {
            let j = c.word(l, u.t0);
            assert!(
                (j..j + u.rc.len()).all(|j| c.used.iter().any(|x| x.0 <= j && j < x.1)),
                "state words must be used words"
            );
        }
        for t in u.t0..u.t0 + u.rc.len() {
            assert!(!core::mem::replace(&mut seen[t], true), "round slots overlap");
        }
    }
    assert!(c.gen_rows.len() <= 16 << c.tl);
    let mut r = c.used.clone();
    r.sort();
    assert!(
        r.windows(2).all(|x| x[0].1 <= x[1].0) && r.iter().all(|x| x.0 <= x.1 && x.1 <= 1 << c.log_words()),
        "used ranges overlap"
    );
    let es = c
        .units
        .iter()
        .flat_map(|u| u.input.iter())
        .chain(c.gen_rows.iter().flat_map(|g| [&g.a1, &g.b1, &g.c1, &g.a2, &g.b2, &g.c2]));
    for e in es {
        for t in &e.terms {
            let (Term::Rot { word, rot: k, .. } | Term::Spread { word, bit: k, .. }) = *t;
            assert!(
                k < 64 && c.used.iter().any(|u| u.0 <= word as usize && (word as usize) < u.1),
                "term reads an unused word"
            );
        }
    }
}
/// A checked slot circuit with its digest, its public positions and its linear check plan.
///
/// The constants at the public positions belong to the statement, not to the digest.
#[derive(Clone)]
pub struct Prepared {
    /// The slot circuit, with the current constants at its public positions.
    pub circuit: Circuit,
    /// The digest of `circuit` from `circuit_digest`.
    pub digest: crate::boolean::merkle::Digest,
    /// The public positions: a unit and input lane, or a generic row and expression.
    pub public: Vec<(usize, usize)>,
    /// The plan of the linear check for this circuit.
    pub plan: Plan,
    /// The parts of a wide slot (specs/unregistered-keys.md, section 4), or `None` for a plain slot.
    pub wide: Option<std::sync::Arc<crate::boolean::wide::Wide>>,
}
impl Prepared {
    /// Prepares a circuit with no public position.
    pub fn new(circuit: Circuit) -> Self {
        Self::with_public(circuit, vec![])
    }
    /// Checks the circuit and prepares it with the given public positions.
    ///
    /// Panics if the circuit is malformed, or if a position is not in the circuit or is repeated.
    pub fn with_public(circuit: Circuit, public: Vec<(usize, usize)>) -> Self {
        validate(&circuit);
        assert!(public.iter().all(|p| circuit.is_position(*p)));
        assert!(public.iter().enumerate().all(|(i, p)| !public[..i].contains(p)), "repeated public position");
        Self {
            digest: circuit_digest(&circuit, &public),
            plan: Plan::new(&circuit),
            circuit,
            public,
            wide: None,
        }
    }
    /// Prepares a wide slot from its full circuit, with no public position.
    pub fn of_wide(w: crate::boolean::wide::Wide) -> Self {
        let p = Self::new(w.full.clone());
        Self { wide: Some(std::sync::Arc::new(w)), ..p }
    }
    /// Sets the constants at the public positions, in their order.
    ///
    /// Panics unless `k` has one word for each public position.
    pub fn set_public(&mut self, k: &[u64]) {
        assert_eq!(k.len(), self.public.len());
        for (p, k) in self.public.iter().zip(k) {
            self.circuit.public_expr_mut(*p).konst = *k;
        }
    }
    /// Returns the constants at the public positions, in their order.
    pub fn public_words(&self) -> Vec<u64> {
        self.public.iter().map(|p| self.circuit.public_expr(*p).konst).collect()
    }
}
/// The sample of slot oracle O1 taken right after its cap (specs/aggregate-inner-proof.md, section 4).
///
/// It claims that `value` is the sum of `eq(tau, i) eq(p_j, j)` times word `j` of slot `i`.
#[derive(Clone, Debug)]
pub struct SlotSample {
    /// The slot point, `p1s` in the specification.
    pub tau: Vec<E>,
    /// The word point, `p1w` in the specification.
    pub p_j: Vec<E>,
    /// The claimed value, `v1` in the specification.
    pub value: E,
}
/// Lists the claims that the zerocheck carries: the links in order, then the sample of O1 if there is one.
///
/// Each carried claim keeps only its slot point.
pub fn carried<'a>(links: impl Iterator<Item = &'a Link>, bind: Option<&SlotSample>) -> Vec<Carried> {
    links
        .map(|l| Carried { tau: l.tau.clone() })
        .chain(bind.map(|b| Carried { tau: b.tau.clone() }))
        .collect()
}
/// Absorbs a link as section 8 of specs/aggregate-inner-proof.md does.
///
/// The order is its base, its count of word coordinates, the limbs of its value, then its slot point.
pub fn observe_link(l: &Link, ch: &mut impl Challenger) {
    ch.observe(&[l.base as u64, l.log_len as u64]);
    ch.observe(&l.value.0);
    for x in &l.tau {
        ch.observe(&x.0);
    }
}
