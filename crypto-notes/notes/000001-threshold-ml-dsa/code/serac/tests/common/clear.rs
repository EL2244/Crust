//! A key in the clear, from the shares.
use mldsa::ring;
use seed_engine::fq::{self, F};
use seed_engine::k::K;
use seed_engine::prime::{self, P};
use seed_engine::program::members;
use seed_engine::{Set, gr};
use serac::key::{self, Share};

/// The values that the points of a panel give.
#[derive(PartialEq)]
pub struct Clear {
    /// s_1 and s_2 from the points modulo q.
    pub s: Vec<i32>,
    /// s_1 modulo 2^17 in each slot, with all coordinates.
    pub ring: Vec<Vec<u64>>,
    pub gamma: Vec<u64>,
    /// All K_v and all sigma_v.
    pub tags: [Vec<F>; 2],
    pub bit_tags: Vec<K>,
}

pub fn open(shares: &[Share], panel: Set) -> Clear {
    let (c, first) = (shares[0].group().profile.cores, &shares[0]);
    let (e, mut s, mut gamma) = (c.small(), vec![[0; 256]; 11], vec![0; 128]);
    let mut ring: Vec<_> = first.points().2.iter().map(|x| vec![0; x.len()]).collect();
    let mut tags = [1, 2].map(|i| vec![F::ZERO; first.tags().0[i].len()]);
    let mut bit_tags = vec![K::ZERO; first.tags().1[1].len()];
    for j in members(panel) {
        let ((s1, s2, z, g), (f, k), l) = (shares[j].points(), shares[j].tags(), fq::lagrange(panel, j));
        let points = s1.iter().chain(s2).flatten();
        s.iter_mut().flatten().zip(points).for_each(|(x, p)| *x = ring::add(*x, ring::mul(l, *p)));
        (0..c.slots)
            .for_each(|a| gr::add_scaled(e, &mut ring[a], &z[a], &gr::lagrange(e, panel, j, c.slot(a)), 17));
        let w = prime::lagrange(panel, j);
        gamma.iter_mut().zip(g).for_each(|(x, p)| *x = prime::add(*x, prime::mul(w, *p)));
        (0..2).for_each(|i| tags[i].iter_mut().zip(f[1 + i]).for_each(|(x, p)| *x = x.plus(&p.scale(l))));
        let l = K::embed(e, e.lagrange(panel, j));
        bit_tags.iter_mut().zip(k[1]).for_each(|(x, p)| *x = x.plus(&p.times(&l)));
    }
    ring::vector_intt(&mut s, 11);
    ring.iter_mut().flatten().for_each(|x| *x &= gr::mask(17));
    Clear { s: s.iter().flatten().map(|&x| ring::centre(x)).collect(), ring, gamma, tags, bit_tags }
}

impl Clear {
    /// Gamma as s_1 gives it.
    pub fn correlation(&self) -> [i64; 128] {
        key::correlation(self.s[..1280].as_chunks().0)
    }

    pub fn short(&self) -> bool {
        self.s.iter().all(|x| x.abs() <= 4)
    }

    /// Whether each slot holds the integers of the form modulo q.
    pub fn one_key(&self) -> bool {
        let same = |i: usize, x: u64| {
            x == self.s.get(i).filter(|_| i < 1280).map_or(0, |&s| s as u64 & gr::mask(17))
        };
        self.ring.iter().all(|r| r.iter().enumerate().all(|(i, &x)| same(i, x)))
    }

    pub fn true_gamma(&self) -> bool {
        self.correlation().iter().zip(&self.gamma).all(|(a, &b)| a.rem_euclid(P as i64) as u64 == b)
    }

    pub fn meets_test(&self) -> bool {
        let g = self.correlation();
        g[0] <= key::CAPS[0] && key::spread(&g) <= key::CAPS[1]
    }

    /// The coefficients of s_1 and s_2, as residues modulo q.
    pub fn polys(&self) -> Vec<[u32; 256]> {
        self.s.as_chunks::<256>().0.iter().map(|p| p.map(ring::from_signed)).collect()
    }

    pub fn true_sigmas(&self) -> bool {
        let mut hat = self.polys();
        ring::vector_ntt(&mut hat, 11);
        let x =
            |s: usize| F(core::array::from_fn(|i| ring::mul(hat[i][s], (i > 4) as u32 * (mldsa::Q - 16))));
        self.tags[1].iter().enumerate().all(|(i, &sigma)| sigma == self.tags[0][i].times(&x(i % 256)))
    }
}

/// Whether all but one entry in fifty differ.
fn apart<T: PartialEq>(a: &[T], b: &[T]) -> bool {
    50 * a.iter().zip(b).filter(|(x, y)| x == y).count() <= a.len()
}

/// Tests all that the proof says of stored shares, and gives the key.
pub fn check(shares: &[Share]) -> Clear {
    let (g, n) = (&shares[0].group(), shares.len());
    let (f, all) = (g.profile.cores.f, (1u32 << n) - 1);
    let first = open(shares, (1 << (f + 1)) - 1);
    for from in 1..n {
        let low = ((1u32 << (f + 1)) - 1) << from;
        assert!(open(shares, (low | low >> n) & all) == first, "points off their polynomial");
    }
    let fewer = open(shares, (1 << f) - 1);
    assert!(fewer.s.chunks(256).zip(first.s.chunks(256)).all(|(a, b)| apart(a, b)));
    assert!(fewer.ring.iter().zip(&first.ring).all(|(a, b)| apart(&a[..1280], &b[..1280])));
    assert!(apart(&fewer.gamma, &first.gamma) && apart(&fewer.bit_tags, &first.bit_tags));
    assert!(apart(&fewer.tags[0], &first.tags[0]) && apart(&fewer.tags[1], &first.tags[1]));
    for (v, share) in shares.iter().enumerate() {
        let (own, k) = (share.tags().0[0], share.tags().1[0]);
        assert!(share.group().encode() == g.encode() && share.me() == v);
        // With one set fewer under a tag key, a point would be zero at f = 1.
        assert!(!share.tags().0[1].contains(&F::ZERO) && !share.tags().1[1].contains(&K::ZERO));
        assert!(
            own == &first.tags[0][own.len() * v..][..own.len()]
                && k == &first.bit_tags[k.len() * v..][..k.len()]
        );
    }
    let (polys, mut t) = (first.polys(), [[0; 256]; 6]);
    g.matrix().times(&polys[..5], &mut t);
    (0..6).for_each(|i| ring::add_assign(&mut t[i], &polys[5 + i]));
    assert!(t == *g.t() && first.short() && first.one_key() && first.true_gamma());
    assert!(first.meets_test() && first.true_sigmas());
    first
}
