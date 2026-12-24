//! Dealt shares of slots and products, and runs of the program on them.
use glaze::draw::Draw;
use glaze::params::{P, UNITS_PER_LN2};
use glaze_lasting_levers::check::Claim;
use glaze_lasting_levers::claims::Lanes;
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::layout::Layout;
use glaze_lasting_levers::program::{self, Program, Record, comb};
use moulin_core::field::Fp;

/// A value of far.
pub const FAR: u64 = P / 2 + 5 * UNITS_PER_LN2;

/// The true slots, and the shares of slots and products by party.
#[derive(Clone)]
pub struct Dealt {
    pub slots: Vec<Fp>,
    pub shares: Vec<[Vec<Fp>; 2]>,
}

fn uniform(d: &mut Draw, count: usize) -> Vec<Fp> {
    (0..count).map(|_| Fp::reduce(1 + d.below(P - 1))).collect()
}

impl Dealt {
    /// Uniform slots. Where bits names the bits of a coin, its sources take these signs.
    pub fn new(layout: &Layout, parties: usize, seed: u64, bits: &[Vec<bool>]) -> Dealt {
        let mut d = Draw::new("test/coins", &[&seed.to_le_bytes()]);
        let plan = layout.plan();
        let mut slots = uniform(&mut d, 256 * plan.samples);
        for (k, bits) in bits.iter().enumerate() {
            for (i, &bit) in bits.iter().enumerate() {
                let a = &mut slots[layout.source(k, i)];
                *a = if (a.centred() > 0) == bit { *a } else { -*a };
            }
        }
        let times =
            |&[a, b]: &[usize; 2]| Vec::from_iter((0..256).map(|x| slots[256 * a + x] * slots[256 * b + x]));
        let mut shares = vec![[slots.clone(), plan.products.iter().flat_map(times).collect()]];
        for _ in 1..parties {
            let own = [0, 1].map(|e| uniform(&mut d, shares[0][e].len()));
            for e in 0..2 {
                shares[0][e].iter_mut().zip(&own[e]).for_each(|(s, &x)| *s = *s - x);
            }
            shares.push(own);
        }
        Dealt { slots, shares }
    }

    fn sum(&self, of: &dyn Fn(&[Vec<Fp>; 2]) -> Vec<Fp>) -> Vec<Fp> {
        let each = Vec::from_iter(self.shares.iter().map(of));
        (0..each[0].len()).map(|x| each.iter().fold(Fp::ZERO, |s, v| s + v[x])).collect()
    }

    /// The spare sums.
    pub fn spare(&self, layout: &Layout) -> Vec<Fp> {
        self.sum(&|s| program::spare_sums(layout, &s[0], &s[1]).to_vec())
    }

    /// The program of a block at all parties. The coordinator may change the opened squares (round None) and the sums.
    pub fn run(
        &self,
        layout: &Layout,
        b: usize,
        lie: &dyn Fn(Option<usize>, &mut [Fp]),
    ) -> Result<Record, Abort> {
        let mut opened = self.sum(&|s| program::squares(layout, b, &s[1]).to_vec());
        lie(None, &mut opened);
        let start = |(i, s): (usize, &[Vec<Fp>; 2])| {
            Program::start(layout, FAR, b, &s[0], &s[1], i == 0, opened.clone())
        };
        let mut parties = self.shares.iter().enumerate().map(start).collect::<Result<Vec<_>, _>>()?;
        for r in 0..=layout.rounds() {
            let mut sums = vec![Fp::ZERO; layout.openings(r)];
            for p in parties.iter() {
                let own = p.next().expect("a round");
                assert_eq!(own.len(), sums.len());
                sums.iter_mut().zip(own.iter()).for_each(|(s, &x)| *s = *s + x);
            }
            lie(Some(r), &mut sums);
            parties.iter_mut().for_each(|p| p.take(&sums));
        }
        assert!(parties.iter().all(|p| p.next().is_none()));
        Ok(parties.remove(0).record())
    }

    /// The value of coin k by its formula on the true signs.
    pub fn coin(&self, layout: &Layout, k: usize) -> Fp {
        let bit = |i| self.slots[layout.source(k, i)].centred() > 0;
        let count = (0..layout.chain).take_while(|&i| bit(i)).count();
        let j: usize = (0..layout.index).map(|e| (bit(layout.chain + e) as usize) << e).sum();
        let start = if count == layout.chain { FAR } else { count as u64 * UNITS_PER_LN2 };
        Fp::reduce(start) + Fp::reduce(comb(layout.index)[j])
    }

    /// The sums of the differences.
    pub fn differences(&self, lanes: &Lanes) -> Vec<Fp> {
        self.sum(&|s| lanes.shares(&s[0]).to_vec())
    }

    /// The true link of coin k.
    pub fn link(&self, layout: &Layout, k: usize, lambda: &[Fp; 4]) -> [Fp; 4] {
        let u = self.slots[layout.plain(k)];
        [0, 1, 2, 3].map(|j| self.slots[layout.mu(k / layout.per_block, j)] + lambda[j] * u)
    }

    /// The numbers of the claims that the true slots miss.
    pub fn missed(&self, claims: &[Claim]) -> Vec<usize> {
        let left = |c: &Claim| c.terms.iter().fold(Fp::ZERO, |s, &(slot, f)| s + f * self.slots[slot]);
        (0..claims.len()).filter(|&x| left(&claims[x]) != claims[x].value).collect()
    }
}
