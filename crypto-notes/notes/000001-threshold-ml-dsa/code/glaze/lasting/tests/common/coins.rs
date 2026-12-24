//! Dealt shares of slots and squares, and a run of the program on them.
use glaze::draw::Draw;
use glaze::params::{P, UNITS_PER_LN2};
use glaze_lasting::check::Claim;
use glaze_lasting::claims::Lanes;
use glaze_lasting::error::Abort;
use glaze_lasting::layout::Layout;
use glaze_lasting::program::{Program, Record, comb};
use moulin_core::field::Fp;

/// A value of far.
pub const FAR: u64 = P / 2 + 5 * UNITS_PER_LN2;

/// The true slots, and the shares of slots and squares by party.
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
        let mut slots = uniform(&mut d, layout.plan(5).opened.len());
        for (k, bits) in bits.iter().enumerate() {
            for (i, &bit) in bits.iter().enumerate() {
                let a = &mut slots[layout.source(k, i)];
                *a = if (a.centred() > 0) == bit { *a } else { -*a };
            }
        }
        let mut shares = vec![[slots.clone(), slots.iter().map(|&a| a * a).collect()]];
        for _ in 1..parties {
            let own = [uniform(&mut d, slots.len()), uniform(&mut d, slots.len())];
            for x in 0..2 * slots.len() {
                shares[0][x % 2][x / 2] = shares[0][x % 2][x / 2] - own[x % 2][x / 2];
            }
            shares.push(own);
        }
        Dealt { slots, shares }
    }

    /// The true squares of all sources.
    pub fn opened(&self, layout: &Layout) -> Vec<Fp> {
        let plan = layout.plan(5);
        self.slots.iter().zip(&plan.opened).filter(|x| *x.1).map(|x| *x.0 * *x.0).collect()
    }

    /// The program at all parties and at a coordinator, which may change the opened squares (round None) and the sums.
    pub fn run(&self, layout: &Layout, lie: &dyn Fn(Option<usize>, &mut [Fp])) -> Result<Record, Abort> {
        let mut opened = self.opened(layout);
        lie(None, &mut opened);
        let start = |(i, s): (usize, &[Vec<Fp>; 2])| {
            Program::start(layout, FAR, &s[0], &s[1], i == 0, opened.clone())
        };
        let mut parties = self.shares.iter().enumerate().map(start).collect::<Result<Vec<_>, _>>()?;
        let mut hub = Program::start(layout, FAR, &[], &[], false, opened.clone())?;
        for r in 0..=layout.rounds() {
            let mut sums = vec![Fp::ZERO; layout.openings(r)];
            for p in parties.iter_mut() {
                let own = p.next().expect("a round");
                assert_eq!(own.len(), sums.len());
                sums.iter_mut().zip(own.iter()).for_each(|(s, &x)| *s = *s + x);
            }
            assert!(hub.next().expect("a round").is_empty());
            lie(Some(r), &mut sums);
            parties.iter_mut().chain([&mut hub]).for_each(|p| p.take(&sums));
        }
        assert!(hub.next().is_none() && parties.iter_mut().all(|p| p.next().is_none()));
        let (record, seen) = (parties.remove(0).record(), hub.record());
        assert!(record.opened == seen.opened && record.spare == seen.spare && record.squares == seen.squares);
        Ok(record)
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
        let each: Vec<_> = self.shares.iter().map(|s| lanes.shares(&s[0])).collect();
        (0..each[0].len()).map(|x| each.iter().fold(Fp::ZERO, |s, v| s + v[x])).collect()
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
