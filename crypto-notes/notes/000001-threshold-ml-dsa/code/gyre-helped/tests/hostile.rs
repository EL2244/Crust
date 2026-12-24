//! Altered messages cause no panic, no unbounded work, no false key, no false product and no false signature. Each
//! phase has a campaign of its own on short runs: key generation in both settings, one batch of a small program on two
//! lanes, and a hand-off with signing on the test dealer's keys. In the default time the changes reach every message
//! of a batch and of signing, and a part of those of key generation (HOSTILE_SECONDS=0 runs all cases).
mod common;
#[path = "support/run.rs"]
mod run;

use gyre_helped::engine::Helper;
use gyre_helped::field::{add, centre, mul, sub};
use gyre_helped::key::{N1, N2, poly_of};
use gyre_helped::pack::{Geometry, dot, point, weights};
use gyre_helped::shows::{Fresh, Kind, Out, Program, Show};
use gyre_helped::sign::Signer;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use run::Cell;

#[global_allocator]
static WATCH: Watch = Watch;

/// Key generation. If all parties end with keys, they hold one public key, and two sets of T shares give one short
/// s1 whose t - A s1 is short.
fn generate(meter: &mut Meter, cell: &Cell, seeds: Seeds) -> Result<(), String> {
    let mut parties = run::keygen(meter, &cell.committee().unwrap(), seeds)?;
    let holders: Vec<_> = parties.iter_mut().filter_map(|p| p.holder_key()).collect();
    let publics = run::publics(&parties)?;
    assert!(
        publics
            .iter()
            .all(|p| (p.pk(), p.t(), p.kid()) == (publics[0].pk(), publics[0].t(), publics[0].kid()))
    );
    let s1 = |from: usize| -> Vec<u32> {
        let row = weights(&(from..from + cell.t).map(point).collect::<Vec<_>>(), &[0]).remove(0);
        let column = |c: usize| holders[from..from + cell.t].iter().map(|h| h.s1()[c]).collect::<Vec<_>>();
        (0..N1).map(|c| dot(&row, &column(c))).collect()
    };
    let secret = s1(0);
    assert_eq!(secret, s1(cell.n - cell.t), "shares off degree T - 1");
    let mut a_s1 = [[0u32; 256]; 6];
    publics[0].stock().a.times(&[0, 1, 2, 3, 4].map(|i| poly_of(&secret, i)), &mut a_s1);
    let s2 = (0..N2).map(|c| sub(publics[0].t()[c], a_s1[c / 256][c % 256]));
    assert!(secret.iter().copied().chain(s2).all(|v| centre(v).abs() <= 4), "a key that is not short");
    Ok(())
}

#[test]
fn key_generation_among_the_holders_refuses_or_bears_each_change() {
    let cell = Cell::a(2, 3, 1, 1);
    campaign(|| Meter::new(3), |meter, seeds| generate(meter, &cell, seeds)).assert_clean();
}

#[test]
fn key_generation_with_keyless_helpers_refuses_or_bears_each_change() {
    let cell = Cell::b(2, 3, 3, 1, 1, 1);
    campaign(|| Meter::new(6), |meter, seeds| generate(meter, &cell, seeds)).assert_clean();
}

/// A program of two rounds on fresh a and b. It keeps a (b + i) and opens b (a + i) for 12 values of i, so that the
/// check folds twice, and then keeps (a b) b.
#[derive(Default)]
struct Small {
    round: usize,
    /// The points of a, b, a b and a b b.
    points: [u32; 4],
    /// The points of a (b + i).
    kept: Vec<u32>,
    /// The lanes of b (a + i).
    opened: Vec<Vec<u32>>,
}

impl Program for Small {
    fn fresh(&self) -> usize {
        2
    }
    fn shows(&self) -> [usize; 2] {
        [13, 12]
    }
    fn ask(&mut self, fresh: &mut Fresh) -> Vec<Show> {
        self.round += 1;
        match self.round {
            1 => {
                let (a, b) = (fresh.take(), fresh.take());
                self.points = [a, b, 0, 0];
                let pair =
                    |i| [Show::product(a, add(b, i), Kind::Keep), Show::product(b, add(a, i), Kind::Open)];
                (0..12).flat_map(pair).collect()
            }
            2 => vec![Show::product(self.points[2], self.points[1], Kind::Keep)],
            _ => Vec::new(),
        }
    }
    fn take(&mut self, outs: &[Out]) {
        self.points[1 + self.round] = outs[0].point();
        if self.round == 1 {
            self.kept = outs.iter().step_by(2).map(Out::point).collect();
            self.opened = outs.iter().skip(1).step_by(2).map(Out::lanes).collect();
        }
    }
}

/// One batch at five helpers. If all pass, they saw one view, and each lane holds the true products.
fn multiply(meter: &mut Meter, geo: &Geometry, seeds: Seeds) -> Result<(), String> {
    meter.begin(Phase::Offline);
    let task = seeds.get("task", 0, 0);
    let helper = |a: usize| {
        let keys = (0..geo.m).map(|b| seeds.get("pair", a.min(b), a.max(b) as u64)).collect();
        Helper::new(geo, a, keys, [1; 64], task, &seeds.get("seed", a, 0), Small::default())
    };
    let mut helpers: Vec<_> = (0..geo.m).map(helper).collect();
    run::batch(meter, geo, &mut helpers, &task)?;
    let programs: Vec<&Small> = helpers.iter().map(|h| h.program().unwrap()).collect();
    let lanes = |points: Vec<u32>| {
        assert!(geo.fits(&points, geo.d), "a sharing off degree");
        geo.lanes(&points)
    };
    let [a, b, ab, abb] = [0, 1, 2, 3].map(|i| lanes(programs.iter().map(|p| p.points[i]).collect()));
    for s in 0..geo.k {
        assert_eq!((ab[s], abb[s]), (mul(a[s], b[s]), mul(ab[s], b[s])), "a false product");
    }
    for i in 0..12 {
        let due = |x: &[u32], y: &[u32]| -> Vec<u32> {
            (0..geo.k).map(|s| mul(x[s], add(y[s], i as u32))).collect()
        };
        assert_eq!(lanes(programs.iter().map(|p| p.kept[i]).collect()), due(&a, &b), "a false product");
        assert!(programs.iter().all(|p| p.opened[i] == due(&b, &a)), "a false opening");
    }
    assert!(helpers.iter().all(|h| h.digest() == helpers[0].digest()), "a split view");
    Ok(())
}

#[test]
fn a_batch_refuses_or_bears_each_change() {
    let geo = Geometry::new(5, 1, 2).unwrap();
    campaign(|| Meter::new(5), |meter, seeds| multiply(meter, &geo, seeds)).assert_clean();
}

/// The dealer's draw on which, in both honest runs of the campaign, an attempt fails and a later one signs.
const DRAW: u64 = 16;

/// A hand-off of two groups of two lanes in setting B, then attempts until one signs. The meter checks the signature
/// with the stock verifiers.
fn sign(meter: &mut Meter, seeds: Seeds, draw: u64) -> Result<usize, String> {
    let message = b"a message";
    let cell = Cell::b(2, 3, 5, 1, 2, 2);
    let label = harness::hex(&seeds.get::<8>("dealer", 0, draw));
    let dealt = common::deal(common::Shape { t: 2, n: 3, m: 5, h: 1, k: 2, same: false }, &label);
    let mut batch = common::prepare(&dealt, &label, cell.groups);
    let (public, publics) = (&dealt.public, [&dealt.public; 8]);
    let mut senders = Vec::new();
    for (a, sender) in common::senders(&dealt, &mut batch).into_iter().enumerate() {
        senders.push(run::Sending::new(&cell, a, sender, &batch.rid, &batch.shown.concat())?);
    }
    let mut signers: Vec<Option<Signer>> = (0..cell.m).map(|_| None).collect();
    signers.extend(dealt.signers().into_iter().map(Some));
    meter.begin(Phase::Offline);
    let handed = run::hand_off(meter, &cell, &publics, &mut senders, &mut signers, 0, seeds)?;
    meter.begin(Phase::Online);
    for (failed, place) in run::live(&handed).into_iter().rev().enumerate() {
        if let Some(sig) =
            run::attempt(meter, &publics, &handed, &mut signers, &cell.signers(), place, message)?
        {
            meter.signed_stock(public.pk(), b"", message, &sig);
            return Ok(failed);
        }
    }
    Err("no attempt passed".into())
}

#[test]
fn a_hand_off_and_signing_refuse_or_bear_each_change() {
    for label in ["hostile/first", "hostile/second"] {
        let failed = sign(&mut Meter::new(8), Seeds::Fixed(label), DRAW);
        assert!(failed.is_ok_and(|n| n > 0), "the honest run holds a failed attempt and a signature");
    }
    campaign(|| Meter::new(8), |meter, seeds| sign(meter, seeds, DRAW)).assert_clean();
}
