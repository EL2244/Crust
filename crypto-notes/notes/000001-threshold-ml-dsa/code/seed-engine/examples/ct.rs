//! A set-up, small batches of each kind and runs for ct.sh, in each field of points and both forms of streams.
#[path = "../tests/common/mod.rs"]
mod common;

use common::covered::{Parted, first, folded, pairs, second};
use common::dots::{Dots, SHAPES, WIDE};
use common::large::Large;
use common::programs::{Adder, Exact, Products, Spread};
use common::rings::{Primes, Rings};
use common::short::Short;
use common::signer::{Attempt, SETTINGS, metered};
use common::ties::Ties;
use common::{dealt, generated, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use seed_engine::draw::outside;
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::pieces::Pieces;
use seed_engine::program::{Family, Parties, Program, Ring};

fn main() {
    let flat = Parties { folds: false, ..parties(1, 4, 5) };
    #[cfg(not(feature = "whitened"))]
    let least = Long::Aes;
    #[cfg(feature = "whitened")]
    let least = Long::Whitened;
    for (n, long, parties) in
        [(3, least, parties(1, 3, 3)), (5, Long::Keccak, flat), (16, Long::Aes, parties(1, 3, 4))]
    {
        let (terms, seeds, mut m) = (Terms { long, ..terms(n, 1) }, Seeds::Fixed("ct"), Meter::new(n));
        let keys = if n == 5 { generated(&mut m, &terms, seeds) } else { dealt(&terms, seeds) };
        let terms = keys[0].terms;
        let adder = Adder::new(&terms, parties, 600).expect("a program");
        adder.check(&honest(&mut m, &keys, &adder, seeds, 0).expect("a pass"));
        let exact = Exact::new(&terms, parties, 1100).expect("a program");
        exact.check(&honest(&mut m, &keys, &exact, seeds, 1).expect("a pass"));
        let long = Products::new(&terms, parties, 70_000, 2).expect("a program");
        assert_eq!(long.wrong(&honest(&mut m, &keys, &long, seeds, 2).expect("a pass")), 0);
        for (wide, folds) in [(false, true), (true, true), (false, false), (true, false)] {
            if folds || !parties.folds {
                let rings = Rings::new(&terms, Parties { folds, ..parties }, wide);
                assert_eq!(rings.wrong(&honest(&mut m, &keys, &rings, seeds, 3).expect("a pass")), 0);
            }
        }
        let primes = Primes::new(&terms, parties);
        assert_eq!(primes.wrong(&honest(&mut m, &keys, &primes, seeds, 4).expect("a pass")), [0; 4]);
        if n < 16 {
            let large = Large::new(&terms, Parties { outsiders: 0, ..parties });
            large.check(&honest(&mut m, &keys, &large, seeds, 5).expect("a pass"));
        }
        let (mut pieces, mut words, runs) =
            (Pieces::new(&keys[0], &[2; 64]), vec![0; 90], [(7, 5), (99, 40)]);
        pieces.read(0, &runs, &mut words);
        pieces.fix(&runs);
        pieces.fill(1);
        let _ = (pieces.filled().len(), pieces.spare(0, 3), pieces.spare_under(0, 4, 1 << 63));
        zeroize::Zeroize::zeroize(&mut words);
        for count in [30, 40_000] {
            let mut p = Program::new(&terms, parties);
            for ring in [Ring::Z(13), Ring::Z(17), Ring::Z(41), Ring::P, Ring::K, Ring::F, Ring::Large] {
                p.source(Family::All, ring, if ring == Ring::K || ring == Ring::F { 3 } else { count });
            }
            p.source(Family::Known(0, 0), Ring::P, count);
            p.source_up(count);
            p.source_down(count);
            p.source_small(count);
            outside(&keys[0], &p.outside().expect("a program"), &[1; 64]);
        }
        let short = Short::new(&terms, Parties { outsiders: 0, ..parties }, 700).expect("a program");
        assert_eq!(short.wrong(&honest(&mut m, &keys, &short, seeds, 3).expect("a pass")), (0, 0));
    }
    let (terms, seeds, mut m) = (Terms { slots: 2, ..terms(4, 1) }, Seeds::Fixed("ct"), Meter::new(4));
    let short = Short::new(&terms, Parties { wide: 15, outsiders: 0, ..flat }, 700).expect("a program");
    assert_eq!(
        short.wrong(&honest(&mut m, &dealt(&terms, seeds), &short, seeds, 0).expect("a pass")),
        (0, 0)
    );
    for (among, lanes) in [((common::terms(3, 1), parties(1, 3, 3)), 1100), (common::ties::spare(1), 40)] {
        let ties = Ties::new(among, lanes);
        honest(&mut Meter::new(among.0.n), &dealt(&among.0, seeds), &ties, seeds, 0).expect("a pass");
    }
    let spare = |n| Terms { slots: 2, ..common::terms(n, 1) };
    for (t, folds) in [(common::terms(3, 1), true), (spare(4), false), (common::terms(16, 1), true)] {
        for (ring, shapes) in [(Ring::Bit, [&SHAPES[..], &WIDE[..]].concat()), (Ring::Short, SHAPES.to_vec())]
        {
            let dots = Dots::new(&t, ring, folds, &shapes, 0);
            let end = honest(&mut Meter::new(t.n), &dealt(&t, seeds), &dots, seeds, 0).expect("a pass");
            assert_eq!(dots.wrong(&end), (0, 0));
        }
    }
    for (n, f, slots, online, flat) in [SETTINGS[2], SETTINGS[3], SETTINGS[6]] {
        let t = common::signer::terms(n, f, slots);
        metered(&mut Meter::new(n), &dealt(&t, seeds), &Attempt::new(&t, 1), online, flat).expect("a run");
    }
    // Slots, with points in GF(16) and in GF(256).
    for n in [4, 15] {
        let (p, seeds, mut m) =
            (Spread::new(&Terms { slots: 2, ..common::terms(n, 1) }, 300), Seeds::Fixed("ct"), Meter::new(n));
        let keys = if n == 4 { generated(&mut m, &p.terms, seeds) } else { dealt(&p.terms, seeds) };
        let p = Spread::new(&keys[0].terms, 300);
        assert_eq!(p.wrong(&honest(&mut m, &keys, &p, seeds, 0).expect("a pass")), (0, 0));
        for wide in [false, true] {
            let rings = Rings::new(&p.terms, p.plan.parties(), wide);
            assert_eq!(rings.wrong(&honest(&mut m, &keys, &rings, seeds, 1).expect("a pass")), 0);
        }
    }
    // Both set-ups on families, the stored form for signers, folds on slots in three rings, and parts.
    let ((t, among), [covering, signers], mut m) = (folded(6, 2, 2), pairs(), Meter::new(6));
    let keys: Vec<_> = first(&mut m, &t, &covering, seeds).unwrap().into_iter().flatten().collect();
    let more = second(&mut m, &keys, &signers, seeds).unwrap().remove(0).unwrap();
    assert!(Keys::decode_on(&signers, &more.encode()).unwrap().beside(&keys[0]));
    let (t, parted) = (keys[0].terms, Parted::new((keys[0].terms, among), 70_000, true));
    assert_eq!(parted.wrong(&honest(&mut m, &keys, &parted, seeds, 0).expect("a pass")), 0);
    for wide in [false, true] {
        let mut p = Program::new(&t, among);
        p.on_covering();
        let rings = Rings::of(p, &t, among.preparers, wide);
        assert_eq!(rings.wrong(&honest(&mut m, &keys, &rings, seeds, 1).expect("a pass")), 0);
    }
}
