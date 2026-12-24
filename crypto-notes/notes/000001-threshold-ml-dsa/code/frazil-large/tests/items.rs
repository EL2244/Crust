//! The items of real batches against their values in the clear.
use frazil_large::batch::{self, Batch};
use frazil_large::items::{Items, Made, Order, Seat};
use frazil_large::profile::{AHEAD, BOTH, CELLS, PLACES, Profile};
use frazil_large::{ideal, view};
use harness::seed::Seeds;
use large_engine::base::{Base, Bit, Planes, Q, Small, Wide};
use large_engine::keys::{self, Request, Salt};
use large_engine::points;
use large_engine::relay::Relay;

/// What all holders hold after a batch, and the key.
fn run(p: &Profile, order: Order) -> (Vec<Made>, Vec<i64>) {
    let (seeds, keys) = (Seeds::Run(1), keys::deal(&p.terms, &[1; 64]));
    let (shares, secret) = ideal::keys(p, &keys, &[2; 64]);
    let salts: Vec<_> =
        keys.iter().map(|k| Salt::draw(k, shares[0].group().kid(), &seeds.get("salt", k.me(), 0))).collect();
    let (kid, all) = (*shares[0].group().kid(), salts.iter().map(Salt::bytes).collect());
    let request = Request { kid, setup: keys[0].name(), body: order.encode(), salts: all };
    let start = |(j, salt): (usize, _)| {
        let (key, seat) =
            ((&shares[j], &keys[j], &shares[j].points().ring), Seat { profile: *p, load: [0; 64] });
        Batch::start(key, salt, &request, (&order, &seat), &seeds.get("own", j, 0))
    };
    let (mut runs, mut sent): (Vec<_>, Vec<_>) =
        salts.into_iter().enumerate().map(|x| start(x).unwrap()).unzip();
    let mut relay = Relay::new(batch::plan(p, &order).unwrap(), &request).unwrap();
    while !relay.ended() {
        let replies = relay.round(&sent).unwrap();
        let step = |(j, r): (usize, &mut Batch)| r.step(&replies[j], &seeds.get("note", j, 0)).unwrap();
        sent = runs.iter_mut().enumerate().filter_map(step).collect();
    }
    (runs.into_iter().map(|r| r.made().unwrap()).collect(), secret)
}

/// The first slots, from the last degree + 1 holders.
fn slots<B: Base>(p: &Profile, all: Vec<&Planes<B>>, count: usize, degree: usize) -> Planes<B> {
    let last: Vec<usize> = (p.terms.n - degree - 1..p.terms.n).collect();
    let at: Vec<_> = (0..count).map(|s| p.terms.slot::<B>(s)).collect();
    let data = last.iter().flat_map(|j| all[*j].data.clone()).collect();
    let known = Planes { planes: all[0].planes * last.len(), count: all[0].count, data };
    points::expand::<B>(&points::lagrange::<B>(&view::nodes::<B>(p, &last), &at), last.len()).times(&known)
}

fn lane<B: Base>(x: &Planes<B>, slot: usize, b: usize, wire: usize) -> u64 {
    let out = points::lane_out::<B>(b);
    (0..8).fold(0, |s, c| B::add(s, B::mul(out[c], B::get(x.plane(8 * slot + c), wire))))
}

#[test]
fn nonces_follow_their_tables_and_u_is_true() {
    for (t, n, f, count, short) in [(5, 7, 2, 11usize, false), (9, 13, 4, 15, true), (9, 13, 4, 3, false)] {
        let p = Profile::row(t, n, f).unwrap();
        let (d, f, sets) = (p.terms.degree(), p.terms.f, count.div_ceil(p.values()));
        let (made, s) = run(&p, Order { kits: false, count, short });
        let all: Vec<_> =
            made.iter().map(|m| if let Items::Nonces(x) = &m.items { x } else { panic!() }).collect();
        let x = slots::<Small>(&p, all.iter().map(|a| &a.x).collect(), p.terms.slots, d);
        let u = slots::<Small>(&p, all.iter().map(|a| &a.u).collect(), 1, f);
        let mu = slots::<Q>(&p, all.iter().map(|a| &a.mu).collect(), p.terms.slots, d);
        assert!((0..p.terms.slots).all(|c| mu.plane(c).iter().all(|v| *v == 0) == (c >= p.turns())));
        let mut squares = [0; 2];
        for a in 0..count {
            let (v, set, signed) = (a % p.values(), a / p.values(), |y: u64| (y as i64) << 47 >> 47);
            let (fold, run) = (all[0].fold, 256 / all[0].fold);
            let place = |i: usize| (fold * v + i % 256 / run, BOTH * set + i / 256 * run + i % run);
            let held: Vec<i64> =
                (0..BOTH).map(place).map(|(v, wire)| signed(lane(&x, v / 4, v % 4, wire))).collect();
            assert!(
                held[..1280].iter().all(|y| y.abs() < 16)
                    && held[1280..].iter().all(|y| y % 2 == 0 && y.abs() < 64)
            );
            let nonce: Vec<i64> = (0..BOTH).map(|i| held[i] >> (i >= PLACES[0]) as usize).collect();
            (0..BOTH).for_each(|i| squares[(i >= PLACES[0]) as usize] += nonce[i] * nonce[i]);
            let got = (0..256).map(|k| signed(lane(&u, 0, k % 4, 64 * (sets * v + set) + k / 4)));
            assert!(got.eq(ideal::star(&nonce, &s).iter().map(|y| signed(*y as u64))));
        }
        for (a, variance) in [(0, 8.0 / 3.0), (1, 8.0)] {
            assert!((squares[a] as f64 / (count * PLACES[a]) as f64 / variance - 1.0).abs() < 0.07);
        }
    }
}

/// The verdict bits name a cell and the high part of the coin. The cell is that of the mask, or the next one.
#[test]
fn kits_hold_their_cell_their_coin_and_a_cover_with_trace_zero() {
    let (p, count) = (Profile::row(5, 7, 2).unwrap(), 576);
    let (made, sets) = (run(&p, Order { kits: true, count, short: false }).0, count / p.values());
    let all: Vec<_> = made.iter().map(|m| if let Items::Kits(x) = &m.items { x } else { panic!() }).collect();
    let rho = slots::<Wide>(&p, all.iter().map(|a| &a.rho).collect(), 1, 2);
    let cover = slots::<Wide>(&p, all.iter().map(|a| &a.cover).collect(), 1, 2);
    let bits = slots::<Bit>(&p, all.iter().map(|a| &a.bits).collect(), 1, 2);
    let (mut highs, mut carries, mut weight) = (0, 0.0, 0.0);
    assert!(bits.data[bits.words()..].iter().all(|w| *w == 0));
    for y in 0..count {
        let (v, set) = (y % p.values(), y / p.values());
        let b: Vec<u8> =
            (0..CELLS).map(|j| Bit::get(bits.plane(0), CELLS * (sets * v + set) + j) as u8).collect();
        let (mask, high) =
            (lane(&rho, 0, v % 4, v / 4 * sets + set), b.iter().sum::<u8>() as usize - AHEAD - 1);
        let fits = |carry: &usize| b == ideal::verdicts(((mask >> 57) as usize + carry) % CELLS, high);
        let carry = (0..2).find(fits).unwrap();
        if high < CELLS - 1 - AHEAD {
            (carries, weight) = (carries + carry as f64, weight + (mask << 7) as f64 / 2f64.powi(64));
        }
        highs += high;
        assert_eq!(view::trace(&core::array::from_fn(|c| cover.plane(c)[y])), 0);
    }
    let circle = 4f64.powi(17) * 3.0 / (8.0 * 516.0 * mldsa::Q as f64);
    let ratio = (-circle / CELLS as f64).exp();
    let mean = (1..CELLS - AHEAD).map(|i| ratio.powi(i as i32)).sum::<f64>();
    assert!((highs as f64 / count as f64 - mean).abs() < 6.0 && (carries - weight).abs() < 30.0);
}

/// The trusted party of the other tests draws on the laws of real batches.
#[test]
fn the_trusted_party_follows_the_same_laws() {
    let (mut s, mut squares, count) = (large_engine::hash::oracle("frazil-large/test", &[]), [0; 2], 40);
    for x in (0..count).map(|_| ideal::nonce(&mut s)) {
        assert!(x[..1280].iter().all(|y| y.abs() < 16) && x[1280..].iter().all(|y| y.abs() < 32));
        assert!(x.iter().sum::<i64>().abs() < 600);
        (0..BOTH).for_each(|i| squares[(i >= PLACES[0]) as usize] += x[i] * x[i]);
    }
    for (a, variance) in [(0, 8.0 / 3.0), (1, 8.0)] {
        assert!((squares[a] as f64 / (count * PLACES[a]) as f64 / variance - 1.0).abs() < 0.03);
    }
    let circle = 4f64.powi(17) * 3.0 / (8.0 * 516.0 * mldsa::Q as f64);
    let (ratio, count, mut highs, mut carries) = ((-circle / CELLS as f64).exp(), 20_000, 0, [0.0; 2]);
    for (mask, b) in (0..count).map(|_| ideal::kit(&mut s)) {
        let high = b.iter().sum::<u8>() as usize - AHEAD - 1;
        let fits = |carry: &usize| b == ideal::verdicts(((mask >> 57) as usize + carry) % CELLS, high);
        let carry = (0..2).find(fits).unwrap();
        if high < CELLS - 1 - AHEAD {
            carries = [carries[0] + carry as f64, carries[1] + (mask << 7) as f64 / 2f64.powi(64)];
        }
        highs += high;
    }
    let mean = (1..CELLS - AHEAD).map(|i| ratio.powi(i as i32)).sum::<f64>();
    assert!((highs as f64 / count as f64 - mean).abs() < 1.0 && (carries[0] - carries[1]).abs() < 250.0);
}
