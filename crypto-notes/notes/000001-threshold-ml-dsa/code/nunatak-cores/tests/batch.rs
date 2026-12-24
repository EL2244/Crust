//! Batches on the real engine, against the values in the clear.
#[allow(dead_code)]
#[path = "common/clear.rs"]
mod clear;
#[allow(dead_code)]
#[path = "common/deal.rs"]
mod deal;
#[path = "common/record.rs"]
mod record;
#[allow(dead_code)]
#[path = "common/rig.rs"]
mod rig;

use mldsa::{Q, ring};
use nunatak_cores::Abort;
use nunatak_cores::items::{Name, Order};
use nunatak_cores::layout::Layout;
use nunatak_cores::profile::{BETA, BOUND, Form, G, Profile, Range};
use nunatak_cores::values::grid;
use rig::Rig;
use seed_engine::keys::{Long, Terms, sets};

/// Three batches: all new, a mix, and all carried.
fn three(form: Form, f: usize, n: usize, stages: usize) {
    three_of(
        if n == 0 { Profile::packed(form, f, stages) } else { Profile::row(form, f, n, stages) }.unwrap(),
    );
}

fn three_of(p: Profile) {
    let (mut rig, stages) = (Rig::of(p), p.stages);
    let (first, parts) = (rig.fresh(3), 1 + stages);
    let a = clear::checked(&mut rig, &first);
    let of = |batch, k: usize, part| Some(Name { batch, index: k * parts + part });
    let mut mixed = rig.fresh(3);
    mixed.attempts[0][0] = of(a, 2, 0);
    mixed.attempts[1][stages] = of(a, 0, stages);
    mixed.attempts[2] = (0..parts).map(|part| of(a, 1, part)).collect();
    let b = clear::checked(&mut rig, &mixed);
    let mut old = rig.fresh(1);
    old.attempts[0] = (0..parts).map(|part| if part == 0 { of(b, 1, 0) } else { of(b, 0, part) }).collect();
    clear::checked(&mut rig, &old);
}

#[test]
fn exact_batches_give_true_values() {
    three(Form::Exact, 1, 3, 3);
    three(Form::Exact, 2, 6, 1);
    three(Form::Exact, 4, 9, 3);
}

#[test]
fn coarse_batches_give_true_values() {
    three(Form::Coarse, 1, 4, 6);
    three(Form::Coarse, 2, 5, 3);
    three(Form::Coarse, 4, 9, 3);
}

#[test]
fn batches_on_slots_give_true_values() {
    for (f, stages) in [(2, 3), (3, 6), (4, 1)] {
        three(Form::Exact, f, 0, stages);
        three(Form::Coarse, f, 0, stages);
    }
    for form in [Form::Exact, Form::Coarse] {
        three_of(Profile::packed(form, 3, 3).unwrap().approved_by(3).unwrap());
    }
}

#[test]
fn joint_masks_give_true_values() {
    for f in [6, 8] {
        let mut rig = Rig::new(Form::Exact, f, 2 * f + 1, 3);
        let order = rig.fresh(1);
        clear::checked(&mut rig, &order);
    }
}

/// The kept carries of one addition, from the lengths of its columns, as calc/variants/_cores.py counts them.
fn shows(columns: &[usize]) -> usize {
    let (mut sum, mut carry) = (0, 0);
    for column in &columns[..columns.len() - 2] {
        carry = (column + carry) / 2;
        sum += carry;
    }
    sum + (columns[columns.len() - 2] + carry > 1) as usize
}

#[test]
fn plans_have_the_priced_rows_and_lists() {
    for (form, f) in [Form::Exact, Form::Coarse].map(|form| [1, 2, 3, 4, 6, 8].map(|f| (form, f))).concat() {
        let (p, n) = (Profile::row(form, f, 2 * f + 1, 3).unwrap(), 2 * f + 1);
        let (chain, t, terms) =
            (p.chain(), p.t(), Terms { n, f, holders: [0; 64], long: Long::Aes, slots: 1 });
        let order = Order { signers: (1 << t) - 1, approvers: 0, attempts: vec![vec![None; 4]; 8] };
        let (layout, plan) = Layout::new(&p, &terms, (1 << n) - 1, &order).unwrap();
        let item = |digits: usize, top: usize, further: usize| {
            let inner: usize = chain.inner.iter().map(|a| shows(&vec![a.len(); digits + top])).sum();
            let line = |a: &Vec<_>| shows(&[vec![a.len(); digits], vec![a.len() + further; top]].concat());
            inner + chain.lines.iter().map(line).sum::<usize>()
        };
        let (first, second) = (8 * p.groups(1280), 24 * p.groups(512));
        let (dealers, attempt) =
            (if f < 4 { f } else { n }, p.middle - 1 + shows(&[t + 2, t + 1, t + 1, t + 1]));
        let kept =
            first * item(p.nonce_digits, 3, t) + second * item(p.block_digits, 4, 0) + 8 * 1536 * attempt;
        assert_eq!(plan.rows().0, kept + dealers * (2 * first + 3 * second) + 8 * 3 * 1280);
        // All but the link and the check: carries, lists, squares, terms and tags of the first signer, and one digit of
        // g for each turn.
        let odd = |w: usize| (w >> w.trailing_zeros()).next_power_of_two().trailing_zeros() as usize;
        let own = match form {
            Form::Exact => odd(p.masks[0]) * 1280 + (odd(p.masks[2]) + 23) * 1536,
            Form::Coarse => p.cell_bits * 1536,
        };
        let dealt = if f < 4 { 0 } else { 25 * first + 26 * second };
        let bits = kept
            + dealt
            + 8 * (own + 3usize.div_ceil(t) * 1280 + 512 * t)
            + 23 * p.joint_bits(8 * 1280, 8 * 1536);
        let sent: usize = (1..=plan.rounds()).map(|r| plan.sent(r, 0)).sum();
        assert!(bits / 8 < sent && sent < bits / 8 + 23_000, "{p:?} {} {sent}", bits / 8);
        assert_eq!(plan.round(layout.tags[0].bits.0), plan.weighed() + 1);
        assert!(plan.rounds() + 3 <= if form == Form::Exact { 45 } else { 42 });
    }
}

/// The rank modulo q of the columns outside a set.
fn rank(matrix: &[Vec<i32>], without: u32) -> usize {
    let kept = |row: &Vec<i32>| {
        (0..row.len()).filter(|i| without >> i & 1 == 0).map(|i| ring::from_signed(row[i])).collect()
    };
    let (mut rows, mut rank): (Vec<Vec<u32>>, _) = (matrix.iter().map(kept).collect(), 0);
    for column in 0..rows[0].len() {
        if let Some(r) = (rank..rows.len()).find(|&r| rows[r][column] != 0) {
            rows.swap(rank, r);
            let (pivot, inverse) = (rows[rank].clone(), seed_engine::fq::inverse(rows[rank][column]));
            for row in &mut rows[rank + 1..] {
                let factor = ring::mul(row[column], inverse);
                row.iter_mut().zip(&pivot).for_each(|(x, p)| *x = ring::sub(*x, ring::mul(factor, *p)));
            }
            rank += 1;
        }
    }
    rank
}

#[test]
fn matrices_keep_their_rank_without_any_f_columns() {
    for f in [1, 2, 3, 4, 6, 8] {
        let chain = Profile::row(Form::Exact, f, 2 * f + 1, 3).unwrap().chain();
        let matrix = chain.matrix().0;
        let least =
            |count| sets(chain.summands, count, 0).into_iter().map(|u| rank(&matrix, u)).min().unwrap();
        assert!(least(f) == matrix.len() && least(f + 1) < matrix.len());
    }
}

/// Whether (T4), and (T1) with (T2), leave a value on each line, for each remainder and each w_1.
fn leaves_values(p: &Profile) -> [bool; 2] {
    let (q, t, (sum, sum2), edge) = (Q as i64, p.t() as i64, p.mask_sums(), G / 2 - BETA);
    let rests = (0..Q).map(|d| grid(d, p.middle).1);
    let ends = rests.fold([0, 0], |[least, most], rest| [least.min(rest), most.max(rest)]);
    let nonce = |r: &Range| {
        let from = (r.nonce.1 + 8 * BETA).max(8 * (G + sum - r.centres.0 - BOUND) + 7 * t);
        from.max(0) < (q - r.nonce.0 - 8 * BETA).min(8 * (G - r.centres.0 + BOUND) - 6).min(q)
    };
    // The least value that passes the lower ends must pass the upper ends.
    let block = |r: &Range, rest: i64, w1: i64| {
        let least = |low: i64| -(15 * t - (low + w1 - 8 * G)).div_euclid(16) - sum2 + r.centres.1;
        let from = 15 * t + 1 - 16 * (edge - sum2 + r.centres.1) + 8 * G - w1;
        assert!(least(from) > -edge && least(from - 1) <= -edge);
        let low = from.max(rest + r.block.1 + 16 * BETA).max(0);
        low < (rest + q - r.block.0 - 16 * BETA).min(q)
            && (low + w1 - 8 * G).div_euclid(16) + r.centres.1 < edge
    };
    let all = |r: &Range| ends.iter().all(|&rest| (0..16).all(|w1| block(r, rest, w1)));
    [p.ranges().iter().all(nonce), p.ranges().iter().all(all)]
}

#[test]
fn profiles_meet_the_bounds_of_the_proofs() {
    let both =
        |row: &dyn Fn(Form) -> Option<Profile>| (row(Form::Exact).unwrap(), row(Form::Coarse).unwrap());
    let mut all = [1, 2, 3, 4, 6, 8].map(|f| both(&|form| Profile::row(form, f, 29, 6))).to_vec();
    for (f, more) in [2, 3, 4, 8].map(|f| [(f, 0), (f, f)]).concat() {
        all.push(both(&|form| Profile::packed(form, f, 1)?.approved_by(more)));
    }
    for (exact, coarse) in all {
        let [w, i, w2, i2] = exact.masks;
        assert!((w * i) % 9 == 0 && (w2 * i2) % 9 == 0 && i.is_power_of_two() && i2.is_power_of_two());
        assert!(exact.middle <= exact.block_digits && coarse.middle + 4 <= coarse.cell_bits);
        assert_eq!(leaves_values(&exact), [true; 2]);
        let wide = |masks| leaves_values(&Profile { masks, ..exact });
        assert_eq!([wide([9 << 17, i, w2, i2]), wide([w, i, 9 << 16, i2])], [[false, true], [true, false]]);
        for range in coarse.ranges() {
            assert!(range.nonce.0 + range.nonce.1 <= 8000 && range.block.0 + range.block.1 < Q as i64 - 64);
        }
        // The error that cells leave in w stays under 61,000.
        let (cell, grid) =
            ((Q as usize - 1) >> coarse.cell_bits, 1 << (coarse.cell_bits - coarse.middle - 4));
        assert!(cell * (coarse.t() + grid + 1) / 2 + 5 * coarse.t() < 61_000);
    }
    assert!(Profile::row(Form::Exact, 5, 11, 3).is_none() && Profile::row(Form::Exact, 2, 4, 3).is_none());
    assert!(Profile::row(Form::Exact, 2, 5, 2).is_none() && Profile::row(Form::Coarse, 2, 32, 3).is_none());
}

#[test]
fn sets_outside_the_profile_are_refused() {
    let p = Profile::row(Form::Exact, 2, 6, 3).unwrap();
    let terms = Terms { n: 6, f: 2, holders: [0; 64], long: Long::Aes, slots: 1 };
    let plan = |terms: &Terms, signers, preparers| {
        Layout::new(&p, terms, preparers, &Order { signers, approvers: 0, attempts: vec![vec![None; 4]] })
            .err()
    };
    assert_eq!(plan(&terms, 0b111, 0b11111), None);
    for (signers, preparers) in [
        (0b11, 0b11111),
        (0b1111, 0b11111),
        (0b111, 0b1111),
        (0b111, 0b111111),
        (0b111, 0b111110),
        (0b111, 0b1001111),
    ] {
        assert_eq!(plan(&terms, signers, preparers), Some(Abort::Order));
    }
    assert_eq!(plan(&Terms { f: 1, ..terms }, 0b111, 0b11111), Some(Abort::Order));
    assert_eq!(plan(&Terms { n: 7, ..terms }, 0b111, 0b11111), Some(Abort::Order));
}

#[test]
fn bodies_of_another_form_are_refused() {
    let p = Profile::row(Form::Exact, 1, 3, 1).unwrap();
    let name = |batch, index| Some(Name { batch: [batch; 64], index });
    let order = Order {
        signers: 3,
        approvers: 0,
        attempts: vec![vec![name(1, 2), None], vec![name(2, 0), name(1, 1)]],
    };
    let body = order.encode();
    assert_eq!(Order::decode(&p, &body), Ok(order));
    let changed = |at: usize, to: &[u8]| {
        let mut b = body.clone();
        b[at..at + to.len()].copy_from_slice(to);
        Order::decode(&p, &b)
    };
    // No attempt, a batch listed twice, out of order, never named or not listed, an index beside a 0 or out of range,
    // and an item named twice.
    let refs = 6 + 128;
    let all: [(usize, &[u8]); 8] = [
        (4, &[0]),
        (70, &[1; 64]),
        (refs, &[2, 2, 0, 0, 0, 0, 1]),
        (refs + 6, &[1]),
        (refs + 9, &[3]),
        (refs + 4, &[1]),
        (refs + 1, &[128]),
        (refs + 10, &[2]),
    ];
    assert!(all.iter().all(|(at, to)| changed(*at, to) == Err(Abort::Malformed)));
    assert!(changed(refs + 1, &[127]).is_ok() && changed(0, &[5]).is_ok());
    for len in [0, 5, body.len() - 1] {
        assert_eq!(Order::decode(&p, &body[..len]), Err(Abort::Malformed));
    }
    let many = |count| Order { signers: 3, approvers: 0, attempts: vec![vec![None; 2]; count] }.encode();
    assert!(Order::decode(&p, &many(64)).is_ok() && Order::decode(&p, &many(65)).is_err());
    assert!(Order::decode(&p, &many(0)).is_err());
    // A nonce or a block of attempt 0 that comes again in attempt 2.
    let last = |a, b| {
        let attempts = [[0, 1], [2, 3], [a, b]].map(|x| x.map(|i| name(1, i)).to_vec()).to_vec();
        Order::decode(&p, &Order { signers: 3, approvers: 0, attempts }.encode()).err()
    };
    assert_eq!([last(4, 5), last(0, 5), last(4, 1)], [None, Some(Abort::Malformed), Some(Abort::Malformed)]);
}
