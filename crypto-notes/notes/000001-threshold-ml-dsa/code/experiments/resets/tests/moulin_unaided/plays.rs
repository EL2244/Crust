//! Plays that give the key where no signer is good, and one that shows padded values beside a good signer.
use crate::wire::{CUT, Field, N, PRIMES, Pad, Q2, READY, draw, inverses, joined, read, times};
use crate::world::{Process, Record, Start, World, part, step};
use mldsa::Poly;
use mldsa::ring::{from_signed, multiply};
use moulin_core::field::{Fp, Fq, P, Q};
use moulin_core::hash::{draws_into, g};
use moulin_core::pack::{read_values, write_values};
use moulin_core::shamir::{lagrange, numbers};
use moulin_unaided::engine::{Lattice, Plain};
use resets::Forgery;
use resets::algebra::{forge, from_responses, from_signatures, inverse, minus};

/// Two batches that sign two messages. The signers in fresh draw anew for the second, and the others repeat.
pub fn two_messages(w: &World, fresh: &[usize]) -> Option<Forgery> {
    let draws = [0, 1, 2].map(|i| u64::from(fresh.contains(&i)));
    let (one, two) = (w.record::<Plain>(false, [0; 3], b"one"), w.record::<Plain>(false, draws, b"two"));
    assert!(!one.signatures.is_empty() && !two.signatures.is_empty());
    let with = |a: &Vec<u8>| two.signatures.iter().find_map(|b| from_signatures(a, b));
    forge(w.key.bytes(), &one.signatures.iter().find_map(with)?)
}

fn sum(messages: &[Vec<u8>]) -> Vec<Fp> {
    let add = |a: Vec<Fp>, b: Vec<Fp>| a.iter().zip(b).map(|(&a, b)| a + b).collect();
    messages.iter().map(|m| read_values(m)).reduce(add).unwrap()
}

/// One approved message. Copies taken after the request get a false w, and so other challenges, and then the old reply
/// to the masked check, which cancels the cover of each attempt that passed. A good signer's messages are replayed.
pub fn one_message(w: &World, good: Option<usize>) -> Option<Forgery> {
    let old = w.record::<Plain>(false, [0; 3], b"one");
    let (mut all, request): (Vec<Process<Plain>>, _) =
        (w.batch(false, [0; 3]).unwrap().0, &old.rounds[READY].common);
    let (mut reply, mut picks) = (request.clone(), Vec::new());
    for r in READY + 1..READY + 5 {
        let mut sent = step(w, &mut all, &vec![reply; 3]).unwrap();
        good.inspect(|&g| sent[g] = old.rounds[r].sent[g].clone());
        let mut sums = sum(&sent);
        if r == READY + 1 {
            sums = read_values(&old.rounds[r].common);
            sums.iter_mut().step_by(768).for_each(|x| *x = *x + Fp::reduce(1 << 10));
            picks = w.picks(&old, request, &write_values(&sums));
        }
        reply = if r == READY + 3 { old.rounds[r].common.clone() } else { write_values(&sums) };
    }
    let z = |sums: &[Fp]| -> [Poly; 5] {
        std::array::from_fn(|k| std::array::from_fn(|i| Fq::reduce(sums[256 * k + i].value()).value()))
    };
    let (one, two) = (sum(&old.rounds[READY + 4].sent), read_values::<Fp>(&reply));
    let c = |p: moulin_core::pick::Pick| p.c.map(|x| from_signed(x as i32));
    let both = w.picks(&old, request, &old.rounds[READY + 1].common).into_iter().zip(picks);
    let mut each = both.zip(one.chunks(1_280).zip(two.chunks(1_280)));
    forge(w.key.bytes(), &each.find_map(|((p, q), (a, b))| from_responses(&z(a), &c(p?), &z(b), &c(q?)))?)
}

/// a s in Z[Z]/(Z^N + 1), for a below 2^34 and a small s.
fn product(a: &[i64], s: &[i64]) -> Vec<i64> {
    let mut out = vec![0i64; 2 * N];
    for (j, &s) in s.iter().enumerate() {
        out[j..j + N].iter_mut().zip(a).for_each(|(x, &a)| *x = x.wrapping_add(a.wrapping_mul(s)));
    }
    (0..N).map(|i| out[i] - out[N + i]).collect()
}

/// The values mod P in slots 0, 3, 6 and so on of the party's ciphertext k, from its upload and its secret sk.
fn slots(record: &Record, me: usize, k: usize, sk: &[i64], count: u64) -> Vec<Fp> {
    let field = &record.fields(1, me)[2 + k];
    let sent = read(&field.entry[..1], &record.rounds[1].sent[me][field.sent.clone()]);
    let a = [0, 1].map(|p| draw(&mut g("u/crs", &[b"ct", &[k as u8, 0], &[0, 0], &[p as u8, 0]]), p));
    let cut = |a: &[u64], from: u32, bits: u32| {
        Vec::from_iter(a.iter().map(|x| (x >> from & ((1 << bits) - 1)) as i64))
    };
    let parts = [cut(&a[0], 0, 25), cut(&a[0], 25, 25), cut(&a[1], 0, 34)].map(|a| product(&a, sk));
    let (both, inverses) = (PRIMES[0] as i128 * PRIMES[1] as i128, inverses());
    // The ciphertext is a sk plus the phase. It is 0 modulo prime 0, and travels over prime 0.
    let phase = Vec::from_iter((0..N).map(|i| {
        let first = -(parts[0][i] as i128 + ((parts[1][i] as i128) << 25));
        let second = times(sent[i] as u64, PRIMES[0], PRIMES[1]) as i128 - parts[2][i] as i128;
        let x = joined(
            &[first.rem_euclid(PRIMES[0].into()) as u64, second.rem_euclid(PRIMES[1].into()) as u64],
            &inverses,
        );
        Fp::from_i64((if x as i128 > both / 2 { x as i128 - both } else { x as i128 } % P as i128) as i64)
    }));
    let zeta = Fp::reduce(7).pow((P - 1) / (2 * N as u64));
    let at = |b: u64| zeta.pow(6 * b + 1);
    (0..count).map(at).map(|x| phase.iter().rev().fold(Fp::ZERO, |sum, &c| sum * x + c)).collect()
}

/// No message and no approval. The source of signer me repeats after a batch. A false sum in the reply to its upload
/// moves its key step by 2^60 sk, and sk opens the masks under which it loaded its share of the key.
pub fn no_message(w: &World, record: &Record, me: usize, corrupt: &[usize]) -> Option<Forgery> {
    let lie = |fields: &[Field], common: &mut Vec<u8>, _: &mut Vec<u8>| {
        let kb = fields.iter().find(|f| f.name == "Kb").unwrap();
        let mut x = read(&kb.entry, &common[kb.common.clone()]);
        (0..3).for_each(|k| x[N * k] = (x[N * k] + (1 << 60)) % PRIMES[k] as u128);
        common[kb.common.clone()].copy_from_slice(&crate::wire::write(&kb.entry, &x));
    };
    let start = w.start(me, 0);
    let truth = w.replay::<Lattice>(record, &start, corrupt, None, 17);
    let branch = w.replay::<Lattice>(record, &start, corrupt, Some((1, &lie)), 2);
    let bare = |run: &crate::world::Replay, r: usize| {
        let (f, (message, view)) = (record.fields(r, me).pop().unwrap(), &run.sent[r]);
        let mut x = read(&f.entry, &message[f.sent.clone()]);
        x.iter_mut().for_each(|x| *x = if f.pad == Pad::Key { (*x << CUT) % Q2 } else { *x });
        view.strip(f.pad, r, corrupt, &mut x);
        x
    };
    let moved =
        bare(&branch, 2).into_iter().zip(bare(&truth, 2)).map(|(a, b)| (a + Q2 - b + (64 << 60)) % Q2);
    let sk = Vec::from_iter(moved.map(|x| ((x + (1 << 59)) >> 60) as i64 - 64));
    if sk.iter().any(|x| x.abs() >= 64) {
        return None;
    }
    // The masks of the key's values 3b, 3b + 1 and 3b + 2 lie in slot 3b of ciphertexts 3, 4 and 5.
    let masks = [3, 4, 5].map(|k| slots(record, me, k, &sk, 427));
    let (loaded, weights) = (bare(&truth, 17), lagrange(&numbers::<Fp>(&[1, 2, 3]), Fp::ZERO));
    let mut s = Vec::from_iter((0..1_280).map(|i| Fp::reduce(loaded[i] as u64) + masks[i % 3][i / 3]));
    for &c in corrupt {
        let share = read_values::<Fp>(&part(&w.group.shares[c], 3));
        s.iter_mut().zip(share).for_each(|(s, x)| *s = *s + weights[c] * x);
    }
    forge(
        w.key.bytes(),
        &std::array::from_fn(|k| std::array::from_fn(|i| from_signed(s[256 * k + i].centred() as i32))),
    )
}

/// The piece of z of the party at place 1 in the first attempt, on the true w or on a false one, with the challenge.
/// Copies store versions of its share that differ by chosen shifts mod q, and each restart repeats the source. The
/// messages of two versions lie under one pad, and differ by the shift of z, less q where z passes q. So 23 restarts
/// bisect each value.
fn bisected(w: &World, record: &Record, lies: bool) -> ([Poly; 5], Poly) {
    let shift = |common: &mut Vec<u8>| {
        let mut sums = read_values::<Fp>(common);
        sums.iter_mut().step_by(768).for_each(|x| *x = *x + Fp::reduce(u64::from(lies) << 10));
        *common = write_values(&sums);
    };
    let mut sums = record.rounds[READY + 1].common.clone();
    shift(&mut sums);
    let c = w.picks(record, &record.rounds[READY].common, &sums)[0]
        .clone()
        .unwrap()
        .c
        .map(|x| from_signed(x as i32));
    let weight = lagrange(&numbers::<Fq>(&[1, 2, 3]), Fq::ZERO)[1];
    let (Start(identity, _, draw), over_c) = (w.start(1, 0), inverse(&c).unwrap());
    let sent = |by: &[Poly; 5]| {
        let by = by.iter().flat_map(|t| multiply(t, &over_c)).map(|x| Fq::reduce(x.into()) * weight.inv());
        let version = w.version(&Vec::from_iter(by));
        let lie = |_: &[Field], common: &mut Vec<u8>, _: &mut Vec<u8>| shift(common);
        let run = w.replay::<Plain>(
            record,
            &Start(identity, &version, draw),
            &[],
            Some((READY + 1, &lie)),
            usize::MAX,
        );
        read_values::<Fp>(&run.sent[READY + 4].0)
    };
    let (first, mut low, mut high) = (sent(&[[0; 256]; 5]), [[0; 256]; 5], [[Q; 256]; 5]);
    for _ in 0..23 {
        let middle: [Poly; 5] =
            std::array::from_fn(|k| std::array::from_fn(|i| (low[k][i] + high[k][i]) / 2));
        let next = sent(&middle.map(|p| p.map(|x| (Q - x) % Q)));
        for (j, &at) in middle.as_flattened().iter().enumerate() {
            let passed = (next[j] - first[j]).centred() <= 0;
            (if passed { &mut low } else { &mut high }).as_flattened_mut()[j] = at;
        }
    }
    (low, c)
}

/// Two challenges give the party's piece of s1 in this batch, which is its weighted share under a pad. It gives the
/// count of values of the weighted share that show once the pads of these others are taken off.
pub fn two_versions(w: &World, known: [&[usize]; 2]) -> [usize; 2] {
    let (record, me) = (&w.record::<Plain>(false, [0; 3], b"one"), 1);
    let [(z, c), (z2, c2)] = std::thread::scope(|s| {
        [false, true].map(|lies| s.spawn(move || bisected(w, record, lies))).map(|t| t.join().unwrap())
    });
    let over = inverse(&minus(&c, &c2)).unwrap();
    let piece = Vec::from_iter((0..5).flat_map(|k| multiply(&minus(&z[k], &z2[k]), &over)));
    let view = w.replay::<Plain>(record, &w.start(me, 0), &[], None, 17).sent.remove(17).1;
    let (share, weight) = (part(&w.group.shares[me], 4), lagrange(&numbers::<Fq>(&[1, 2, 3]), Fq::ZERO)[me]);
    known.map(|known| {
        let mut x = Vec::from_iter(piece.iter().map(|&x| Fq::reduce(x.into())));
        for &other in known {
            draws_into(vec![view.stream(other, "u/share", 17)], 1_280, &mut x, &[0], &[other < me]);
        }
        x.into_iter().zip(read_values::<Fq>(&share)).filter(|&(x, s)| x == weight * s).count()
    })
}
