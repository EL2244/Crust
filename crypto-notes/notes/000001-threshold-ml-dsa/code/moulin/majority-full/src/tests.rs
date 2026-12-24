//! Tests of parts that the public interface does not reach alone.
use std::sync::Arc;

use mldsa::Xof;
use shake::{ExtendableOutput, Shake128, Shake256, Update, XofReader};

use crate::field::{Element, Ext, Fp, Fq, Kp, P, Q, Scalar};
use crate::hash::{encode, g, g_under, hash, hash_long, prf, shake, spans};
use crate::identify::decode;
use crate::key_share::KeyShare;
use crate::ring::Held;
use crate::signer::{Error, Message, Party, Session, Signature};
use crate::{Disk, End, Finding, Participant, Plan, Step, Test};

#[path = "../tests/support/mod.rs"]
mod support;

fn words(label: &str) -> impl Iterator<Item = u64> {
    let mut stream = prf(&[1; 64], label, &[]);
    core::iter::repeat_with(move || u64::from_le_bytes(stream.bytes()))
}

#[test]
fn lazy_products_keep_the_residue_and_the_bound() {
    let (p, half) = (P as i128, (P as i64 - 1) / 2);
    let edges = [0, 1, -1, half, -half, half + 1, -half - 1, P as i64, (1 << 47) - 1, -(1 << 47)];
    let random = words("ring").take(4000).map(|x| x as i64 >> 16);
    let values: Vec<i64> = edges.into_iter().chain(random).collect();
    for (&a, &b) in values.iter().flat_map(|a| values.iter().take(60).map(move |b| (a, b))) {
        let (exact, got) = (a as i128 * b as i128, Held::of(a).times(Held::of(b)).integer() as i128);
        assert!((exact - got) % p == 0 && got.abs() <= p / 2, "{a} {b}");
        let least = (Held::of(a) - Held::of(b)).least().integer() as i128;
        assert!((a as i128 - b as i128 - least) % p == 0 && least.abs() <= p / 2);
    }
}

fn inverts<F: Scalar, const D: usize, const C: usize>(of: fn(u64) -> F, modulus: u64) {
    let x = Ext::<F, D, C>::at(&Vec::from_iter(words("ext").take(D).map(of)), 0);
    // Frobenius has order D on a field of degree D, and Z^D is C.
    let power = |x: Ext<F, D, C>| {
        (0..64).rev().fold(Ext::one(), |y, i| if modulus >> i & 1 == 1 { y * y * x } else { y * y })
    };
    let (half, mut z) = ((0..D / 2).fold(x, |y, _| power(y)), Ext::<F, D, C>::zero());
    assert!(half != x && (0..D / 2).fold(half, |y, _| power(y)) == x);
    z.0[1] = F::ONE;
    assert!((0..D).fold(Ext::one(), |y, _| y * z) == Ext::of(F::small(C as i64)));
}

#[test]
fn the_extensions_are_fields_of_their_degrees() {
    inverts::<Fp, 8, 7>(Fp::reduce, P);
    inverts::<Fp, 16, 7>(Fp::reduce, P);
    inverts::<Fq, 16, 5>(|x| Fq::reduce(x >> 20), Q as u64);
    inverts::<Fq, 32, 5>(|x| Fq::reduce(x >> 20), Q as u64);
    let x = Kp::at(&Vec::from_iter(words("inverse").take(8).map(Fp::reduce)), 0);
    assert!(x * crate::packed::weights::inverse(x) == Kp::one());
}

#[test]
fn a_source_and_its_cube_give_each_trit() {
    let w = Fp::from_i64(15_615_747_618_011);
    assert!(w * w * w == Fp::ONE && (w - w * w) * crate::circuit::OVER_GAP == Fp::ONE);
    let trit = |a: Fp| {
        let u = a * (a * a * a).pow(3_661_460_056_747).inv();
        ((u - u * u) * crate::circuit::OVER_GAP).centred()
    };
    for a in words("trit").take(50).map(Fp::reduce) {
        let mut three = [trit(a), trit(a * w), trit(a * w * w)];
        three.sort();
        assert_eq!(three, [-1, 0, 1]);
    }
}

#[test]
fn a_generated_key_is_uniform_on_nine_values_in_both_fields() {
    let mut group = support::Group::replayable(3, 3, "key");
    let key = group.key(&mut harness::Meter::new(3));
    let name = group.committee.hash();
    let read = |i: usize| KeyShare::read(key.name(), &group.disks[i].read(&name).unwrap()).unwrap();
    // The shares lie on lines, so twice the share at 1 less the share at 2 is the value at 0.
    let (one, two, mut counts) = (read(0), read(1), [0; 9]);
    for i in 0..2816 {
        let s = (one.share[i] + one.share[i] - two.share[i]).centred();
        assert!(i >= 1280 || one.share_q[i] + one.share_q[i] - two.share_q[i] == Fq::from_i64(s));
        counts[(s + 4) as usize] += 1;
    }
    assert!(counts.iter().all(|count| (230..400).contains(count)), "{counts:?}");
}

#[test]
fn the_sponge_gives_shake_at_each_length_around_a_block() {
    let bytes: Vec<u8> = words("sponge").take(60).flat_map(u64::to_le_bytes).collect();
    for length in 0..bytes.len() {
        let (mut want, mut other) = ([0; 400], [0; 400]);
        Shake256::default().chain(&bytes[..length]).finalize_xof().read(&mut want);
        Shake128::default().chain(&bytes[..length]).finalize_xof().read(&mut other);
        let parts = [&bytes[..length / 3], &bytes[length / 3..length]];
        assert_eq!((shake(136, &parts).bytes(), shake(168, &parts).bytes()), (want, other));
    }
}

/// Lane i of the long hash is SHAKE256 of blocks i, i + 4 and so on of all whole rounds of 544 bytes.
#[test]
fn the_long_hash_joins_four_lanes_of_shake256_and_the_rest() {
    let bytes: Vec<u8> = words("long").take(250).flat_map(u64::to_le_bytes).collect();
    for length in [0, 1, 135, 136, 543, 544, 545, 547, 548, 1_087, 1_088, 1_089, 2_000] {
        let (rounds, rest) = bytes[..length].split_at(length / 544 * 544);
        let lanes = [0, 1, 2, 3].map(|i| {
            let (mut xof, mut out) = (Shake256::default(), [0; 64]);
            rounds.chunks(136).skip(i).step_by(4).for_each(|block| xof.update(block));
            xof.finalize_xof().read(&mut out);
            out
        });
        let joined = Vec::from_iter(
            (0..8).flat_map(|w| lanes.iter().flat_map(move |lane| lane[8 * w..][..8].to_vec())),
        );
        assert_eq!(hash_long("long", &bytes[..length]), hash("long", &[&joined, rest]), "{length}");
    }
}

fn cshake256<const N: usize>(custom: &[u8], data: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    Xof::cshake256(b"", custom).with(data).finish().squeeze(&mut out);
    out
}

fn kmacxof256<const N: usize>(key: &[u8], custom: &[u8], data: &[u8]) -> [u8; N] {
    let mut out = [0; N];
    Xof::kmac256(key, custom).with(data).finish_kmac_xof().squeeze(&mut out);
    out
}

/// Each call of this crate puts a prefix before its label and encodes its parts, so NIST's inputs cannot enter it.
/// The functions of the crate mldsa meet NIST's samples, and the calls of this crate meet those functions.
#[test]
fn g_and_prf_are_cshake256_and_kmacxof256() {
    let (short, long, key) = ([0, 1, 2, 3], Vec::from_iter(0..200), Vec::from_iter(0x40..0x60));
    let samples: [([u8; 64], &str); 4] = [
        (
            cshake256(b"Email Signature", &short),
            "d008828e2b80ac9d2218ffee1d070c48b8e4c87bff32c9699d5b6896eee0edd1\
             64020e2be0560858d9c00c037e34a96937c561a74c412bb4c746469527281c8c",
        ),
        (
            cshake256(b"Email Signature", &long),
            "07dc27b11e51fbac75bc7b3c1d983e8b4b85fb1defaf218912ac864302730917\
             27f42b17ed1df63e8ec118f04b23633c1dfb1574c8fb55cb45da8e25afb092bb",
        ),
        (
            kmacxof256(&key, b"My Tagged Application", &short),
            "1755133f1534752aad0748f2c706fb5c784512cab835cd15676b16c0c6647fa9\
             6faa7af634a0bf8ff6df39374fa00fad9a39e322a7c92065a64eb1fb0801eb2b",
        ),
        (
            kmacxof256(&key, b"", &long),
            "ff7b171f1e8a2b24683eed37830ee797538ba8dc563f6da1e667391a75edc02c\
             a633079f81ce12a25f45615ec89972031d18337331d24ceb8f8ca8e6a19fd98b",
        ),
    ];
    samples.iter().for_each(|(got, want)| assert_eq!(harness::hex(got), *want));
    let bytes: Vec<u8> = words("samples").take(40).flat_map(u64::to_le_bytes).collect();
    for length in 0..bytes.len() {
        let (key, parts) = (&bytes[..length / 2], [&bytes[..length / 3], &bytes[length / 3..length]]);
        let (name, encoded) = ("x".repeat(length / 2), encode(&parts));
        let label = ["moulin-m/1/", &name].concat().into_bytes();
        assert_eq!(g(&name, &parts).bytes(), cshake256::<300>(&label, &encoded));
        assert_eq!(prf(key, &name, &parts).bytes(), kmacxof256::<300>(key, &label, &encoded));
        let keyed = encode(&[key, parts[0], parts[1]]);
        assert_eq!(g_under(key, &name, &parts).bytes(), cshake256::<300>(&label, &keyed));
        let (mut sha3, mut want) = (Xof::sha3_512(), [0; 64]);
        sha3.absorb(&encode(&[&label, parts[0], parts[1]]));
        sha3.finish().squeeze(&mut want);
        assert_eq!(hash(&name, &parts), want);
    }
}

/// Signer tests the approval first, so only a call below it reaches the test inside the run.
#[test]
fn the_run_itself_refuses_a_message_with_no_approval() {
    let mut group = support::Group::replayable(3, 3, "inner");
    let key = group.key(&mut harness::Meter::new(3));
    let (mut session, task) = Session::batch(&key, &[1, 2, 3], 4, support::fresh()).unwrap();
    let mut parties = Vec::from_iter((1..=3).map(|i| {
        let (mut seed, disk) = ([0; 128], group.disks[i - 1].clone());
        support::fixed(format!("inner/key/{i}"))(&mut seed);
        let mut party = Participant::new(&seed, group.committee.as_bytes(), disk, support::fresh()).unwrap();
        let (run, first) = party.start(task.as_bytes()).unwrap();
        (party, run, first)
    }));
    let mut batch = loop {
        let taken = (1..).zip(&parties).map(|(i, party)| session.take(i, &party.2).unwrap());
        let replies = taken.last().flatten().unwrap();
        let ready = session.advance().unwrap();
        for ((party, run, next), (_, reply)) in parties.iter_mut().zip(replies) {
            if let Step::Send(message) = party.step(*run, reply).unwrap() {
                *next = message;
            }
        }
        if let Some(batch) = ready {
            break batch;
        }
    };
    let message = Message::new(b"", b"text").unwrap();
    let (_, opening) = batch.signing::<Vec<Signature>>(1, &message).unwrap();
    parties[1].0.approve(key.name(), message.as_bytes());
    let mut open = |i: usize| {
        let (party, run, _) = &mut parties[i];
        (party.signing(*run, opening.as_bytes()).err(), party.attempts_left(*run) > 0)
    };
    assert_eq!(open(0), (Some(End::Failed(Test::FreshAttempts)), true));
    assert_eq!(open(1), (None, true));
}

#[test]
fn encoded_parts_read_back_and_no_cut_does() {
    let parts: [&[u8]; 3] = [b"", b"ab", &[7; 300]];
    let encoded = encode(&parts);
    let read = spans(&encoded, 3).unwrap();
    assert!((0..3).all(|i| read[i].of(&encoded) == parts[i]));
    assert!((0..encoded.len()).all(|length| spans(&encoded[..length], 3).is_none()));
}

fn decodes<F: Scalar>(of: fn(i64) -> F) {
    let (degree, xs) = (2, Vec::from_iter((1..=9).map(of)));
    let mut ys = Vec::from_iter(xs.iter().map(|&x| of(5) + x * (of(-3) + x * of(11))));
    for wrong in 0..=3 {
        assert!(decode(&xs, &ys, degree, 3) == Some(vec![of(5), of(-3), of(11)]), "{wrong} errors");
        ys[2 * wrong] = ys[2 * wrong] + of(1 + wrong as i64 * wrong as i64);
    }
    assert!(decode(&xs, &ys, degree, 3).is_none(), "four errors are too many");
}

#[test]
fn the_decoder_corrects_up_to_its_bound_in_both_fields() {
    decodes(Fp::from_i64);
    decodes(Fq::from_i64);
}

/// Cheaters that only ever cause dispute pairs, each time with the honest party of least index in the set.
#[test]
fn dispute_pairs_alone_lead_to_a_clean_set_within_the_bound() {
    for (t, n, bound) in [(3, 5, 2), (7, 10, 9), (17, 25, 49)] {
        let (f, all) = ((t - 1) / 2, Vec::from_iter(1..=n as u8));
        let (mut plan, mut failed) = (Plan::new(n, t, 4).unwrap(), 0);
        let corrupt = |party: &u8| (*party as usize) % 2 == 1 && (*party as usize) < 2 * f;
        loop {
            let pick = plan.pick(&all).expect("a set is left");
            let Some(&cheater) = pick.parties.iter().find(|p| corrupt(p)) else { break };
            let honest = *pick.parties.iter().find(|p| !corrupt(p)).unwrap();
            plan.note(&Finding {
                pairs: vec![(cheater.min(honest), cheater.max(honest))],
                ..Finding::default()
            });
            failed += 1;
        }
        assert!(
            0 < failed && failed <= bound && plan.identified().iter().all(corrupt),
            "{t} of {n}: {failed}"
        );
    }
}

/// Steps that end at once, after a guard that holds or not.
fn guarded(holds: bool) -> crate::link::line::Steps<u8, u8, ()> {
    crate::link::line::Steps::new(move |_| {
        core::future::poll_fn(move |_| {
            crate::guard::hold(holds);
            core::task::Poll::Ready(Ok(()))
        })
    })
}

#[test]
fn a_guard_mark_ends_its_own_steps_and_stays_on_no_thread() {
    use crate::End;
    use crate::link::line::Stand;
    assert!(matches!(guarded(true).run(None), Ok(Stand::Done(()))));
    assert!(matches!(guarded(false).run(None), Err(End::Source)));
    assert_eq!(crate::guard::clear(), Ok(()), "the mark is cleared with the steps that set it");
    assert!(matches!(guarded(true).run(None), Ok(Stand::Done(()))));
}

#[test]
fn a_resharing_task_is_in_order_only_toward_a_higher_order_number() {
    use crate::key_share::{Committee, key_hash};
    use crate::task::{Kind, Task};
    let mut group = support::Group::replayable(3, 3, "in order");
    let key = group.key(&mut harness::Meter::new(3));
    let hash = group.committee.hash();
    let share = KeyShare::read(key.name(), &group.disks[0].read(&hash).unwrap()).unwrap();
    let mut bytes = share.committee.bytes().to_vec();
    let at = bytes.len() - 96;
    bytes[at..at + 32].copy_from_slice(&support::later(share.committee.label(), [0; 32]));
    let (old, new) = (&share.committee, &Committee::read(&bytes).unwrap());
    let task = Task {
        kind: Kind::Resharing,
        attempts: 0,
        committee: hash,
        parties: vec![1, 2, 3],
        key_share: Some(share.name),
        new: Some(new.hash()),
        key: Some(key_hash(&share.key)),
        k: 1,
        w: 3,
    };
    let in_order = |old, new| crate::resharing::approval::in_order(&task, old, new, &share.key);
    assert!(in_order(old, new) && !in_order(new, old) && !in_order(old, old));
}

#[test]
fn draws_for_two_purposes_never_share_a_count() {
    use crate::hash::{FOR_BATCH, FOR_KEM, FOR_NONCE, FOR_WIDE, Source, Stream};
    let purposes = [FOR_KEM, FOR_NONCE, FOR_BATCH, FOR_WIDE];
    let draw = |purpose, first| {
        let stuck = Source::hedged(|out: &mut [u8]| out.fill(7), &[1; 64]);
        stuck.lock().unwrap().calls = first;
        Stream::fresh(&stuck, purpose).bytes::<32>()
    };
    let starts = [0, 1, 2, 3, 4, u64::MAX - 1, u64::MAX];
    let drawn = purposes.map(|purpose| starts.map(|first| draw(purpose, first)));
    assert_eq!(draw(FOR_WIDE, 1), draw(FOR_WIDE, 2), "the source is stuck, so one purpose repeats its draw");
    for (p, q) in (0..4).flat_map(|p| (0..p).map(move |q| (p, q))) {
        assert!(drawn[p].iter().all(|bytes| !drawn[q].contains(bytes)), "purposes {p} and {q}");
    }
}

/// Keeps all that the coordinator sends.
struct Heard(Vec<u8>);

impl support::Tap for Heard {
    fn opened(&mut self, message: &[u8]) {
        self.0.extend(message);
    }
    fn replied(&mut self, _: usize, _: Party, common: &mut Arc<Vec<u8>>, private: &mut Vec<u8>) {
        self.0.extend(common.iter().chain(&*private));
    }
}

/// A host that is party and coordinator on one source must not send bytes that once made its host seed.
#[test]
fn the_salts_are_hashes_of_the_bytes_of_the_source() {
    let (mut group, meter) = (support::Group::replayable(3, 5, "salts"), &mut harness::Meter::new(5));
    let key = group.key(meter);
    let bytes: [u8; 128] = g("salts of the test", &[]).bytes();
    for packing in [None, Some([2, 3])] {
        let mut heard = Heard(Vec::new());
        group.source = Box::new(move |out| out.copy_from_slice(&bytes));
        group.preprocess(meter, &key, &[1, 2, 3, 4, 5], 4, packing, &mut heard).unwrap();
        let holds = |part: &[u8]| heard.0.windows(part.len()).any(|window| window == part);
        assert!(bytes.chunks(64).all(|half| holds(&hash("salt", &[half]))));
        assert!(!bytes.chunks(16).any(holds));
    }
    let zeros = |out: &mut [u8]| out.fill(0);
    assert_eq!(Session::batch(&key, &[1, 2, 3], 4, zeros).err(), Some(Error::SourceFailed));
    assert_eq!(Session::packed(&key, &[1, 2, 3, 4, 5], 4, [2, 3], zeros).err(), Some(Error::SourceFailed));
}
