//! Key generation and import, driven through harness::Meter with three parties: honest runs, the distribution of
//! the key, cheating parties, altered messages and the counts of rounds and bytes. The links are unsigned here, so
//! that each change reaches the crate; tests/binding.rs has signed ones.
#[path = "common/handing.rs"]
mod handing;
#[path = "common/links.rs"]
mod links;

use handing::closed;
use harness::hostile::{Watch, campaign};
use harness::seed::Seeds;
use harness::{Meter, Phase, Silence, To};
use links::{Caller, Links, State};
use mldsa::encode::{SecretParts, pk_decode, sk_decode, sk_encode};
use mldsa::ring::{add, centre, from_signed, sub};
use mldsa::round::power2round;
use mldsa::sample::expand_a;
use mldsa::{MAX_K, MAX_L, Set};
use nunatak::keygen::{self, COEFFS, DEALT, Job, Listed, S1_LEN, S2_LEN, Share};
use nunatak::party::Party;
use nunatak::{Abort, Roles};
use zeroize::Zeroizing;

#[global_allocator]
static WATCH: Watch = Watch;

const SET: Set = Set::MlDsa65;

fn silence(s: Silence<Abort>) -> Abort {
    match s {
        Silence::Aborted(e) => e,
        Silence::Dropped => Abort::Order,
    }
}

/// Steps of a job before the last delivery.
fn steps(job: Job) -> usize {
    match job {
        Job::Generate(_) => 9,
        Job::Import => 4,
    }
}

/// The unsigned links of these tests.
fn list() -> Links {
    Links::unsigned(Seeds::Fixed("keygen/links"))
}

/// The parties with their callers.
fn callers(job: Job, states: Vec<Listed>) -> Vec<Caller> {
    Caller::all(&list(), job, states)
}

/// All rounds of a run, then the last delivery.
fn drive(meter: &mut Meter, job: Job, states: Vec<Listed>) -> Result<Vec<Share>, Abort> {
    drive_but(meter, job, states, None)
}

/// The first refusal among the parties in a round, an honest party's before that of the party that cheats.
fn first_refusal<T>(moves: Vec<Result<T, Silence<Abort>>>, cheat: Option<usize>) -> Result<Vec<T>, Abort> {
    let refused: Vec<(usize, Abort)> = moves
        .iter()
        .enumerate()
        .filter_map(|(i, m)| m.as_ref().err().map(|e| (i, silence(e.clone()))))
        .collect();
    match refused.iter().find(|(i, _)| Some(*i) != cheat).or(refused.first()) {
        Some((_, why)) => Err(*why),
        None => Ok(moves.into_iter().map(|m| m.ok().unwrap()).collect()),
    }
}

/// All rounds of a run, then the last delivery; a round's refusal is an honest party's before the cheat's own.
fn drive_but(
    meter: &mut Meter,
    job: Job,
    states: Vec<Listed>,
    cheat: Option<usize>,
) -> Result<Vec<Share>, Abort> {
    let mut states = callers(job, states);
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..steps(job) {
        let moves = meter.round_by_value(&[0, 1, 2], states, To::Each(&inputs), |_, s: Caller, m| s.round(m));
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (state, reply) in first_refusal(moves, cheat)? {
            next.push(state);
            replies.push(reply);
        }
        inputs = meter.coordinator(|| links::relay(job, step, &replies))?;
        states = next;
    }
    let shares = meter.deliver_by_value(&[0, 1, 2], states, To::Each(&inputs), |_, s: Caller, m| s.finish(m));
    first_refusal(shares, cheat)
}

fn generate(meter: &mut Meter, roles: Roles, seeds: Seeds) -> Result<Vec<Share>, Abort> {
    meter.begin(Phase::Keygen);
    let states = (0..3)
        .map(|i| {
            Listed::new(i, roles, &list().keys, &seeds.get("keygen", i, 0), &identity(seeds, i), 0).unwrap()
        })
        .collect();
    drive(meter, Job::Generate(roles), states)
}

fn import(meter: &mut Meter, sk: &[u8], seeds: Seeds) -> Result<Vec<Share>, Abort> {
    let dealt = keygen::split(sk, &seeds.get("split", 0, 0), &[vec![1], vec![2], vec![3]])?;
    import_dealt(meter, &dealt, seeds)
}

fn import_dealt(
    meter: &mut Meter,
    dealt: &[Zeroizing<Vec<u8>>; 3],
    seeds: Seeds,
) -> Result<Vec<Share>, Abort> {
    meter.begin(Phase::Keygen);
    let mut states = Vec::new();
    for i in 0..3 {
        states.push(Listed::import(
            i,
            &dealt[i],
            &list().keys,
            &seeds.get("import", i, 0),
            &identity(seeds, i),
            0,
        )?);
    }
    drive(meter, Job::Import, states)
}

/// The lasting secret of party i's identity, which the caller gives key generation and import.
fn identity(seeds: Seeds, i: usize) -> [u8; 32] {
    seeds.get("identity", i, 0)
}

fn roles(dealer: usize, first: usize) -> Roles {
    Roles::new(dealer, first, 3 - dealer - first).unwrap()
}

/// The key that the pieces sum to, centred, after checking that both holders of each piece hold the same values,
/// and all three the same pk and t0.
fn summed(shares: &[Share]) -> Vec<i32> {
    for i in 0..3 {
        let (j, k) = ((i + 1) % 3, (i + 2) % 3);
        assert_eq!(shares[j].s1()[i], shares[k].s1()[i], "piece {i} of s1");
        assert_eq!(shares[j].s2()[i], shares[k].s2()[i], "piece {i} of s2");
        assert_eq!(shares[j].keys()[i], shares[k].keys()[i], "key {i}");
        assert_eq!(shares[j].salts()[i], shares[k].salts()[i], "salt {i}");
        let seal = keygen::seal(&shares[j].salts()[i], &shares[j].s1()[i], &shares[j].s2()[i]).unwrap();
        assert_eq!(*shares[i].seal(), seal, "seal {i}");
        assert_eq!(Party::from_share(&shares[i]).unwrap().seal(), &seal, "the party keeps seal {i}");
        assert_ne!(shares[j].salts()[i], [0; 32]);
        assert_eq!(shares[i].salts()[i], [0; 32]);
        assert!(shares[i].s1()[i].is_empty() && shares[i].keys()[i] == [0; 32]);
        assert_eq!(shares[i].pk(), shares[0].pk());
        assert_eq!(shares[i].t0(), shares[0].t0());
    }
    let mut s = Vec::new();
    for c in 0..COEFFS {
        let mut sum = 0;
        for i in 0..3 {
            let holder = &shares[(i + 1) % 3];
            sum = add(sum, if c < S1_LEN { holder.s1()[i][c] } else { holder.s2()[i][c - S1_LEN] });
        }
        s.push(centre(sum));
    }
    s
}

/// The secret key of FIPS 204 for s, pk and t0, with a key K of the test's own.
fn secret_key(s: &[i32], pk: &[u8], t0: &[u32]) -> Vec<u8> {
    let mut parts = SecretParts {
        rho: [0; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(pk),
        s1: [[0; 256]; MAX_L],
        s2: [[0; 256]; MAX_K],
        t0: [[0; 256]; MAX_K],
    };
    let mut t1 = [[0; 256]; MAX_K];
    parts.rho = pk_decode(SET, pk, &mut t1);
    for c in 0..COEFFS {
        let x = from_signed(s[c]);
        if c < S1_LEN { parts.s1[c / 256][c % 256] = x } else { parts.s2[(c - S1_LEN) / 256][c % 256] = x }
    }
    for i in 0..S2_LEN {
        parts.t0[i / 256][i % 256] = t0[i];
    }
    let mut sk = vec![0; SET.sk_len()];
    sk_encode(SET, &parts, &mut sk);
    sk
}

/// Checks a generated key: short coefficients, pk and t0 of t = A s1 + s2, and a stock signature.
fn check_key(shares: &[Share]) -> Vec<i32> {
    let s = summed(shares);
    assert!(s.iter().all(|&x| (-4..=4).contains(&x)), "a coefficient outside [-4, 4]");
    let pk = shares[0].pk();
    assert!(mldsa::PublicKey::expand(SET, pk).is_some(), "pk decodes");
    let mut t1 = [[0; 256]; MAX_K];
    let rho = pk_decode(SET, pk, &mut t1);
    let a = expand_a(SET, &rho);
    let mut s1 = [[0; 256]; MAX_L];
    for c in 0..S1_LEN {
        s1[c / 256][c % 256] = from_signed(s[c]);
    }
    let mut t = [[0; 256]; MAX_K];
    a.times(&s1, &mut t);
    for i in 0..S2_LEN {
        let whole = add(t[i / 256][i % 256], from_signed(s[S1_LEN + i]));
        let (high, low) = power2round(whole);
        assert_eq!(high, t1[i / 256][i % 256], "t1 at {i}");
        assert_eq!(from_signed(low), shares[0].t0()[i], "t0 at {i}");
    }
    let sk = secret_key(&s, pk, shares[0].t0());
    let mut sig = vec![0; SET.sig_len()];
    assert!(mldsa::sign(SET, &sk, b"ctx", b"nunatak keygen", &[3; 32], &mut sig));
    harness::stock::assert_verifies(pk, b"ctx", b"nunatak keygen", &sig);
    s
}

#[test]
fn an_honest_generation_gives_a_stock_key() {
    for (dealer, first) in [(0, 1), (2, 0), (1, 2)] {
        let mut meter = Meter::new(3);
        let shares = generate(&mut meter, roles(dealer, first), Seeds::Fixed("keygen/honest")).unwrap();
        check_key(&shares);
    }
}

/// 8 runs give 22,528 coefficients, about 2,503 in each of the 9 values. The threshold 26.12 is the 0.999 quantile
/// of chi-square with 8 degrees of freedom, so an honest run fails once in a thousand seeds.
#[test]
fn the_coefficients_look_uniform_on_minus_four_to_four() {
    let mut counts = [0u64; 9];
    for run in 0..8 {
        let mut meter = Meter::new(3);
        let r = roles(run % 3, (run % 3 + 1 + run / 3 % 2) % 3);
        let shares = generate(&mut meter, r, Seeds::Run(run as u64)).unwrap();
        for x in summed(&shares) {
            counts[(x + 4) as usize] += 1;
        }
    }
    let total: u64 = counts.iter().sum();
    let expected = total as f64 / 9.0;
    let chi: f64 = counts.iter().map(|&n| (n as f64 - expected).powi(2) / expected).sum();
    println!("counts {counts:?}, chi-square {chi:.2}");
    assert!(chi < 26.12, "chi-square {chi} with counts {counts:?}");
}

#[test]
fn an_import_keeps_the_stock_key() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let mut meter = Meter::new(3);
    let shares = import(&mut meter, &sk, Seeds::Fixed("keygen/import")).unwrap();
    let s = summed(&shares);
    let parts = sk_decode(SET, &sk);
    for c in 0..COEFFS {
        let want =
            if c < S1_LEN { parts.s1[c / 256][c % 256] } else { parts.s2[(c - S1_LEN) / 256][c % 256] };
        assert_eq!(from_signed(s[c]), want, "coefficient {c}");
    }
    assert_eq!(shares[0].pk(), pk);
    check_key(&shares);
}

/// A split whose two copies of piece 2 agree but whose pieces sum to another key: the low bit of its first value is
/// flipped for both holders, under new digests. The openings of t give another t than pk's, and each party refuses
/// (Key); the twin passes.
#[test]
fn an_import_whose_pieces_sum_to_another_key_is_refused() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let seeds = Seeds::Fixed("keygen/bad-split");
    let dealt = keygen::split(&sk, &seeds.get("split", 0, 0), &[vec![1], vec![2], vec![3]]).unwrap();
    assert!(import_dealt(&mut Meter::new(3), &dealt, seeds).is_ok(), "the twin passes");
    let at = 1952 + 4416 + 8096;
    let mut both = dealt.clone();
    for i in 0..2 {
        both[i][at] ^= 1;
        *both[i] = closed(i, &both[i]);
    }
    assert_eq!(import_dealt(&mut Meter::new(3), &both, seeds).err(), Some(Abort::Key));
}

/// Values of a packed vector, 23 bits each.
fn unpacked(bytes: &[u8], count: usize) -> Vec<u32> {
    (0..count / 256).flat_map(|p| mldsa::encode::unpack(bytes, 736 * p, 23)).collect()
}

/// The packed form of values below q, 23 bits each.
fn packed(values: &[u32]) -> Vec<u8> {
    let mut out = vec![0u8; values.len() / 256 * 736];
    for p in 0..values.len() / 256 {
        let mut poly = [0u32; 256];
        poly.copy_from_slice(&values[256 * p..256 * p + 256]);
        mldsa::encode::pack(&poly, 23, &mut out, 736 * p);
    }
    out
}

/// Moves a packed piece by (delta e_0, -A delta e_0): value 0 of s1 grows by delta, and s2 loses A times that, so
/// the piece's A s1 + s2 stays.
fn moved(piece: &mut [u8], pk: &[u8], delta: u32) {
    let mut values = unpacked(piece, COEFFS);
    let mut t1 = [[0; 256]; MAX_K];
    let a = expand_a(SET, &pk_decode(SET, pk, &mut t1));
    let mut shift = [[0; 256]; MAX_L];
    shift[0][0] = delta;
    let mut image = [[0; 256]; MAX_K];
    a.times(&shift, &mut image);
    values[0] = add(values[0], delta);
    for i in 0..S2_LEN {
        values[S1_LEN + i] = sub(values[S1_LEN + i], image[i / 256][i % 256]);
    }
    piece.copy_from_slice(&packed(&values));
}

/// Piece 2, moved by (delta, -A delta) with delta one value of s1 and under a new digest, opens the same piece of t.
/// Moved in one copy only, it meets the echo between its two holders, which covers the piece that they share (Mac).
/// Moved in both, the import passes with a key that is not short: the openings check A s1 + s2 alone, and the parties
/// take a short key on the dealer's word. The twin, unmoved, passes with the dealer's key.
#[test]
fn a_piece_moved_along_the_kernel_meets_the_echo_or_rests_on_the_dealers_word() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let seeds = Seeds::Fixed("keygen/moved-piece");
    let dealt = keygen::split(&sk, &seeds.get("split", 0, 0), &[vec![1], vec![2], vec![3]]).unwrap();
    let first = centre(sk_decode(SET, &sk).s1[0][0]);
    assert_eq!(summed(&import_dealt(&mut Meter::new(3), &dealt, seeds).unwrap())[0], first, "the twin");
    // Piece 2 is the second piece in the bytes of parties 0 and 1.
    let at = SET.pk_len() + 4416 + 8096;
    let mut one = dealt.clone();
    moved(&mut one[1][at..at + 8096], &pk, 1_000_000);
    *one[1] = closed(1, &one[1]);
    assert_eq!(import_dealt(&mut Meter::new(3), &one, seeds).err(), Some(Abort::Mac));
    let mut both = dealt.clone();
    for i in 0..2 {
        moved(&mut both[i][at..at + 8096], &pk, 1_000_000);
        *both[i] = closed(i, &both[i]);
    }
    let shares = import_dealt(&mut Meter::new(3), &both, seeds).unwrap();
    assert_eq!(summed(&shares)[0], first + 1_000_000);
}

/// An import refuses (Malformed) bytes of another length, a party above 2, a piece value of 2^23 - 1, and a t0 that
/// pk does not give back: with t1 = 1023 in pk, t0 = 1 is in range but 2^13 t1 + t0 is q, whose Power2Round is
/// (0, 0). Changed bytes get their digest. The twin, the dealer's own bytes, is taken, and so is t1 = 1023 beside
/// t0 = 0, which pk gives back.
#[test]
fn an_import_refuses_malformed_bytes() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let dealt = keygen::split(&sk, &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap();
    let take =
        |bytes: &[u8], party: usize| Listed::import(party, bytes, &list().keys, &[2; 32], &[3; 32], 0).err();
    assert_eq!(take(&dealt[0], 0), None, "the twin");
    assert_eq!(take(&dealt[0][1..], 0), Some(Abort::Malformed), "a byte short");
    assert_eq!(take(&closed(3, &dealt[0]), 3), Some(Abort::Malformed), "party 3");
    let piece = SET.pk_len() + 4416;
    let mut high = dealt[0].to_vec();
    high[piece] = 0xff;
    high[piece + 1] = 0xff;
    high[piece + 2] |= 0x7f;
    assert_eq!(take(&closed(0, &high), 0), Some(Abort::Malformed), "a piece value of 2^23 - 1");
    // t1's first value is bits 0 to 9 of pk after rho; t0's first value is bits 0 to 22 after pk.
    let with_t0 = |t0: u8| {
        let mut bytes = dealt[0].to_vec();
        bytes[32] = 0xff;
        bytes[33] |= 0x03;
        bytes[piece - 4416] = t0;
        bytes[piece - 4416 + 1] = 0;
        bytes[piece - 4416 + 2] &= 0x80;
        closed(0, &bytes)
    };
    assert_eq!(take(&with_t0(0), 0), None, "t1 = 1023 beside t0 = 0");
    assert_eq!(take(&with_t0(1), 0), Some(Abort::Malformed), "t1 = 1023 beside t0 = 1");
}

/// The secret key of FIPS 204 for s centred, with t, pk, tr and t0 made from s and rho.
fn key_of(s: &[i32], rho: &[u8; 32]) -> Vec<u8> {
    let a = expand_a(SET, rho);
    let mut s1 = [[0; 256]; MAX_L];
    for c in 0..S1_LEN {
        s1[c / 256][c % 256] = from_signed(s[c]);
    }
    let mut t = [[0; 256]; MAX_K];
    a.times(&s1, &mut t);
    for i in 0..S2_LEN {
        t[i / 256][i % 256] = add(t[i / 256][i % 256], from_signed(s[S1_LEN + i]));
    }
    let mut pk = vec![0; SET.pk_len()];
    mldsa::sign::split_public(SET, rho, &mut t, &mut pk);
    let t0: Vec<u32> = (0..S2_LEN).map(|i| t[i / 256][i % 256]).collect();
    secret_key(s, &pk, &t0)
}

/// A key with a coefficient of -5, whose t, pk, tr and t0 are made from it, is refused (Malformed) by the check that
/// s is short, since -5 still encodes in four bits; the twin, made the same way from the stock key's own coefficients, is split.
#[test]
fn a_split_refuses_a_key_that_is_not_short() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let parts = sk_decode(SET, &sk);
    let mut s: Vec<i32> = (0..COEFFS)
        .map(|c| {
            centre(if c < S1_LEN {
                parts.s1[c / 256][c % 256]
            } else {
                parts.s2[(c - S1_LEN) / 256][c % 256]
            })
        })
        .collect();
    assert!(
        keygen::split(&key_of(&s, &parts.rho), &[1; 32], &[vec![1], vec![2], vec![3]]).is_ok(),
        "the twin"
    );
    s[0] = -5;
    assert_eq!(
        keygen::split(&key_of(&s, &parts.rho), &[1; 32], &[vec![1], vec![2], vec![3]]).err(),
        Some(Abort::Malformed)
    );
}

/// seal refuses (Malformed) a piece with a value of q or more, with more values, or with another boundary between
/// s1 and s2, since each could share its encoding with a true piece; the twin, a true piece, is sealed.
#[test]
fn seal_takes_only_whole_pieces_below_q() {
    let salt = [3u8; 32];
    let s1: Vec<u32> = (0..S1_LEN as u32).map(|i| 2 * i + 1).collect();
    let s2: Vec<u32> = (0..S2_LEN as u32).map(|i| 5 * i).collect();
    assert!(keygen::seal(&salt, &s1, &s2).is_ok(), "the twin");
    let mut high = s1.clone();
    high[0] += 1 << 23;
    assert_eq!(keygen::seal(&salt, &high, &s2).err(), Some(Abort::Malformed), "a value of q or more");
    let mut long = s2.clone();
    long.extend_from_slice(&[9; 255]);
    assert_eq!(keygen::seal(&salt, &s1, &long).err(), Some(Abort::Malformed), "255 more values");
    let mut all = s1.clone();
    all.extend_from_slice(&s2);
    let moved = keygen::seal(&salt, &all[..S1_LEN + 256], &all[S1_LEN + 256..]);
    assert_eq!(moved.err(), Some(Abort::Malformed), "the boundary moved by 256");
}

/// outbound counts nothing for a party above 2, as length does; a party below it has its count (the twin).
#[test]
fn outbound_counts_nothing_for_a_party_above_two() {
    assert!(keygen::outbound(Job::Import, 0, 2) > 0, "the twin");
    assert_eq!(keygen::outbound(Job::Import, 0, usize::MAX), 0);
    assert_eq!(keygen::outbound(Job::Generate(roles(0, 1)), 1, 3), 0);
}

#[test]
fn a_false_secret_key_is_refused_at_the_split() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    assert!(keygen::split(&sk, &[1; 32], &[vec![1], vec![2], vec![3]]).is_ok());
    for at in [70, 200, 2000, sk.len() - 1] {
        let mut bad = sk.clone();
        bad[at] ^= 1;
        assert_eq!(
            keygen::split(&bad, &[1; 32], &[vec![1], vec![2], vec![3]]).err(),
            Some(Abort::Malformed),
            "byte {at}"
        );
    }
    assert_eq!(keygen::split(&sk[1..], &[1; 32], &[vec![1], vec![2], vec![3]]).err(), Some(Abort::Malformed));
}

/// Where the message from one party to another starts in the sender's reply.
fn offset(job: Job, step: usize, from: usize, to: usize) -> usize {
    (0..to).map(|other| keygen::length(job, step, from, other)).sum()
}

/// A generation in roles (0, 1, 2), so D = 0, E1 = 1 and E2 = 2, in which party cheat flips the low bit of byte at of
/// its message to party to at a step, before the pad and the MAC of the link, as a party that lies would; the run
/// gives an honest party's refusal. With lie false, the same run passes.
fn lying(cheat: usize, step: usize, to: usize, at: usize, lie: bool) -> Result<Vec<Share>, Abort> {
    let r = roles(0, 1);
    let mut meter = Meter::new(3);
    meter.begin(Phase::Keygen);
    let seeds = Seeds::Fixed("keygen/cheat");
    let mut states = Vec::new();
    for i in 0..3 {
        let state =
            Listed::new(i, r, &list().keys, &seeds.get("keygen", i, 0), &identity(seeds, i), 0).unwrap();
        states.push(if lie && i == cheat { state.with_fault(step, to, at) } else { state });
    }
    drive_but(&mut meter, Job::Generate(r), states, Some(cheat))
}

fn lie_stops(cheat: usize, step: usize, to: usize, at: usize, why: Abort) {
    assert!(lying(cheat, step, to, at, false).is_ok(), "the twin passes");
    assert_eq!(
        lying(cheat, step, to, at, true).err(),
        Some(why),
        "party {cheat} at step {step} to {to}, byte {at}"
    );
}

/// A generation in roles (0, 1, 2) in which the network, run by the third party, flips bit 0 of byte at of the
/// message from one party to another at a step, in transit; with flip false, the same hook passes every message.
fn rewritten(step: usize, from: usize, to: usize, at: usize, flip: bool) -> Result<Vec<Share>, Abort> {
    let r = roles(0, 1);
    let start = offset(Job::Generate(r), step, from, to);
    assert!(at < keygen::length(Job::Generate(r), step, from, to));
    let mut meter = Meter::new(3);
    meter.tamper(move |hop, mut message| {
        if flip && hop.phase == Phase::Keygen && hop.step == step && hop.party == from && hop.from_party {
            message[start + at] ^= 1;
        }
        Some(message)
    });
    generate(&mut meter, r, Seeds::Fixed("keygen/cheat"))
}

// In roles (0, 1, 2) the value of piece j comes from party j + 1 and its keyed hash from party j + 2. The signers
// open rho at step 5 and t at step 7; D opens rho and t together at step 6, its rho opening first.

/// D hashed and proved the true o^(2), so a changed value gives E2 another chain of proof 0 than E1 has from D's
/// digests, and each signer refuses the other's final at the MAC of their swap, which reads the chain (Mac).
#[test]
fn a_false_dealt_value_stops_the_run() {
    lie_stops(0, 2, 2, 0, Abort::Mac);
    lie_stops(0, 2, 2, 20_000, Abort::Mac);
}

/// A signer's first body to the other signer starts with its digest of the dealing (64 bytes), then d_1 or d_2.
/// The signer hashed the true value, so the two verifiers' chains differ, and the MAC of their swap refuses (Mac).
#[test]
fn a_false_d1_or_d2_stops_the_run() {
    lie_stops(1, 2, 2, 64, Abort::Mac);
    lie_stops(2, 3, 1, 164, Abort::Mac);
}

/// A digest of the dealing at the head of that body, other than the one that its sender tagged, meets the MAC, which
/// reads the digest that the receiver takes from the body. No step compares this digest with the dealer's value.
#[test]
fn a_digest_other_than_the_one_its_sender_tagged_stops_the_run() {
    lie_stops(1, 2, 2, 0, Abort::Mac);
    lie_stops(2, 3, 1, 63, Abort::Mac);
}

/// A false level (to the second verifier) or digest (to the first) gives the two verifiers two chains, and the MAC
/// of their swap refuses (Mac). A false final, under one chain, fails the test of the proof (Proof).
#[test]
fn a_false_proof_message_stops_the_run() {
    lie_stops(0, 2, 2, 32_384 + 40, Abort::Mac);
    lie_stops(0, 2, 1, 70, Abort::Mac);
    lie_stops(1, 3, 2, 5, Abort::Proof);
    lie_stops(1, 3, 2, 40, Abort::Proof);
    lie_stops(0, 4, 1, 40, Abort::Proof);
    lie_stops(2, 3, 0, 400, Abort::Proof);
}

/// Each verifier tests the other's final of each proof: a false factor in any of the six finals, under a good MAC
/// and with one chain at both ends, fails the test of that proof (Proof). The finals: E1's and E2's of proof 0 at
/// step 3 (E2's after its digest of the dealing, d_2 and levels), D's and E2's of proof 1 at step 3 (E2's after its
/// 384 bytes of digests), and D's and E1's of proof 2 at step 4.
#[test]
fn a_false_final_fails_the_test_of_its_proof() {
    let to_e1 = 64 + 8_096 + 1_683;
    for (cheat, step, to, at) in
        [(1, 3, 2, 3), (2, 3, 1, to_e1 + 3), (0, 3, 2, 3), (2, 3, 0, 384 + 3), (0, 4, 1, 3), (1, 4, 0, 3)]
    {
        lie_stops(cheat, step, to, at, Abort::Proof);
    }
}

#[test]
fn a_false_opening_of_rho_or_t_stops_the_run() {
    lie_stops(1, 5, 0, 3, Abort::Key);
    lie_stops(2, 7, 1, 4000, Abort::Key);
    lie_stops(0, 6, 2, 32 + 100, Abort::Key);
}

#[test]
fn a_false_hash_stops_the_run() {
    lie_stops(2, 5, 0, 0, Abort::Key);
    lie_stops(0, 6, 1, 32 + 31, Abort::Key);
    lie_stops(0, 6, 1, 0, Abort::Key);
}

/// The echo has 64 bytes; a change in its first or last byte stops the run.
#[test]
fn a_changed_echo_stops_the_run() {
    lie_stops(0, 8, 1, 0, Abort::Mac);
    lie_stops(2, 8, 1, 63, Abort::Mac);
}

/// The seal of piece j, 64 bytes, follows the echo to party j from each of its two holders.
#[test]
fn a_false_seal_stops_the_run() {
    lie_stops(0, 8, 1, 64, Abort::Key);
    lie_stops(1, 8, 2, 127, Abort::Key);
}

/// A corrupt D that runs the network and rewrites E1's levels or digest of the dealing, d_2, or a final that
/// E1 and E2 swap, meets the MAC of the link under seed C. The twin, through the same hook, passes.
#[test]
fn a_dealer_that_rewrites_messages_between_the_signers_is_caught_by_their_mac() {
    for (step, from, to, at) in
        [(2, 1, 2, 0), (2, 1, 2, 9_000), (3, 2, 1, 100), (3, 1, 2, 5), (3, 2, 1, 64 + 8_096 + 1_683 + 40)]
    {
        assert!(rewritten(step, from, to, at, false).is_ok(), "the twin passes");
        assert_eq!(
            rewritten(step, from, to, at, true).err(),
            Some(Abort::Mac),
            "step {step}, {from} to {to}, byte {at}"
        );
    }
}

/// The same for each other pair: a signer that runs the network meets the MAC of the link between D and the
/// other signer.
#[test]
fn a_signer_that_rewrites_messages_between_the_other_two_is_caught() {
    for (step, from, to, at) in
        [(2, 0, 2, 0), (3, 0, 2, 5), (3, 2, 0, 400), (4, 0, 1, 40), (4, 1, 0, 40), (6, 0, 1, 3)]
    {
        assert!(rewritten(step, from, to, at, false).is_ok(), "the twin passes");
        assert_eq!(
            rewritten(step, from, to, at, true).err(),
            Some(Abort::Mac),
            "step {step}, {from} to {to}, byte {at}"
        );
    }
}

/// The states of a generation in roles r from fixed seeds, before its first round.
fn fresh(r: Roles, seeds: Seeds) -> Vec<Listed> {
    (0..3)
        .map(|i| Listed::new(i, r, &list().keys, &seeds.get("keygen", i, 0), &identity(seeds, i), 0).unwrap())
        .collect()
}

/// A copy of a party with its caller.
fn copied(c: &Caller) -> Caller {
    let state = match &c.state {
        State::Listed(s) => State::Listed(s.copied()),
        State::Open(s) => State::Open(s.copied()),
        State::Bound(s) => State::Bound(s.copied()),
    };
    Caller { links: c.links.clone(), roles: c.roles.clone(), party: c.party, step: c.step, state }
}

/// The inputs of an honest generation in roles r, by step and party: the empty input of round 0, what relay gives
/// for each later round, and last the last delivery.
fn inputs_by_step(r: Roles, seeds: Seeds) -> Vec<Vec<Vec<u8>>> {
    let job = Job::Generate(r);
    let mut states = callers(job, fresh(r, seeds));
    let mut all = vec![vec![Vec::new(); 3]];
    for step in 0..steps(job) {
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (i, state) in states.into_iter().enumerate() {
            let (state, reply) = state.round(&all[step][i]).unwrap();
            next.push(state);
            replies.push(reply);
        }
        all.push(links::relay(job, step, &replies).unwrap());
        states = next;
    }
    all
}

/// Each round refuses the input of every other round (Order), which it tells by the round's number at the head of
/// the input, and round 0 by its input being empty; each takes its own input (the twin), and so does the last
/// delivery. Some party gets inputs of one length at two rounds, so the length alone could not tell them apart.
/// Round 2 takes two messages with heads and no number: another input is too short for the first (Malformed), or
/// lacks its head (Order).
#[test]
fn a_round_refuses_the_input_of_another_round() {
    let (r, seeds) = (roles(2, 0), Seeds::Fixed("keygen/order"));
    let all = inputs_by_step(r, seeds);
    let mut alike = 0;
    for i in 0..3 {
        for one in 0..all.len() {
            for other in one + 1..all.len() {
                alike += (all[one][i].len() == all[other][i].len()) as usize;
            }
        }
    }
    assert!(alike > 0, "some party gets inputs of one length at two rounds");
    let last = all.len() - 1;
    let mut states = callers(Job::Generate(r), fresh(r, seeds));
    for step in 0..last {
        let mut next = Vec::new();
        for (i, state) in states.into_iter().enumerate() {
            for other in (0..=last).filter(|&other| other != step) {
                let refused = copied(&state).round(&all[other][i]).err();
                let first = keygen::HEAD + keygen::length(Job::Generate(r), 1, (i == 0) as usize, i);
                let short = step == 2 && all[other][i].len() < first;
                let why = if short { Abort::Malformed } else { Abort::Order };
                assert_eq!(refused, Some(why), "step {step}, party {i}, the input of step {other}");
            }
            next.push(state.round(&all[step][i]).unwrap().0);
        }
        states = next;
    }
    for (i, state) in states.into_iter().enumerate() {
        for other in 0..last {
            let refused = copied(&state).finish(&all[other][i]).err();
            assert_eq!(
                refused,
                Some(Abort::Order),
                "the last delivery, party {i}, the input of step {other}"
            );
        }
        assert!(state.finish(&all[last][i]).is_ok(), "the twin passes");
    }
}

/// relay has no round to feed after the last step (9 in generation, 4 in an import): Order. At the step before it
/// gives the last delivery.
#[test]
fn relay_refuses_a_step_after_the_last() {
    for (job, last) in [(Job::Generate(roles(0, 1)), 9), (Job::Import, 4)] {
        let replies: Vec<Vec<u8>> =
            (0..3).map(|from| vec![0; keygen::outbound(job, last - 1, from)]).collect();
        assert!(keygen::relay(job, last - 1, &replies).is_ok(), "the twin passes");
        assert_eq!(keygen::relay(job, last, &replies).err(), Some(Abort::Order));
    }
}

/// A copy of E2's state, as a snapshot restored mid-run would make, to which a corrupt D sends another o^(2), with
/// only its last value changed: the two d_2 then differ only in their last value, yet the two frames of E2's message
/// to E1 agree in hardly a byte of d_2 (by chance, one in 256), since each body goes under the pad that its own tag
/// names. Under one pad the XOR of the two frames would give the XOR of the two d_2, and with it x_C. A copy given
/// E2's own input sends E2's reply (the twin).
#[test]
fn a_copy_that_gets_another_dealing_sends_under_another_pad() {
    let (r, seeds) = (roles(0, 1), Seeds::Fixed("keygen/copy"));
    let job = Job::Generate(r);
    let mut states = callers(job, fresh(r, seeds));
    // The low bit of the middle byte of o^(2)'s last value, of 23 bits at the end of its packed form.
    let liar = fresh(r, seeds).remove(0).with_fault(2, 2, DEALT / 256 * 736 - 2);
    let mut other = callers(job, vec![liar]).remove(0);
    let (mut inputs, mut others) = (vec![Vec::new(); 3], Vec::new());
    for step in 0..3 {
        let (mut next, mut replies) = (Vec::new(), Vec::new());
        for (i, state) in states.into_iter().enumerate() {
            let (state, reply) = state.round(&inputs[i]).unwrap();
            next.push(state);
            replies.push(reply);
        }
        let (state, reply) = other.round(&inputs[0]).unwrap();
        other = state;
        let mut changed = replies.clone();
        changed[0] = reply;
        others = links::relay(job, step, &changed).unwrap();
        inputs = links::relay(job, step, &replies).unwrap();
        states = next;
    }
    assert_ne!(inputs[2], others[2]);
    let second = states.remove(2);
    let (copy, twin) = (copied(&second), copied(&second));
    let sent = second.round(&inputs[2]).unwrap().1;
    assert_eq!(twin.round(&inputs[2]).unwrap().1, sent, "the twin sends the same");
    let sent_again = copy.round(&others[2]).unwrap().1;
    let (start, agree) = (offset(job, 3, 2, 1) + 64, COEFFS / 256 * 736 - 3);
    let same = (start..start + agree).filter(|&i| sent[i] == sent_again[i]).count();
    assert!(same < agree / 64, "{same} of {agree} bytes agree where d_2 agrees");
}

#[test]
fn every_altered_message_of_generation_gives_an_error_and_no_panic() {
    let report =
        campaign(|| Meter::new(3), |meter, seeds| generate(meter, roles(2, 0), seeds).map(|s| check_key(&s)));
    report.assert_clean();
    assert!(report.borne.is_empty(), "{:?}", report.borne);
}

#[test]
fn every_altered_message_of_an_import_gives_an_error_and_no_panic() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[9; 32], &mut pk, &mut sk));
    let report = campaign(|| Meter::new(3), |meter, seeds| import(meter, &sk, seeds).map(|s| check_key(&s)));
    report.assert_clean();
    assert!(report.borne.is_empty(), "{:?}", report.borne);
}

/// The counts of the phase Keygen, which specs/nunatak.md section 7 quotes: generation in roles (0, 1, 2) takes 9
/// rounds, D sends 43,388 bytes, E1 18,766 and E2 18,702, and E2 receives 56,132 besides the eight round numbers; an
/// import takes 4 rounds and 24,255 bytes. The caller's authentication of round 1 is not counted. cargo test -p
/// nunatak --features cheat --test keygen counts -- --nocapture prints them.
#[test]
fn counts() {
    for (name, job) in [("generate", 0), ("import", 1)] {
        let mut meter = Meter::new(3);
        if job == 0 {
            generate(&mut meter, roles(0, 1), Seeds::Fixed("keygen/counts")).unwrap();
        } else {
            let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
            assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
            import(&mut meter, &sk, Seeds::Fixed("keygen/counts")).unwrap();
        }
        let tally = meter.of(Phase::Keygen);
        let total: u64 = tally.sent.iter().sum();
        println!(
            "{name}: {} rounds, sent by party {:?}, received {:?}, {total} bytes in all",
            tally.rounds, tally.sent, tally.received
        );
        let cpu: Vec<String> = tally.cpu.iter().map(|c| format!("{c:.3}")).collect();
        println!("{name}: cpu by party {cpu:?} s, coordinator {:.4} s", tally.coordinator_cpu);
        if job == 0 {
            assert_eq!(tally.rounds, 9);
            assert_eq!(tally.sent[..], [43_388, 18_766, 18_702]);
            assert_eq!(tally.received[2], 56_132 + 8);
            assert_eq!(total, 80_856);
        } else {
            assert_eq!(tally.rounds, 4);
            assert_eq!(total, 24_255);
        }
    }
}

#[test]
fn a_verifier_that_sends_another_last_coin_is_refused_at_the_swap() {
    use nunatak::field::{Field, Fq11};
    // E1's final values to E2 at step 3 are (a, z, last); the lie changes the first byte of last alone.
    lie_stops(1, 3, 2, 2 * <Fq11 as Field>::BYTES, Abort::Proof);
}

/// An import's parties end with the same sid, which each puts in its report to the owner; the twin, another import of
/// the same key under other fresh seeds, has another sid.
#[test]
fn an_imports_parties_report_one_sid_and_another_run_another() {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(mldsa::keygen(SET, &[5; 32], &mut pk, &mut sk));
    let dealt = keygen::split(&sk, &[1; 32], &[vec![1], vec![2], vec![3]]).unwrap();
    let mut sids = Vec::new();
    for run in 0..2u8 {
        let states: Vec<Listed> = (0..3)
            .map(|i| {
                Listed::import(i, &dealt[i], &list().keys, &[10 * run + i as u8; 32], &[7; 32], 0).unwrap()
            })
            .collect();
        let mut states = callers(Job::Import, states);
        let mut inputs = vec![Vec::new(); 3];
        for step in 0..steps(Job::Import) {
            let mut next = Vec::new();
            let mut replies = Vec::new();
            for (i, s) in states.into_iter().enumerate() {
                let (s, reply) = s.round(&inputs[i]).unwrap();
                next.push(s);
                replies.push(reply);
            }
            inputs = links::relay(Job::Import, step, &replies).unwrap();
            states = next;
        }
        let sid = states[0].sid().expect("fixed by the last round");
        assert!(states.iter().all(|s| s.sid() == Some(sid)));
        sids.push(sid);
    }
    assert_ne!(sids[0], sids[1]);
}

#[test]
fn a_seed_that_repeats_on_another_key_or_list_gives_other_pieces() {
    let key = |seed: u8| {
        let (mut pk, mut sk) = (vec![0u8; 1952], vec![0u8; 4032]);
        assert!(mldsa::sign::keygen(Set::MlDsa65, &[seed; 32], &mut pk, &mut sk));
        sk
    };
    // Party 2 holds pieces 0 and 1, which the seed draws.
    let drawn = |sk: &[u8], seed: u8, keys: &[Vec<u8>; 3]| {
        let bytes = keygen::split(sk, &[seed; 32], keys).unwrap()[2][1952 + 4416..].to_vec();
        [bytes[..64].to_vec(), bytes[8096..8160].to_vec()]
    };
    let list = [vec![1, 2], vec![3], vec![4]];
    let first = drawn(&key(1), 1, &list);
    assert_eq!(first, drawn(&key(1), 1, &list), "a retry gives the same bytes");
    let mut own = key(1);
    own[32] ^= 1;
    let lists = [
        [vec![3], vec![1, 2], vec![4]],
        [vec![1], vec![2, 3], vec![4]],
        [vec![1, 5], vec![3], vec![4]],
        [vec![1, 2], vec![5], vec![4]],
        [vec![1, 2], vec![3], vec![5]],
    ];
    let mut others = vec![drawn(&key(1), 2, &list), drawn(&key(2), 1, &list), drawn(&own, 1, &list)];
    others.extend(lists.iter().map(|l| drawn(&key(1), 1, l)));
    for (case, other) in others.iter().enumerate() {
        assert!(first[0] != other[0] && first[1] != other[1], "case {case}");
    }
    for unfit in [[vec![], vec![3], vec![4]], [vec![3], vec![3], vec![4]], [vec![4], vec![3], vec![4]]] {
        assert_eq!(keygen::split(&key(1), &[1; 32], &unfit).err(), Some(Abort::Malformed));
    }
}
