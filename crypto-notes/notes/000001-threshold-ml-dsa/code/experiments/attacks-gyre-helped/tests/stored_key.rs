//! A writer of the store (specification, section 12), in setting B at 2 of 3 with three helpers. The coordinator and
//! holder 1 are corrupt, and in the play on a helper's points helper 2 is too. The writer cannot read the string of an
//! honest party and does not hold its guard. Key generation, store, load, hand-off and signing are real. The batches
//! of the long plays are dealt. In the plays on false parts the string either keeps its MAC, or the host slips and
//! seals it again. A lock gives 11 equations modulo q, so 117 attempts serve plain elimination in 1,280 unknowns.
#[path = "support/store.rs"]
mod store;
use attacks_gyre_helped::algebra::{from_transform, from_two, lock_rows, mix, solve};
use attacks_gyre_helped::judge::{KEY, NO_KEY, key, report};
use attacks_gyre_helped::lock::{APPROVED, read};
use attacks_gyre_helped::world::{Keys, hand_off, request};
use gyre_helped::extension::F11;
use gyre_helped::field::{Q, add, mul, sub};
use gyre_helped::hand_off::{SHOWN_LANE, label_of, pack_digits, width};
use gyre_helped::hash::{Digest, short, values};
use gyre_helped::key::{HelperKey, HolderKey, M_VALUES, N1, N2, V_LEN, inner, vector};
use gyre_helped::keygen::Committee;
use gyre_helped::pack::{point, weights};
use gyre_helped::public_test::w1_of;
use gyre_helped::sign::{
    AT_TAGS, Signer, challenge, digits_of, first_link, formatted, next_link, request_one, request_three,
    request_two, weight_of,
};
use gyre_helped::wire::Reader;
use mldsa::Poly;
use std::ops::Range;
use store::{nothing, prepare, two_rounds};

const GUARD: [u8; 32] = [0x5a; 32];
const REFUSED: &str = "the load refuses";
/// The parts of a holder's string: the share of s1, the shares of each sigma_i, K and the pair keys.
const HEAD: usize = 6 + 64 + 24 + 32 + 3 * N2;
const SHARE: Range<usize> = HEAD..HEAD + 3 * N1;
const SIGMA: Range<usize> = SHARE.end..SHARE.end + 33 * 256 * 3;
const LOCK_KEY: Range<usize> = SIGMA.end..SIGMA.end + 33 * V_LEN;
const PAIRS: Range<usize> = LOCK_KEY.end..LOCK_KEY.end + 32 * 6;
/// The points of each K_i in a helper's string.
const POINTS: Range<usize> = HEAD..HEAD + 33 * V_LEN * 3;

fn generate() -> Keys {
    Keys::generate(&Committee::setting_b(3, 2, 3, 1, 1, 1).unwrap(), "store")
}

/// The store of holder 0, as the writer meets it: it writes bytes, and sees whether the next load passes.
struct Disk {
    bytes: Vec<u8>,
    kid: Digest,
    loads: usize,
}

impl Disk {
    fn write(&mut self, at: usize, bytes: &[u8]) {
        self.bytes[at..at + bytes.len()].copy_from_slice(bytes);
    }

    fn loads(&mut self) -> bool {
        self.loads += 1;
        HolderKey::load(&GUARD, &self.kid, 0, &self.bytes).is_some()
    }
}

/// The writer tries each value of a byte until the load passes, which also puts the true byte back. It reads the pair
/// keys of holder 0 with the three helpers, and these open a hand-off that was recorded before.
fn blind(writes: bool) -> String {
    let keys = generate();
    let (public, mut signers) = (&keys.public, keys.signers());
    let record = prepare((&keys.helpers, &[public; 3]), (&mut signers, public), &[0, 1], [1; 32]).unwrap();
    let opened = two_rounds(public, &record.handed, 0, &mut signers, nothing).unwrap();
    let bytes = keys.holders[0].store(public, &GUARD).unwrap().to_vec();
    let mut disk = Disk { bytes, kid: public.kid(), loads: 0 };
    let mut byte = |at: usize| {
        let mut passes = |v: &u8| {
            disk.write(at, &[*v]);
            disk.loads()
        };
        (0..=255).find(|v| writes && passes(v)).unwrap_or(0)
    };
    let found: Vec<u8> = (PAIRS.start + 96..PAIRS.end).map(&mut byte).collect();
    let (mut xi, w) = (record.handed.shares[0][0][..N1].to_vec(), weights(&[1, 2, 3], &[0]));
    for (a, j) in (0..3).flat_map(|a| [(a, 0), (a, 1)]) {
        let pair = if j == 0 { &found[32 * a..32 * a + 32] } else { &keys.holders[1].helpers()[a] };
        let [from, to, group] = [a as u32, j, 0].map(u32::to_le_bytes);
        let mask = values(b"gyre-helped/hand-off", &[pair, &from, &to, &record.handed.label, &group], N1);
        (0..N1).for_each(|c| xi[c] = add(xi[c], mul(w[0][a], mask[c])));
    }
    let s1 = from_two(&opened.psi, &opened.c_hat, &xi, &[0; 256]).unwrap();
    format!("{} loads: {}", disk.loads, key(public.pk(), &s1))
}

/// The writer puts a string of its own making on the disk, sealed with no guard. It takes the public data and the hash
/// of the image from the string of holder 1. This shows only whether the seal reads the guard.
fn sealed_by_the_writer() -> &'static str {
    let keys = generate();
    let bytes = keys.holders[0].store(&keys.public, &GUARD).unwrap().to_vec();
    let mut disk = Disk { bytes, kid: keys.public.kid(), loads: 0 };
    let own = keys.holders[1].store(&keys.public, &[0; 32]).unwrap();
    let body =
        [&[1, 1, 0, 0, 0, 0], &own[6..HEAD], &vec![0; PAIRS.end - HEAD], &own[PAIRS.end..][..32]].concat();
    disk.write(0, &[&body[..], &short(b"gyre-helped/stored", &[&[], &body])].concat());
    if disk.loads() { "the load passes" } else { REFUSED }
}

#[test]
fn a_writer_reads_the_store_by_the_verdicts_of_load() {
    report("96 bytes by verdicts, one recorded attempt", &blind(true), &format!("10666 loads: {KEY}"));
    report(
        "the same with no write, and zeros for the 96 bytes",
        &blind(false),
        &format!("0 loads: {NO_KEY}"),
    );
    report("a string sealed by the writer", sealed_by_the_writer(), REFUSED);
}

/// A stored string with zeros in the given parts, which the host seals again if it slips.
fn zeroed(string: &[u8], parts: &[Range<usize>], slip: bool) -> Vec<u8> {
    let (mut out, body) = (string.to_vec(), string.len() - 32);
    parts.iter().for_each(|part| out[part.clone()].fill(0));
    if slip {
        let seal = short(b"gyre-helped/stored", &[&GUARD, &out[..body]]);
        out[body..].copy_from_slice(&seal);
    }
    out
}

/// Holder 0 after a load of its string with zeros in the given parts.
fn loaded(keys: &Keys, parts: &[Range<usize>], slip: bool) -> Option<HolderKey> {
    let string = zeroed(&keys.holders[0].store(&keys.public, &GUARD).unwrap(), parts, slip);
    Some(HolderKey::load(&GUARD, &keys.public.kid(), 0, &string)?.1)
}

/// The verdict on the solution of the first 1,280 rows, whose unknown is s1 less a known vector.
fn verdict(keys: &Keys, mut rows: Vec<Vec<u32>>, known: impl Fn(usize) -> u32) -> String {
    rows.truncate(N1);
    let part = from_transform(&solve(rows, N1).expect("full rank").concat());
    key(keys.public.pk(), &Vec::from_iter((0..N1).map(|c| add(part[c], known(c))))).into()
}

/// The share of s1 of holder 0 alone is zero. Round 2 then lacks its term, and the lock of holder 1 still holds it.
fn share(parts: &[Range<usize>], slip: bool, attempts: usize) -> String {
    let mut keys = generate();
    let Some(victim) = loaded(&keys, parts, slip) else { return REFUSED.into() };
    keys.holders[0] = victim;
    let (public, own, mut batch) = (&keys.public, &keys.holders[1], keys.dealt_batch("share", attempts));
    let (mut senders, mut signers, mut rows) = (keys.senders(&mut batch), keys.signers(), Vec::new());
    for g in 0..attempts {
        let request = request(&mut signers, g as u32, &[0, 1], 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let got = read(public, &handed, (0, 0), &mut signers, own).unwrap();
        rows.extend(lock_rows(public, own.k(), &got.c_hat, got.excess));
    }
    verdict(&keys, rows, |c| mul(weight_of(&[0, 1], 1), own.s1()[c]))
}

/// The points of each K_i at helper 0 alone are zero, so its part of the tag of holder 1 is missing. K_1 and the point
/// of helper 2 fix the true point, and the lane and the point of helper 2 fix V0 at helper 0.
fn points(parts: &[Range<usize>], slip: bool, attempts: usize) -> String {
    let mut keys = generate();
    let string = zeroed(&keys.helpers[0].store(&keys.public, &GUARD).unwrap(), parts, slip);
    let Some((_, victim)) = HelperKey::load(&GUARD, &keys.public.kid(), 0, &string) else {
        return REFUSED.into();
    };
    keys.helpers[0] = victim;
    let (public, own, mut batch) = (&keys.public, &keys.holders[1], keys.dealt_batch("points", attempts));
    let at_2: Vec<_> = batch.groups[2].iter().map(|g| vector(&pack_digits(&g.e), &g.xi, &g.x)).collect();
    let (mut senders, mut signers, mut rows) = (keys.senders(&mut batch), keys.signers(), Vec::new());
    let (to_0, to_lane) = (&weights(&[0, point(2)], &[point(0)])[0], weights(&[1, 2, 3], &[0])[0][0]);
    let missing = mix(to_0, &[own.k().to_vec(), keys.helpers[2].k()[1].clone()]);
    let missing: Vec<F11> = missing.iter().map(|k| k.scale(to_lane)).collect();
    for g in 0..attempts {
        let request = request(&mut signers, g as u32, &[0, 1], 1, &[0, 1, 2]);
        let handed = hand_off(public, &batch, &mut senders, &mut signers, &request).unwrap();
        let got = read(public, &handed, (0, 0), &mut signers, own).unwrap();
        // The excess is -<missing, V0 at helper 0>, with V0 = seen - c * Sigma in the lane.
        let y = inner(&missing, &mix(to_0, &[got.seen, at_2[g].clone()])).plus(got.excess);
        rows.extend(lock_rows(public, &missing, &got.c_hat.map(|c| mul(c, to_0[0])), y));
    }
    verdict(&keys, rows, |_| 0)
}

/// With pair keys of zeros at holder 0, the coordinator makes up a hand-off that no helper sent, and knows each mask
/// and pad. It gives the challenge and the messages of rounds 2 and 3, less all that these keys give.
fn made_up(keys: &Keys, signers: &mut [Signer], g: u32) -> (Poly, Vec<u32>, Vec<u32>) {
    let (public, m, shown) = (&keys.public, formatted(b"", APPROVED).unwrap(), vec![0; SHOWN_LANE]);
    let request = request(signers, g, &[0, 1], 1, &[0, 1, 2]);
    let label = label_of(public, &[0; 64], &request, &shown);
    let (mut macs, mut held, w) = ([0; 32], vec![0; width(2)], weights(&[1, 2, 3], &[0]));
    for a in 0..3 {
        let [from, to, group] = [a as u32, 0, g].map(u32::to_le_bytes);
        let mac = short(b"gyre-helped/mac", &[&[0; 32], &from, &to, &label]);
        (0..32).for_each(|b| macs[b] ^= mac[b]);
        let mask = values(b"gyre-helped/hand-off", &[&[0; 32], &from, &to, &label, &group], held.len());
        (0..held.len()).for_each(|c| held[c] = add(held[c], mul(w[0][a], mask[c])));
    }
    let victim = &mut signers[0];
    victim.take(public, &[request.encode(), vec![0; 64], shown, macs.to_vec()].concat()).unwrap();
    victim.round1_among(public, &[0, 1], &m, &request_one(&label, g, 0, &m)).unwrap();
    let e: Vec<u32> = (0..308).map(|i| if i == 0 { g } else { 0 }).collect();
    let claim = [vec![Q / 2; N1], vec![16 * 261888; N2]];
    let second = victim.round2(public, &request_two(&label, g, 0, &e)).unwrap();
    let third = victim.round3(public, &request_three(&label, g, 0, &claim[0], &claim[1])).unwrap();
    let chain = next_link(&first_link(&label, g, 0, &m), &e);
    let bare = |message: &[u8], chain: &Digest, from: usize| {
        let sent = Reader::new(message).list(1 << 20).unwrap();
        let pad = values(b"gyre-helped/pad", &[&[0; 32], &[0; 4], &[1, 0, 0, 0], chain], sent.len());
        Vec::from_iter((0..sent.len()).map(|c| sub(sub(sent[c], pad[c]), held[from + c])))
    };
    let c_hat = challenge(&public.mu(b"", APPROVED).unwrap(), &w1_of(&[0; N2], &digits_of(&e))).1;
    (c_hat, bare(&second, &chain, 0), bare(&third, &next_link(&chain, &claim.concat()), AT_TAGS - M_VALUES))
}

/// Round 2 of one made-up attempt shows the share that holder 0 holds.
fn pair_keys(parts: &[Range<usize>], slip: bool) -> String {
    let mut keys = generate();
    let Some(victim) = loaded(&keys, parts, slip) else { return REFUSED.into() };
    keys.holders[0] = victim;
    let (c_hat, second, _) = made_up(&keys, &mut keys.signers(), 0);
    let part = from_two(&second[..N1], &c_hat, &[0; N1], &[0; 256]).unwrap();
    let own = |c: usize| mul(weight_of(&[0, 1], 1), keys.holders[1].s1()[c]);
    key(keys.public.pk(), &Vec::from_iter((0..N1).map(|c| add(part[c], own(c))))).into()
}

/// Round 3 shows <c, share of sigma_1>, and with the share of holder 1 this is <K_1, c * Sigma>. The claim on E
/// differs in each attempt, and so does the challenge.
fn sigma(parts: &[Range<usize>], slip: bool, attempts: u32) -> String {
    let mut keys = generate();
    let Some(victim) = loaded(&keys, parts, slip) else { return REFUSED.into() };
    keys.holders[0] = victim;
    let (own, mut signers, mut rows) = (&keys.holders[1], keys.signers(), Vec::new());
    for g in 0..attempts {
        let (c_hat, _, third) = made_up(&keys, &mut signers, g);
        let mine = (0..256).fold(F11::ZERO, |sum, p| sum.plus_scaled(own.sigma()[1][p], c_hat[p]));
        let y = F11::at(&third, M_VALUES + 11).plus(mine.scale(weight_of(&[0, 1], 1)));
        rows.extend(lock_rows(&keys.public, own.k(), &c_hat, y));
    }
    verdict(&keys, rows, |_| 0)
}

/// Under a whole false key, round 2 and the part of holder 0 in the lock of holder 1 hold only masks and pads.
fn whole() -> String {
    let mut keys = generate();
    keys.holders[0] = loaded(&keys, &[SHARE, SIGMA, LOCK_KEY, PAIRS], true).unwrap();
    let (_, second, third) = made_up(&keys, &mut keys.signers(), 0);
    let left = second.iter().chain(&third[M_VALUES + 11..]).filter(|&&v| v != 0).count();
    format!("{left} values of round 2 and of the lock of holder 1 are not known ahead")
}

#[test]
fn false_parts_under_a_new_seal_give_the_key() {
    report("share of s1 zero, sealed again, 117 attempts", &share(&[SHARE], true, 117), KEY);
    report("true key, 117 attempts", &share(&[], true, 117), NO_KEY);
    report("points of a helper zero, sealed again, 117 attempts", &points(&[POINTS], true, 117), KEY);
    report("true points, 117 attempts", &points(&[], true, 117), NO_KEY);
}

#[test]
fn known_pair_keys_under_a_new_seal_give_the_key() {
    report("pair keys zero, sealed again, one attempt", &pair_keys(&[PAIRS], true), KEY);
    report("share and pair keys zero, sealed again, one attempt", &pair_keys(&[SHARE, PAIRS], true), NO_KEY);
    report("share and pair keys zero, sealed again, 117 attempts", &sigma(&[SHARE, PAIRS], true, 117), KEY);
    let all = [SHARE, SIGMA, LOCK_KEY, PAIRS];
    report("all secrets zero, sealed again, 117 attempts", &sigma(&all, true, 117), NO_KEY);
    let known = "0 values of round 2 and of the lock of holder 1 are not known ahead";
    report("all secrets zero, sealed again, one attempt", &whole(), known);
}

#[test]
fn false_parts_under_the_true_seal_do_not_load() {
    report("share of s1 zero, 117 attempts", &share(&[SHARE], false, 117), REFUSED);
    report("points of a helper zero, 117 attempts", &points(&[POINTS], false, 117), REFUSED);
    report("pair keys zero, one attempt", &pair_keys(&[PAIRS], false), REFUSED);
    report("share and pair keys zero, 117 attempts", &sigma(&[SHARE, PAIRS], false, 117), REFUSED);
}
