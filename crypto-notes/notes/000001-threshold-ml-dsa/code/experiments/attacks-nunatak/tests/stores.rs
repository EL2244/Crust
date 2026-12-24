//! Stored shares and dealt bytes: pieces in each other's place, a hole of zeros, and a writer who cannot read.
#[path = "../../attacks-general/tests/stores/mod.rs"]
mod stores;

use attacks_nunatak::frame::{self, Item, Kind};
use attacks_nunatak::group::{Host, ROLES, batch, drawn, generated, importers, run, split, stock_key};
use attacks_nunatak::insider::{Insider, nonce_of, opened, released, tops};
use attacks_nunatak::links::{Caller, Links};
use attacks_nunatak::ring::{
    inverse, inverse_number, matrix_times, minus, plus, poly, scaled, times, unpack, whole_t,
};
use attacks_nunatak::{judge, report};
use harness::seed::{Seeds, fixed};
use mldsa::ring::multiply;
use mldsa::{Matrix, PublicKey, Q, Set, Xof};
use nunatak::engine::Plan;
use nunatak::hash::{self, Key, Sid};
use nunatak::keygen::{Job, Listed, SEAL, Share};
use nunatak::party::Signed;
use stores::{HostKey, PAGE, Store, read_blind, s1_from, stopping, zeroed};

/// Where the first held piece of a stored share begins, and the bytes of one piece with its pair key and salt.
const PIECES: usize = 2 + 1_952 + 3 * 1_536 + SEAL;
const HELD: usize = 64 + 3 * 2_816;

/// The stored string with the parts of its two pieces from this byte on in each other's place. The first 64 bytes of a
/// piece are its pair key and its salt.
fn swapped(stored: &[u8], from: usize) -> Vec<u8> {
    let mut moved = stored.to_vec();
    let (first, second) = moved[PIECES..PIECES + 2 * HELD].split_at_mut(HELD);
    first[from..].swap_with_slice(&mut second[from..]);
    moved
}

fn image(a: &Matrix, s1: &[u32], s2: &[u32]) -> Vec<u32> {
    plus(&matrix_times(a, s1), s2)
}

/// The dealer holds the pair key of piece j, so it takes xi_j and xi'_j off the values that a signer sent for this
/// piece. If they read piece C, what is left is c s1_C and c s2_C. Their image is c t_C, where t_C is t less the
/// images of the dealer's pieces. This gives c, and then s1_C.
fn key_from(
    dealer: &Insider,
    j: usize,
    sid: &Sid,
    plan: &Plan,
    t: usize,
    psi: &[u32],
    psi2: &[u32],
) -> Option<Vec<u32>> {
    let (piece, a) = (dealer.piece(j, sid, t, &nonce_of(plan, sid, t), None), &dealer.public.a);
    let cs1 = scaled(&minus(psi, &piece.xi), inverse_number(8));
    let cs2 = scaled(&minus(psi2, &piece.xi2), inverse_number(Q - 16));
    let [own, other] = [ROLES.a(), ROLES.b()].map(|j| image(a, &dealer.s1[j], &dealer.s2[j]));
    let missing = minus(&minus(&dealer.t, &own), &other);
    let c = multiply(&poly(&image(a, &cs1, &cs2), 0), &inverse(&poly(&missing, 0))?);
    Some(plus(&plus(&times(&inverse(&c)?, &cs1), &dealer.s1[ROLES.a()]), &dealer.s1[ROLES.b()]))
}

/// Honest signers sign an approved message, one of them on the share that it loaded from these bytes, with no tag of
/// its caller. The corrupt dealer follows the protocol and reads the frames. It uses the first message 3 if E1 is that
/// signer, and else the first release.
fn read_by_the_dealer(play: &str, as_built: &str, signer: usize, from: usize) {
    let seeds = Seeds::Fixed("attacks-nunatak/stores/swapped");
    let shares = generated(seeds);
    let Some(loaded) = Share::decode(&swapped(&shares[signer].encode().unwrap(), from)) else {
        return report(play, "no key, the load is refused", as_built);
    };
    let (mut hosts, dealer) = (Host::all(&shares, seeds), Insider::new(&shares[ROLES.dealer]));
    hosts[signer].restart(loaded.share());
    let plan = Plan { roles: ROLES, fresh: 64, old: Vec::new(), attempts: (0..64).collect() };
    if let Err(abort) = batch(&mut hosts, plan.clone()) {
        return report(play, &format!("no key, the batch ends with {abort:?}"), as_built);
    }
    let mut approval = hosts[ROLES.second].party.approve(ROLES, b"", b"approved").unwrap();
    let (mut starts, mut answers, mut releases): (Vec<Item>, Vec<Item>, _) = (vec![], vec![], 0);
    let mut frame = hosts[ROLES.first].party.sign(ROLES, b"", b"approved", 1).unwrap();
    let found = loop {
        let items = frame::read(&frame);
        starts.extend(items.iter().filter(|i| i.kind == Kind::Start).cloned());
        let named =
            |i: &Item| (starts[i.number as usize].sid.unwrap(), starts[i.number as usize].number as usize);
        if let Some(open) = items.iter().find(|i| i.kind == Kind::Open && signer == ROLES.first) {
            let ((sid, t), (psi, psi2)) = (named(open), opened(&open.message));
            break key_from(&dealer, ROLES.a(), &sid, &plan, t, &psi, &psi2);
        }
        let reply = hosts[ROLES.second].party.cosign(&mut approval, &frame).unwrap();
        let items = frame::read(&reply);
        answers.extend(items.iter().filter(|i| i.kind == Kind::Answer).cloned());
        if let Some(release) = items.iter().find(|i| i.kind == Kind::Release) {
            let answer = answers.iter().find(|i| i.number == release.number).unwrap();
            let ((sid, t), values) =
                (named(release), released(&release.message, &tops(&answer.message)).unwrap());
            releases += 1;
            break key_from(&dealer, ROLES.b(), &sid, &plan, t, &values.psi, &values.psi2);
        }
        let Ok(Signed::Send(next)) = hosts[ROLES.first].party.signing(&reply) else { break None };
        frame = next;
    };
    let outcome = format!("{}, releases: {releases}", judge::key(&dealer.pk, found.as_deref()));
    report(play, &outcome, as_built);
}

#[test]
fn pieces_in_each_others_place() {
    let refused = "no key, the load is refused";
    for (signer, name, in_place) in
        [(ROLES.first, "E1", "no key, releases: 0"), (ROLES.second, "E2", "no key, releases: 1")]
    {
        read_by_the_dealer(
            &format!("{name} loads its pieces in each other's place, pair keys in place"),
            refused,
            signer,
            64,
        );
        read_by_the_dealer(
            &format!("{name} loads pieces and pair keys in each other's place"),
            refused,
            signer,
            0,
        );
        read_by_the_dealer(&format!("{name} loads all in place"), in_place, signer, HELD);
    }
}

/// The name of a run, from the deliveries before rounds 1 and 2, which the network sees.
fn run_name(roles: u8, seen: &[Vec<Vec<u8>>]) -> Sid {
    let (first, second) = ([&seen[0][2][1..], &seen[0][0][1 + 32 + 1_568..]].concat(), &seen[1][0]);
    let next = 85 + 1_568 + Set::MlDsa87.sig_len();
    let ciphertexts = [&second[85..85 + 1_568], &second[next + 85..next + 85 + 2 * 1_568]].concat();
    Xof::sha3_512().with(b"nunatak/keygen").with(&[roles]).with(&first).with(&ciphertexts).digest64()
}

fn first_32(key: &Key, sid: &Sid, label: &[u8], number: u32) -> Key {
    let mut out = [0; 32];
    hash::stream(key, sid, label, number).squeeze(&mut out);
    out
}

/// The value that party 1 opens to party 0 in round 2 of an import. Party 0 takes the pad off with their pair key,
/// which it forms from its own seeds.
fn opened_to_party_0(seeds: Seeds, seen: &[Vec<Vec<u8>>]) -> Vec<u32> {
    let (fresh, identity): (Key, Key) = (seeds.get("import", 0, 0), seeds.get("identity", 0, 0));
    let own = hash::digest(&identity, &[&b"nunatak/keygen-identity"[..], &fresh].concat());
    let (mut kem_seed, mut pad, sid) = ([0; 64], vec![0; 4_416], run_name(0, seen));
    hash::stream(own[..32].try_into().unwrap(), &[0; 64], b"nunatak/keygen-kem", 1).squeeze(&mut kem_seed);
    let secret = kem::decapsulate(kem::Set::MlKem1024, &kem_seed, &seen[1][0][85..85 + 1_568]).unwrap();
    let (key, (body, tag)) =
        (first_32(&secret, &sid, b"nunatak/keygen-pair", 0), seen[2][0][1..].split_at(4_416));
    hash::stream(&key, &hash::pad_name(&sid, &tag[..32]), b"nunatak/keygen-pad", 7).squeeze(&mut pad);
    unpack(&Vec::from_iter(body.iter().zip(pad).map(|(x, y)| x ^ y)), 1_536, 23)
}

/// An import in which the bytes of honest party 1 have a page of zeros inside piece 0, which corrupt party 0 lacks.
/// The true image of piece 0 less the opened one is the image of the values in the hole. These follow by linear algebra,
/// and with the two pieces of party 0 they are coefficients of s1 and s2.
fn hole(play: &str, as_built: &str, zeros: bool) {
    let seeds = Seeds::Fixed("attacks-nunatak/stores/hole");
    let (pk, sk) = stock_key(seeds);
    let (mut bytes, hole, start) = (split(&sk, seeds), 2 * PAGE..3 * PAGE, 1_952 + 4_416);
    bytes[1] = zeroed(&bytes[1], if zeros { hole.clone() } else { 0..0 });
    let (Ok(callers), mut seen) = (importers(&bytes, seeds), Vec::new()) else {
        return report(play, "no key, the import refuses the bytes", as_built);
    };
    let ended = run(Job::Import, callers, |_, inputs| seen.push(inputs.clone()));
    let (a, own) = (PublicKey::expand(Set::MlDsa65, &pk).unwrap().a, &bytes[0]);
    let t = whole_t(&pk, &unpack(&own[1_952..], 1_536, 23));
    let held = plus(&unpack(&own[start..], 2_816, 23), &unpack(&own[start + 8_096..], 2_816, 23));
    let lost =
        minus(&minus(&t, &image(&a, &held[..1_280], &held[1_280..])), &opened_to_party_0(seeds, &seen));
    let bits = 8 * (hole.start - start)..8 * (hole.end - start);
    let (low, high) = (|k: usize| bits.contains(&(23 * k)), |k: usize| bits.contains(&(23 * k + 22)));
    let outside = Vec::from_iter((0..2_816).map(|k| (!low(k) && !high(k)).then_some(0)));
    let part = s1_from(&a, &lost, &outside).unwrap();
    let part = [part.clone(), minus(&lost, &matrix_times(&a, &part))].concat();
    let (sum, inside) = (plus(&held, &part), |k: usize| low(k) && high(k));
    let found = s1_from(&a, &t, &Vec::from_iter((0..2_816).map(|k| inside(k).then_some(sum[k]))));
    let count = (0..2_816).filter(|&k| inside(k)).count();
    let outcome = format!(
        "{}, {count} values in the page, the run ends with {:?}",
        judge::key(&pk, found.as_deref()),
        ended.err()
    );
    report(play, &outcome, as_built);
}

#[test]
fn a_hole_of_zeros_in_dealt_bytes() {
    let play =
        "4,096 zero bytes inside the piece that the corrupt party lacks, in the dealt bytes of an import";
    hole(play, "no key, the import refuses the bytes", true);
    hole("the bytes as they were dealt", "no key, 1424 values in the page, the run ends with None", false);
}

/// The caller's load: the tag under its own key, and then the crate's tests.
fn loads(host: &HostKey, stored: &[u8]) -> bool {
    host.untagged(stored).and_then(Share::decode).is_some()
}

/// E2 of the key generation is corrupt and lacks piece A, which party 0 stores first.
#[test]
fn blind_writes_under_a_tag() {
    let (seeds, host) =
        (Seeds::Fixed("attacks-nunatak/stores/blind"), HostKey(fixed("attacks-nunatak/host", 0)));
    let (links, fresh) = (Links::signed(seeds), |i| (seeds.get("keygen", i, 0), seeds.get("identity", i, 0)));
    let state =
        |i| drawn(Listed::new(i, ROLES, &links.keys, &fresh(i).0, &fresh(i).1, 0).unwrap(), fresh(i), 0);
    let (job, mut seen) = (Job::Generate(ROLES), Vec::new());
    let callers = Caller::all(&links, job, (0..3).map(state).collect());
    let shares = run(job, callers, |_, inputs| seen.push(inputs.clone())).unwrap();
    let (own, clear) = (Insider::new(&shares[ROLES.second]), shares[0].encode().unwrap());
    let judged = |piece: &[u32]| {
        judge::key(&own.pk, Some(&plus(&plus(piece, &own.s1[ROLES.b()]), &own.s1[ROLES.c()])))
    };

    let values = PIECES + 64..PIECES + 64 + 3 * 1_280;
    let (read, count) = read_blind(&host.tagged(&clear), |b| loads(&host, b), values);
    let outcome = format!("{}, {} bytes in {count} loads", judged(&unpack(&read, 1_280, 24)), read.len());
    report("blind writes under a tag, on the piece of s1", &outcome, "key, 3840 bytes in 405263 loads");

    // In a generated key, pieces A and B follow from their pair keys and the name of the run.
    let from_key = |read: &[u8]| {
        let (mut key, mut piece) = ([0; 32], vec![0; 1_280]);
        key[..read.len()].copy_from_slice(read);
        let mut stream = hash::stream(&key, &run_name(ROLES.byte(), &seen), b"nunatak/keygen-piece", 0);
        hash::uniform(&mut stream, &mut piece);
        judged(&piece)
    };
    let (read, count) = read_blind(&host.tagged(&clear), |b| loads(&host, b), PIECES..PIECES + 32);
    let outcome = format!("{}, {} bytes in {count} loads", from_key(&read), read.len());
    report("blind writes under a tag, on the pair key of the piece", &outcome, "key, 32 bytes in 3338 loads");

    let (read, _) =
        Store::new(&host.tagged(&clear), stopping(|b| loads(&host, b))).read_blind(PIECES..PIECES + 32);
    let outcome = format!("{}, {} bytes", from_key(&read), read.len());
    report("the same at a host that stops at a refused load", &outcome, "no key, 0 bytes");

    let load = |b: &[u8]| host.unsealed(b).is_some_and(|clear| Share::decode(&clear).is_some());
    let (read, count) = read_blind(&host.sealed(&clear), load, PIECES..PIECES + 32);
    let outcome = format!("{}, {} bytes in {count} loads", from_key(&read), read.len());
    report("the same at a host that also encrypts the store", &outcome, "no key, 32 bytes in 3666 loads");
}
