//! Piece C moved by (x, -A x) at both signers, which keeps t. E2 then tests moved sums, and releases attempts that
//! the test would refuse on the true pieces. The corrupt E1 knows x, and reads bounds on c s1 and c s2 from these
//! releases. With x taken off, nearly all of them still give valid signatures, so the move need not show.
use attacks_nunatak::bounds::{self, Bound, sum};
use attacks_nunatak::frame::{self, Item, Kind};
use attacks_nunatak::group::{self, Host, ROLES, formatted};
use attacks_nunatak::ideal::{self, Ideal};
use attacks_nunatak::insider::{Attempt, Challenged, Insider, Released, in_range, window};
use attacks_nunatak::ring::{SET, matrix_times, minus, pack, plus, s1_from_s2, scaled, times, unpack};
use attacks_nunatak::{judge, links, report, turns};
use harness::seed::{Seeds, fixed};
use harness::stock::verifies;
use mldsa::{PublicKey, Q, Xof};
use nunatak::engine::Plan;
use nunatak::keygen::{Job, Share};
use nunatak::{Abort, online};
use rayon::prelude::*;

/// Bounds count if they lie this near to zero. Values of c s1 and c s2 have a deviation of 18. On true pieces (T1) and
/// (T3) keep each bound at 196 or more from zero, where it says nothing.
const REACH: i64 = 48;

/// A move of piece C: what is added to its parts of s1 and s2.
struct Move(Vec<u32>, Vec<u32>);

impl Move {
    /// (x, -A x) for a random x.
    fn keeping_t(pk: &[u8]) -> Move {
        let x: Vec<u32> =
            (0..1280).map(|i| u32::from_le_bytes(fixed("attacks-nunatak/moved/x", i)) % Q).collect();
        let ax = matrix_times(&PublicKey::expand(SET, pk).unwrap().a, &x);
        Move(x, minus(&[0; 1536], &ax))
    }

    /// The true sums psi and psi' behind the sums on moved pieces.
    fn undone(&self, at: &Challenged, psi: &[u32], psi2: &[u32]) -> (Vec<u32>, Vec<u32>) {
        (minus(psi, &scaled(&times(&at.c, &self.0), 8)), plus(psi2, &scaled(&times(&at.c, &self.1), 16)))
    }

    /// What E1 reads in a release.
    fn read(&self, e1: &Insider, a: &Attempt, at: &Challenged, r: &Released) -> Read {
        let (psi, psi2) = (sum(&at.psi[0], &at.psi[1], &r.psi), sum(&at.psi2[0], &at.psi2[1], &r.psi2));
        let (psi, psi2) = self.undone(at, &psi, &psi2);
        Read {
            refused: !(window(&psi2, &psi2, &at.w1, &at.ct0) && in_range(&psi)),
            signature: a.response(&psi, r).and_then(|z| a.signature(at, &z)),
            bounds: bounds::shown(e1, a, at, r, (&psi, &psi2), REACH),
        }
    }
}

struct Read {
    /// Whether the test refuses the true sums.
    refused: bool,
    signature: Option<Vec<u8>>,
    bounds: Vec<Bound>,
}

/// The bytes of an import as they arrive. Party 0 knows the plain bytes of piece 2, the last piece in its own bytes and
/// in those of party 1. The difference of old and new bytes is added for the named parties, as on a link that carries
/// no tag. The digest is formed again for the parties below read: party 0 can do so for its own bytes, and only a false
/// owner, or one who reads them, for those of party 1. It gives the bytes, the move and the true key s.
fn handed(
    seeds: Seeds,
    by: fn(&[u8]) -> Move,
    moved: &[usize],
    read: usize,
) -> (Vec<Vec<u8>>, Move, Vec<u32>) {
    let (pk, sk) = group::stock_key(seeds);
    let (mut bytes, by, at) = (group::split(&sk, seeds), by(&pk), 1952 + 4416 + 8096);
    let old = bytes[0][at..at + 8096].to_vec();
    let new = pack(&plus(&unpack(&old, 2816, 23), &[&by.0[..], &by.1].concat()), 23);
    for &party in moved {
        (0..8096).for_each(|i| bytes[party][at + i] ^= old[i] ^ new[i]);
    }
    for party in 0..read {
        let (body, digest) = bytes[party].split_at_mut(at + 8096);
        let hash = Xof::sha3_512().with(b"nunatak/keygen-handing").with(&[party as u8]);
        digest.copy_from_slice(&hash.with(body).digest64());
    }
    let key = mldsa::encode::sk_decode(SET, &sk);
    (bytes, by, [&key.s2.as_flattened()[..1536], &key.s1.as_flattened()[..1280]].concat())
}

/// The shares of an import, or what parties 1 and 2 say in the first round in which a party refuses.
fn import(bytes: &[Vec<u8>], seeds: Seeds) -> Result<Vec<Share>, String> {
    fn all<T>(results: Vec<Result<T, Abort>>) -> Result<Vec<T>, String> {
        let said =
            format!("import refused, {:?} and {:?}", results[1].as_ref().err(), results[2].as_ref().err());
        results.into_iter().collect::<Result<Vec<T>, Abort>>().map_err(|_| said)
    }
    let mut callers = group::importers(bytes, seeds).map_err(|why| format!("bytes refused, {why:?}"))?;
    let mut inputs = vec![Vec::new(); 3];
    for step in 0..4 {
        let moves = all(callers.into_iter().zip(&inputs).map(|(c, input)| c.round(input)).collect())?;
        let replies: Vec<Vec<u8>>;
        (callers, replies) = moves.into_iter().unzip();
        inputs = links::relay(Job::Import, step, &replies).unwrap();
    }
    all(callers.into_iter().zip(&inputs).map(|(c, input)| c.finish(input)).collect())
}

/// E1 opens each attempt of six batches that passes its early test. The judge tests the bounds on the true key s.
fn releases(e1: &Share, e2: &Share, dealer: &Share, by: &Move, s: &[u32], seeds: Seeds) -> String {
    let (mut e1, mut e2, dealer) = (Insider::new(e1), Host::start(e2, seeds), Host::start(dealer, seeds));
    let (mut released, mut refused, mut valid, mut found) = (0, 0, 0, Vec::new());
    for batch in 0..6 {
        let plan = Plan { roles: ROLES, fresh: 64, old: Vec::new(), attempts: (0..64).collect() };
        let b = e1.batch_as_first(&mut e2, &dealer, &plan, &[batch; 32]).unwrap();
        for t in 0..64 {
            let message = format!("approved {batch} {t}").into_bytes();
            let mut approval = e2.party.approve(ROLES, b"", &message).unwrap();
            let mut a = turns::start(&e1, &mut e2, &mut approval, &b, t, &message).unwrap();
            if !a.early(&[0; 1536]) {
                a.close(&mut e2, &mut approval).unwrap();
                continue;
            }
            let (psi, psi2, tag) = (a.at.psi[0].clone(), a.at.psi2[0].clone(), a.at.tag);
            if let Some(r) = a.open(&mut e2, &mut approval, &psi, &psi2, &tag).unwrap() {
                let read = by.read(&e1, &a.attempt, &a.at, &r);
                (released, refused) = (released + 1, refused + usize::from(read.refused));
                valid += read.signature.iter().filter(|sig| verifies(&e1.pk, b"", &message, sig)).count();
                found.extend(read.bounds);
            }
        }
    }
    let (on_s2, wrong) =
        (found.iter().filter(|b| b.place < 1536).count(), found.iter().filter(|b| !b.holds(s)).count());
    let bounds = format!("bounds on c s1 {}, on c s2 {on_s2}, false {wrong}", found.len() - on_s2);
    format!("releases {released}, refused by the true test {refused}, valid signatures {valid}, {bounds}")
}

#[test]
fn pieces_moved_in_an_import() {
    let seeds = Seeds::Fixed("attacks-nunatak/moved/import");
    let reading = |by: fn(&[u8]) -> Move, moved: &[usize], read: usize| {
        let (bytes, by, key) = handed(seeds, by, moved, read);
        import(&bytes, seeds).map_or_else(|why| why, |s| releases(&s[0], &s[1], &s[2], &by, &key, seeds))
    };
    let play = |by: fn(&[u8]) -> Move, moved: &[usize]| reading(by, moved, 2);
    let hidden = reading(Move::keeping_t, &[0, 1], 1);
    report("import, a link to party 1 that hides its bytes", &hidden, "bytes refused, Malformed");
    let (moved, kept) =
        rayon::join(|| play(Move::keeping_t, &[0, 1]), || play(|_| Move(vec![0; 1280], vec![0; 1536]), &[]));
    let held = "releases 62, refused by the true test 52, valid signatures 62, bounds on c s1 7, on c s2 14, false 0";
    report("import, moved by (x, -A x) under new digests", &moved, held);
    let held =
        "releases 52, refused by the true test 0, valid signatures 52, bounds on c s1 0, on c s2 0, false 0";
    report("import, not moved", &kept, held);
    let alone = play(Move::keeping_t, &[0]);
    report("import, an authentic link to party 1", &alone, "import refused, Some(Mac) and Some(Key)");
    let off = play(|pk| Move(Move::keeping_t(pk).0, vec![0; 1536]), &[0, 1]);
    report("import, moved by (x, 0) under new digests", &off, "import refused, Some(Key) and Some(Key)");
}

/// E1 can change the stored share of E2 bit by bit and cannot read it. It knows the bytes of piece C, the last before
/// the digest. No tag of the caller covers the store here, and the digest alone stops the move, since it reads piece
/// B and its key.
#[test]
fn a_piece_moved_in_a_store() {
    let seeds = Seeds::Fixed("attacks-nunatak/moved/store");
    let mut shares = group::generated(seeds);
    let (by, (s1, s2)) = (Move::keeping_t(shares[0].pk()), judge::truth(&shares));
    let three = |v: &[u32]| v.iter().flat_map(|x| x.to_le_bytes()[..3].to_vec()).collect::<Vec<u8>>();
    let old = [&shares[0].s1()[2][..], &shares[0].s2()[2]].concat();
    let new = plus(&old, &[&by.0[..], &by.1].concat());
    let mut stored = shares[1].encode().unwrap().to_vec();
    let at = stored.len() - 32 - 3 * 2816;
    (three(&old).iter().zip(three(&new)).enumerate()).for_each(|(i, (a, b))| stored[at + i] ^= a ^ b);
    let own = shares[0].fields();
    (own.s1[2], own.s2[2]) = (new[..1280].to_vec(), new[1280..].to_vec());
    let outcome = match Share::decode(&stored) {
        Some(loaded) => releases(&shares[0], loaded.share(), &shares[2], &by, &[s2, s1].concat(), seeds),
        None => "the load refuses".into(),
    };
    report("store", &outcome, "the load refuses");
}

/// E1 gets the same rounding, masked w1 and tags, and E2 sends the same messages 2 and 4.
#[test]
fn the_ideal_batch_gives_what_the_real_one_gives() {
    let seeds = Seeds::Fixed("attacks-nunatak/moved/ideal");
    let shares = group::generated(seeds);
    let (mut e1, mut e2, dealer) =
        (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
    let plan = Plan { roles: ROLES, fresh: 16, old: Vec::new(), attempts: (0..16).collect() };
    let real = e1.batch_as_first(&mut e2, &dealer, &plan, &[0; 32]).unwrap();
    let (trusted, key) = (Insider::new(&shares[2]), ideal::second_key(&Insider::new(&shares[1])));
    let (mut ideal, mut releases) = (Ideal::new(&trusted, e1.pair[2], real.sid), 0);
    for t in 0..16 {
        let nonce = ideal.nonce(&real.nonce(t));
        assert_eq!(nonce.rounding, e1.rounding(&real.nonce(t)));
        let (held, message) = (ideal.attempt(&nonce).2, formatted(b"m"));
        let (mut a, mut approval) =
            (e1.attempt(&real, t, &message), e2.party.approve(ROLES, b"", b"m").unwrap());
        let mut reply = |begins, item| {
            frame::read(&e2.party.cosign(&mut approval, &frame::write(begins, &[item])).unwrap())
                .remove(0)
                .message
        };
        let m1 = a.start();
        let (state, m2) = online::answer(&key, &ideal.second, Box::new(held), &message, &m1).unwrap();
        assert_eq!(reply(true, Item::start(real.sid, t, m1)), m2);
        let at = a.challenged(&m2);
        let m3 = a.open(&at.psi[0], &at.psi2[0], &at.tag);
        let (pass, m4) = online::test(&key, &ideal.second, state, &m3).unwrap();
        assert_eq!(reply(false, Item::at(Kind::Open, 0, m3)), m4);
        releases += usize::from(pass);
    }
    assert!(releases > 0 && ideal.first.masked == real.masked && ideal.first.tags == real.tags);
}

/// The releases of ideal batches of 64 attempts, and their bounds. If choosy, E1 runs 1,600 batches and opens only where
/// the true sum psi' lies near a0 modulo q at some place, and else it runs 100.
fn ideal_step(parties: &[Insider; 3], by: &Move, step: u64, choosy: bool) -> (usize, Vec<Bound>) {
    let wanted = |a: &Attempt, at: &Challenged, low: &[u32]| {
        let near =
            |(&x, a0): (&u32, i64)| (i64::from(x) + 64 - a0 + 16 * REACH).rem_euclid(Q.into()) <= 32 * REACH;
        let starts = bounds::starts(&a.pieces[0].xi2, &a.pieces[1].xi2, 14);
        !choosy || plus(low, &scaled(&times(&at.c, &by.1), 16)).iter().zip(starts).any(near)
    };
    let batch = |b: u64| {
        let mut shown = Vec::new();
        let sid = fixed("attacks-nunatak/moved/sid", 1600 * step + b);
        ideal::run(parties, sid, 64, wanted, |a, at, r, _| shown.push(by.read(&parties[0], a, at, r).bounds));
        shown
    };
    let shown: Vec<Vec<Bound>> =
        (0..if choosy { 1600 } else { 100 }).into_par_iter().flat_map(batch).collect();
    (shown.len(), shown.into_iter().flatten().collect())
}

/// Batches are ideal, E2 is the crate's steps 2 and 4 with no Party, each release stands for one approval, and the
/// pieces of a generated key are moved in memory. The key comes from the bounds on c s2 and from t. About seven
/// minutes on four cores in the release profile; results/moved.txt holds a run. The solver starts at the sixth step
/// and computes in floating point, so the last step can differ between machines. In the control nothing is moved.
#[test]
#[ignore]
fn the_key_from_releases_on_moved_pieces() {
    let mut shares = group::generated(Seeds::Fixed("attacks-nunatak/moved/key"));
    let (releases, found) = ideal_step(
        &[0, 1, 2].map(|i| Insider::new(&shares[i])),
        &Move(vec![0; 1280], vec![0; 1536]),
        99,
        false,
    );
    report("not moved", &format!("releases {releases}, bounds {}", found.len()), "releases 982, bounds 0");
    let (by, (s1, s2)) = (Move::keeping_t(shares[0].pk()), judge::truth(&shares));
    for signer in &mut shares[..2] {
        let held = signer.fields();
        (held.s1[2], held.s2[2]) = (plus(&held.s1[2], &by.0), plus(&held.s2[2], &by.1));
    }
    let parties = [0, 1, 2].map(|i| Insider::new(&shares[i]));
    let (mut steps, mut releases, mut found, mut solved) = (0, 0, Vec::new(), vec![None; 6]);
    while solved.iter().flatten().count() < 5 && steps < 16 {
        let (count, shown) = ideal_step(&parties, &by, steps, true);
        (steps, releases) = (steps + 1, releases + count);
        found.extend(shown);
        solved.par_iter_mut().enumerate().filter(|(_, s)| s.is_none() && steps > 5).for_each(|(p, s)| {
            *s = bounds::polynomial(&found.iter().filter(|b| b.place / 256 == p).collect::<Vec<&Bound>>());
        });
        let done = if steps > 5 { solved.iter().flatten().count().to_string() } else { "not tried".into() };
        let bounds = found.iter().filter(|b| b.place < 1536).count();
        println!(
            "attempts {}, releases {releases}, bounds on c s2 {bounds}, polynomials {done}",
            102_400 * steps
        );
    }
    let key = [s2, s1].concat();
    println!(
        "bounds on c s1 and c s2 {}, false {}",
        found.len(),
        found.iter().filter(|b| !b.holds(&key)).count()
    );
    assert!(found.iter().all(|b| b.holds(&key)));
    let guess: Vec<u32> = solved.into_iter().flat_map(|s| s.unwrap_or(vec![0; 256])).collect();
    let s1 = s1_from_s2(&parties[0].public.a, &parties[0].t, &guess);
    report("moved", judge::key(&parties[0].pk, s1.as_deref()), "key");
}
