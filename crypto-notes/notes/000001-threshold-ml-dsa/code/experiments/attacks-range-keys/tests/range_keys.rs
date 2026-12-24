//! Range keys. The coordinator lies unless a play says otherwise, and the last parties are corrupt where it says so.
#[path = "../../../range-keys/tests/common/mod.rs"]
mod common;

use attacks_range_keys::{forges, report, verdict};
use common::{Committee, Made, committee, evil, keygen, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add_assign, lifted, multiply, sub_assign};
use mldsa::{Poly, Set};
use nilas::list::Basis;
use nilas::vector::{Q_BITS, VecK, image, put_polys};
use range_keys::coordinator::{Attempt, Opened, Outcome, relay};
use range_keys::judge::Complaint;
use range_keys::keygen::{hello, public_key, shown_len};
use range_keys::shape::{DEGREE_TESTS, EK_LEN, KEY_BODY_LEN, LOT, SEAL_LEN, SEED, SEED_LEN};
use range_keys::signer::Signer;
use range_keys::wire::get_values;
use range_keys::{Abort, Identity, Shape, card, deal, decode, label, lot};
use resets::algebra::{from_responses, from_signatures, inverse, minus};
use std::cell::RefCell;
use std::rc::Rc;

const SHAPE: Shape = Shape { nonces: 6, spare_nonces: 2, spare_keys: 15 };
type Strings = Vec<Vec<u8>>;
type Replies = Vec<Result<Vec<u8>, Abort>>;

fn made(c: &Committee) -> Made {
    keygen(&mut Meter::new(c.group.n()), c, SHAPE, 0).unwrap()
}

/// One request to each listed signer. The others give no reply.
fn ask(
    signers: &mut [Option<Signer>],
    who: &[usize],
    call: impl Fn(usize, &mut Signer) -> Result<Vec<u8>, Abort>,
) -> Replies {
    let one = |(i, p): (usize, &mut Option<Signer>)| {
        if who.contains(&i) { call(i, p.as_mut().unwrap()) } else { Ok(Vec::new()) }
    };
    signers.iter_mut().enumerate().map(one).collect()
}

fn sent(replies: &Replies) -> Strings {
    replies.iter().map(|r| r.clone().unwrap_or_default()).collect()
}

/// What the first listed party did.
fn word(replies: &Replies, who: &[usize]) -> String {
    match &replies[who[0]] {
        Ok(_) => "reply".into(),
        Err(why) => format!("refused at {why:?}"),
    }
}

/// The vector at zero, from the first f + 1 replies.
fn at_zero(f: usize, replies: &Replies) -> Option<[Poly; 5]> {
    let (replies, mut points, mut rows) = (sent(replies), Vec::new(), Vec::new());
    for (i, reply) in replies.iter().enumerate().filter(|x| !x.1.is_empty()) {
        points.push(i as u32 + 1);
        rows.push(get_values(reply, 1280).unwrap());
    }
    let values = (points.len() > f).then(|| decode::at_zero(&points, &rows, f + 1))?;
    Some(std::array::from_fn(|i| values[256 * i..256 * (i + 1)].try_into().unwrap()))
}

/// Rounds 1 and 2 at index v on the listed signers, whose applications approve this message.
fn open(c: &Committee, m: &mut Made, who: &[usize], v: usize, message: &[u8]) -> (Attempt, Replies) {
    let (g, head) = (&c.group, (v as u32).to_le_bytes());
    let (at, request) = m.key.request(g, v, b"", message).unwrap();
    let tags = relay(g, &sent(&ask(&mut m.signers, who, |_, p| p.echo(g, &request, v, b"", message))));
    (at, ask(&mut m.signers, who, |i, p| p.open(g, &[&head[..], &tags[i]].concat())))
}

/// Round 3 at index v, with a share wanted.
fn answer(c: &Committee, m: &mut Made, who: &[usize], v: usize, openings: &[u8]) -> Replies {
    let request = [&(v as u32).to_le_bytes()[..], &[1], openings].concat();
    ask(&mut m.signers, who, |_, p| p.answer(&c.group, &request))
}

fn signature(c: &Committee, m: &Made, at: &Attempt, replies: &Replies) -> Option<Vec<u8>> {
    match m.key.combine(&c.group, at, &sent(replies), &[4; 64]) {
        Ok(Outcome::Signed(signature, _)) => Some(signature),
        _ => None,
    }
}

/// The judge: the card passes, and s1 signs under its key.
fn forged(c: &Committee, m: &Made, s1: Option<[Poly; 5]>) -> &'static str {
    verdict(s1.is_some_and(|s1| forges(&card::check(&c.group, &m.card).unwrap().pk, &s1)))
}

/// f parties are corrupt, and echo two messages at one index. Each honest party runs once and approves one of them.
fn two_messages(n: usize) -> String {
    let c = committee(n, Seeds::Fixed("holds"));
    let (f, mut m) = (c.group.f(), made(&c));
    // A second run on the same seeds gives the corrupt parties a second state. Its other states are dropped.
    let mut again: Vec<_> = made(&c).signers.split_off(n - f);
    let cut = (n - f).div_ceil(2);
    let sides: [Vec<usize>; 2] = [(0..cut).chain(n - f..n).collect(), (cut..n).collect()];
    let (mut held, mut s1) = ([0; 2], None);
    for v in 0..SHAPE.nonces {
        let mut signed = Vec::new();
        for (b, message) in [b"one", b"two"].into_iter().enumerate() {
            let (mut at, shares) = open(&c, &mut m, &sides[b], v, message);
            held[b] = sides[b].iter().filter(|&&i| i < n - f && shares[i].is_ok()).count();
            if let Ok(openings) = m.key.open(&c.group, &mut at, &sent(&shares), &[3; 64]) {
                let replies = answer(&c, &mut m, &sides[b], v, &openings);
                signed.extend(signature(&c, &m, &at, &replies));
            }
            m.signers[n - f..].swap_with_slice(&mut again);
        }
        if signed.len() == 2 {
            s1 = from_signatures(&signed[0], &signed[1]);
            break;
        }
    }
    format!("honest holders {} and {}, {}", held[0], held[1], forged(&c, &m, s1))
}

#[test]
fn two_messages_at_one_index() {
    for (n, first) in [(4, 2), (5, 0), (6, 0), (7, 3), (8, 0), (9, 0)] {
        let built = format!("honest holders {first} and 0, no forgery");
        report(&format!("two messages at one index, {n} parties"), &two_messages(n), &built);
    }
}

/// What dealer 1 does with a request of round 3 that shows the joins of all other parties.
fn all_flagged(c: &Committee) -> String {
    let mut request = vec![1; 4];
    for l in 2..5 {
        let reply = evil::join(c, SHAPE, l - 1).1;
        let mut digests: Vec<_> = reply.chunks(EK_LEN).take(3).map(label::key).collect();
        digests.insert(l - 1, [0; 64]);
        request.extend([&digests.concat(), &reply[..EK_LEN], &reply[3 * EK_LEN..]].concat());
    }
    let dealt = evil::join(c, SHAPE, 0).0.deal(&c.group, &request, &[1; 64], &[2; 32], &[0; 32]);
    word(&vec![dealt.map(|x| x.1)], &[0])
}

/// No party is corrupt, and all approve one message. The coordinator knows a build that turns the first sign of the
/// challenge, and reads the response from parties 1 and 2 and again from parties 3 and 4.
#[test]
fn two_builds() {
    let c = committee(4, Seeds::Fixed("builds"));
    report("two builds, a dealer is shown all joins", &all_flagged(&c), "reply");
    let Ok(mut m) = keygen(&mut Meter::new(4), &c, SHAPE, 0) else {
        return report("two builds, one index", "no key is made", "no forgery");
    };
    let (mut at, shares) = open(&c, &mut m, &[0, 1, 2, 3], 0, b"one");
    let openings = m.key.open(&c.group, &mut at, &sent(&shares), &[3; 64]).unwrap();
    let (low, high) = (answer(&c, &mut m, &[0, 1], 0, &openings), answer(&c, &mut m, &[2, 3], 0, &openings));
    let challenge = mldsa::sample::challenge(Set::MlDsa65, &signature(&c, &m, &at, &low).unwrap());
    let mut other = challenge;
    let first = other.iter().position(|&x| x != 0).unwrap();
    other[first] = mldsa::Q - other[first];
    let by = inverse(&minus(&challenge, &other)).unwrap();
    let (z, z2) = (at_zero(1, &low).unwrap(), at_zero(1, &high).unwrap());
    let s1 = std::array::from_fn(|i| multiply(&minus(&z[i], &z2[i]), &by));
    report("two builds, one index", forged(&c, &m, Some(s1)), "no forgery");
}

/// All four parties hold the request at index 0. It gives the openings, and challenge and response from parties 3, 4.
fn held(c: &Committee, m: &mut Made) -> (Vec<u8>, Poly, [Poly; 5]) {
    let (mut at, shares) = open(c, m, &[0, 1, 2, 3], 0, b"one");
    let openings = m.key.open(&c.group, &mut at, &sent(&shares), &[3; 64]).unwrap();
    let replies = answer(c, m, &[2, 3], 0, &openings);
    let challenge = mldsa::sample::challenge(Set::MlDsa65, &signature(c, m, &at, &replies).unwrap());
    (openings, challenge, at_zero(1, &replies).unwrap())
}

/// No party is corrupt. Parties 1 and 2 get false openings twice.
#[test]
fn bare_share() {
    let c = committee(4, Seeds::Fixed("bare"));
    let mut m = made(&c);
    let (_, challenge, z) = held(&c, &mut m);
    let first = answer(&c, &mut m, &[0, 1], 0, &[0; 2 * SEED_LEN]);
    let second = answer(&c, &mut m, &[0, 1], 0, &[0; 2 * SEED_LEN]);
    let s1 = at_zero(1, &second).and_then(|y| from_responses(&z, &challenge, &y, &[0; 256]));
    let outcome = format!("{}, then {}, {}", word(&first, &[0]), word(&second, &[0]), forged(&c, &m, s1));
    report("false openings twice", &outcome, "refused at Opening, then refused at Opening, no forgery");
}

/// No party is corrupt. Parties 1 and 2 get round 3 only after their hosts have closed the attempt.
#[test]
fn erased_share() {
    let c = committee(4, Seeds::Fixed("erased"));
    let mut m = made(&c);
    let (openings, challenge, z) = held(&c, &mut m);
    m.signers[..2].iter_mut().flatten().for_each(|p| p.forget(0));
    let late = answer(&c, &mut m, &[0, 1], 0, &openings);
    let s1 = at_zero(1, &late).and_then(|z| from_responses(&z, &challenge, &[[0; 256]; 5], &[0; 256]));
    let sent = if at_zero(1, &late) == Some(z) { "the response" } else { "another vector" };
    let outcome = format!("{sent}, {}", forged(&c, &m, s1));
    report("round 3 after the attempt is over", &outcome, "the response, no forgery");
}

/// The dealers among parties 1 to 3 whom the judge convicts on complaints in the name of party 4. A complaint names
/// these lives and the seed for its dealer, and cuts the other fields from joins and dealings.
fn convicted(
    c: &Committee,
    lives: &[u8],
    joins: &Strings,
    dealings: &Strings,
    seeds: [[u8; 64]; 3],
) -> String {
    let (g, head) = (&c.group, c.group.header_len());
    let complaint = |i: usize| {
        let mut keys: Vec<_> = joins[i - 1].chunks(EK_LEN).take(3).map(label::key).collect();
        keys.insert(i - 1, [0; 64]);
        let dealing = &dealings[i - 1];
        Complaint {
            shape: SHAPE,
            terms: terms(),
            lives: lives.to_vec(),
            dealer: i,
            sender: 4,
            keys: keys.concat(),
            signature: joins[i - 1][3 * EK_LEN..].to_vec(),
            header: dealing[..head].to_vec(),
            seal: dealing[head..head + SEAL_LEN].to_vec(),
            parcel: dealing[dealing.len() - deal::parcel_len(g, &SHAPE, i, 4)..].to_vec(),
            seed: seeds[i - 1],
        }
    };
    format!("convicted {:?}", (1..4).filter(|&i| complaint(i).convicts(g)).collect::<Vec<_>>())
}

/// The seeds of the keys that party 4 joined with.
fn joined_seeds(c: &Committee) -> [[u8; 64]; 3] {
    let (seed, lasting) = (c.seeds.get("join", 3, 0), c.seeds.get("lasting", 3, 0));
    [1, 2, 3].map(|i| label::kem_seed(&seed, &lasting, &evil::sid(c, SHAPE, &evil::lives(c)), 4, i))
}

/// No party is corrupt. After an honest dealing the coordinator complains to the judge of the crate in the name of
/// party 4, and shows the seed of another key. The judge reads no join of the sender, so this key needs no signature.
/// In the first control party 4 is corrupt and shows its true seeds. In the second dealer 2 cheats it as well, beyond
/// f, which shows that the judge can convict.
#[test]
fn second_kem_key() {
    let c = committee(4, Seeds::Fixed("second"));
    let (g, lives) = (&c.group, evil::lives(&c));
    let joins: Strings = (0..4).map(|i| evil::join(&c, SHAPE, i).1).collect();
    let (opened, invites) = Opened::new(g, SHAPE, &terms(), &lives, &joins).unwrap();
    let deal = |i: usize| {
        let (seed, lasting) = (c.seeds.get("deal", i, 0), c.seeds.get("lasting", i, 0));
        evil::join(&c, SHAPE, i).0.deal(g, &invites[i], &seed, &lasting, &[0; 32]).unwrap()
    };
    let (states, mut dealings): (Vec<_>, Strings) = (0..4).map(deal).unzip();
    let shown = opened.check(g, dealings.clone()).ok().unwrap().1;
    let verdicts: Strings = states.into_iter().zip(&shown).map(|(p, m)| p.check(g, m).unwrap().1).collect();
    assert_eq!(verdicts, vec![vec![0; 4]; 4]);

    let play = |dealings: &Strings, seeds| convicted(&c, &lives, &joins, dealings, seeds);
    let first = joined_seeds(&c);
    report("the seed of another key", &play(&dealings, [[9; 64]; 3]), "convicted []");
    report("the true seeds", &play(&dealings, first), "convicted []");
    dealings[1] = evil::deal(&c, SHAPE, 2, &invites[1], 1, |_| (), 4);
    report("the true seeds, and dealer 2 cheats", &play(&dealings, first), "convicted [2]");
}

/// No party is corrupt. After round 2 the coordinator writes a false dealing in the name of each of the parties 1 to 3,
/// under a KEM key of its own for party 4, seals it under a one-time key and complains of it. The moves on reads lie
/// outside the model: a seed of Hello beside the lasting secret gives the one-time key of a party.
#[test]
fn false_headers() {
    let c = committee(4, Seeds::Fixed("headers"));
    let lives = evil::lives(&c);
    let joins: Strings = (0..4).map(|i| evil::join(&c, SHAPE, i).1).collect();
    let mut requests = evil::invites(&c, SHAPE, None);
    for (request, key) in requests.iter_mut().zip(joins[3].chunks(EK_LEN).take(3)) {
        let at = request.windows(EK_LEN).position(|x| x == key).unwrap();
        request[at..at + EK_LEN].copy_from_slice(&kem::public_key(kem::Set::MlKem1024, &[9; 64]));
    }
    let play = |lives: &[u8], joins: &Strings, once: &dyn Fn(usize) -> Identity| {
        let sid = evil::sid(&c, SHAPE, lives);
        let write = |i: usize| evil::deal_as(&c, SHAPE, sid, &once(i), i, &requests[i - 1], 1, |_| (), 4);
        convicted(&c, lives, joins, &(1..4).map(write).collect(), [[9; 64]; 3])
    };
    let new = |_| Identity::from_seed(Set::MlDsa87, &[7; 32]).unwrap();
    let life = label::key(new(0).public_key());
    let planted = [&life[..], &life, &life, &lives[192..]].concat();
    report("a new key, listed as their life", &play(&planted, &joins, &new), "convicted []");
    report("a new key, on the true lives", &play(&lives, &joins, &new), "convicted []");

    let read = |i: usize, lasting: [u8; 32]| {
        let seed = label::once_seed(&c.seeds.get("hello", i - 1, 0), &lasting, &c.group.list().hash, i as u8);
        Identity::from_seed(Set::MlDsa87, &seed.try_into().unwrap()).unwrap()
    };
    let both = |i: usize| read(i, c.seeds.get("lasting", i - 1, 0));
    let unsigned: Strings = joins.iter().map(|join| vec![0; join.len()]).collect();
    report("seeds and lasting secrets, read", &play(&lives, &joins, &both), "convicted [1, 2, 3]");
    report("the same with no joins", &play(&lives, &unsigned, &both), "convicted []");
    report("the seeds alone, read", &play(&lives, &joins, &|i| read(i, [0; 32])), "convicted []");
}

/// No party is corrupt, and no message is signed. The coordinator knows the seeds of Deal, and takes zeros for the
/// lasting secrets.
#[test]
fn known_source() {
    let c = committee(4, Seeds::Fixed("known"));
    let (g, mut meter, seen) = (&c.group, Meter::new(4), Rc::new(RefCell::new(Vec::new())));
    let log = seen.clone();
    meter.tamper(move |hop, message| {
        log.borrow_mut().push(((hop.step, hop.party, hop.from_party), message.clone()));
        Some(message)
    });
    let m = keygen(&mut meter, &c, SHAPE, 0).unwrap();
    let message = |step, i, reply| seen.borrow().iter().find(|x| x.0 == (step, i, reply)).unwrap().1.clone();
    let sid = evil::sid(&c, SHAPE, &message(1, 0, false));
    let (counted, plan) = (message(4, 0, false), message(6, 0, false));
    let header = |&i: &u8| label::header(&sid, i, &message(2, i as usize - 1, true)[..g.header_len()]);
    let headers: Vec<u8> = counted[32..].iter().flat_map(header).collect();
    let digest = label::deal(&sid, &counted[..32].try_into().unwrap(), &counted[32..], &headers);
    let mut s1 = [[0; 256]; 5];
    for &i in &plan[KEY_BODY_LEN..][..g.f() + 1] {
        let (seed, request) = (c.seeds.get("deal", i as usize - 1, 0), message(2, i as usize - 1, false));
        let count = SEED * SHAPE.lots(g) + DEGREE_TESTS;
        let fresh = label::dealer(&seed, &[0; 32], &sid, i, &request, 4, count).1;
        let values = deal::form_lots(g, &SHAPE, &sid, i, &fresh).values;
        let at = LOT * lot::sort(g, &SHAPE, &digest, i).key + 2 * SEED;
        (0..5).for_each(|k| add_assign(&mut s1[k], &values[at + 256 * k..][..256].try_into().unwrap()));
    }
    report("a known source", forged(&c, &m, Some(s1)), "no forgery");
}

/// One session of four honest parties. The coordinator opens the key with three of them, and shows party l a plan
/// whose sum leads to t. It forms the tags for l from the seed of its Join and this guess of its lasting secret.
fn led_to_vouch(c: &Committee, number: u64, l: usize, guess: &[u8; 32], t: &VecK) -> Result<Vec<u8>, Abort> {
    let (g, s) = (&c.group, c.seeds);
    let lasting = |i: usize| s.get::<32>("lasting", i, 0);
    let greet = |i: usize| hello(g, i + 1, &s.get("hello", i, number), &lasting(i)).unwrap();
    let (states, lives): (Vec<_>, Strings) = (0..4).map(greet).unzip();
    let (lives, states) = (lives.concat(), states.into_iter().enumerate());
    let join = |(i, p): (usize, range_keys::keygen::Greeted)| {
        let seed = s.get("join", i, number);
        p.join(g, &c.identities[i], SHAPE, &terms(), &lives, &seed, &lasting(i), &[0; 32]).unwrap()
    };
    let (states, joins): (Vec<_>, Strings) = states.map(join).unzip();
    let (opened, invites) = Opened::new(g, SHAPE, &terms(), &lives, &joins).unwrap();
    let deal = |(i, p): (usize, range_keys::keygen::Joined)| {
        p.deal(g, &invites[i], &s.get("deal", i, number), &lasting(i), &[0; 32]).unwrap()
    };
    let (states, dealings): (Vec<_>, Strings) = states.into_iter().enumerate().map(deal).unzip();
    let (checking, shown) = opened.check(g, dealings.clone()).ok().unwrap();
    let (states, verdicts): (Vec<_>, Strings) =
        states.into_iter().zip(&shown).map(|(p, m)| p.check(g, m).unwrap()).unzip();
    let (counted, request) = checking.count(g, &verdicts, &[], &[0; 32]).ok().unwrap();
    let (states, echoes): (Vec<_>, Strings) =
        states.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let (mut states, spares): (Vec<_>, Strings) =
        states.into_iter().zip(relay(g, &echoes)).map(|(p, tags)| p.spares(g, &tags).unwrap()).unzip();
    let (planned, mut plan) = counted.plan(g, &spares, &[1; 64]).ok().unwrap();
    let late = states.remove(l - 1);
    let (states, mut echoes): (Vec<_>, Strings) =
        states.into_iter().map(|p| p.echo(g, &plan).unwrap()).unzip();
    echoes.insert(l - 1, Vec::new());
    let mut tags = relay(g, &echoes);
    tags.remove(l - 1);
    let mut shares: Strings = states.into_iter().zip(tags).map(|(p, m)| p.open(g, &m).unwrap().1).collect();
    shares.insert(l - 1, Vec::new());
    let openings = planned.open(g, &shares, &[2; 64]).ok().unwrap().1;

    let sid = evil::sid(c, SHAPE, &lives);
    let header = |&i: &u8| label::header(&sid, i, &dealings[i as usize - 1][..g.header_len()]);
    let headers: Vec<u8> = request[32..].iter().flat_map(header).collect();
    let digest = label::deal(&sid, &[0; 32], &request[32..], &headers);
    let makers = plan[KEY_BODY_LEN..][..2].to_vec();
    let lots: Vec<usize> = makers.iter().map(|&i| lot::sort(g, &SHAPE, &digest, i).key).collect();
    let at = |a: usize| g.header_len() + SEAL_LEN + 64 * a;
    let commitment = |(&i, &a): (&u8, &usize)| dealings[i as usize - 1][at(a)..][..64].to_vec();
    let digests: Vec<u8> = makers.iter().zip(&lots).flat_map(commitment).collect();
    let less_pads = lot::open_key(&sid, &makers, &lots, &digests, &openings, &[[0; 256]; 6]).unwrap();
    let (mut sum, mut front) = (*t, Vec::new());
    (0..6).for_each(|k| sub_assign(&mut sum[k], &less_pads[k]));
    put_polys(&mut front, &sum, 6, Q_BITS);
    plan[..KEY_BODY_LEN].copy_from_slice(&front);

    let (mut tags, mut end) = (Vec::new(), 4);
    for i in 1..5 {
        if i == l {
            tags.extend([0; 32]);
            continue;
        }
        end += shown_len(g, &SHAPE, i, l);
        let parcel = &shown[l - 1][end - deal::parcel_len(g, &SHAPE, i, l)..end];
        let seed = label::kem_seed(&s.get("join", l - 1, number), guess, &sid, l as u8, i as u8);
        let key = label::tag_key(&sid, i as u8, l as u8, &deal::secret_of(&seed, parcel));
        tags.extend(label::tag(&key, i as u8, l as u8, &label::plan(&digest, &plan)));
    }
    let late = late.echo(g, &plan)?.0.open(g, &tags)?.0;
    Ok(late.vouch(g, &c.identities[l - 1], &openings, &[0; 32])?.1)
}

/// Outside the model: the lasting secret of party 1 is read beside its seed of Join in one session, and that of
/// party 2 in another. In the control the second lasting secret stays hidden.
#[test]
fn reads_at_join_in_two_sessions() {
    let c = committee(4, Seeds::Fixed("join"));
    let bytes: [u8; 1280] = resets::source("plant", 0, 0);
    let own: [[i32; 256]; 5] =
        std::array::from_fn(|k| std::array::from_fn(|j| bytes[256 * k + j] as i32 % 9 - 4));
    let t = image(&Basis::under(&label::RHO, &common::DOMAIN).a, &own, &[[0; 256]; 6]);
    let play = |second: [u8; 32]| {
        let first = led_to_vouch(&c, 0, 1, &c.seeds.get("lasting", 0, 0), &t).unwrap();
        match led_to_vouch(&c, 1, 2, &second, &t) {
            Err(why) => format!("one vouch, then refused at {why:?}"),
            Ok(second) => {
                let head = card::statement(&c.group, &public_key(&c.group, &t), &terms())[64..].to_vec();
                let pk = card::check(&c.group, &[head, vec![1, 2], first, second].concat()).unwrap().pk;
                format!("a card of two vouches, {}", verdict(forges(&pk, &own.map(|p| lifted(&p)))))
            }
        }
    };
    report(
        "reads at Join in two sessions",
        &play(c.seeds.get("lasting", 1, 0)),
        "a card of two vouches, forgery",
    );
    report("the same with one read", &play([0; 32]), "one vouch, then refused at Quorum");
}
