//! Rime at 2 of 3: replies that come twice or late, an approval for another key, and a false key for a repair.
//!
//! The variant arguments-rime-frames drops the test by which the coordinator of the open form reads the frame of a
//! reply, and arguments-rime-approval the test of the approved key's name in `Signer`. No call tests where a host
//! finds this name or the key of a new device, and the README gives both duties to the caller. All steps are those of
//! the crate.
use attacks_general::report;
use harness::seed::fixed;
use harness::stock;
use rime::{
    Abort, Digest, Form, Group, Key, KeyGen, Next, OpenCoordinator, OpenSigner, Relay, Session, Signer, Suite,
};

const SEEDS: [Key; 3] = [[1; 32], [2; 32], [3; 32]];

fn description(suite: Suite) -> Vec<u8> {
    rime::describe(suite, false, 2, b"arguments", &SEEDS.map(|seed| rime::identity_key(&seed).unwrap()))
}

/// The recovery data of a run of key generation, if it ends with a key.
fn generated(d: &[u8], fresh: u8) -> Option<Vec<u8>> {
    let mut relay = Relay::new(d).unwrap();
    let start = |(i, seed)| KeyGen::start_at(i as u16 + 1, seed, d, &[fresh; 32]).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = SEEDS.iter().enumerate().map(start).unzip();
    while !runs.is_empty() {
        let replies = relay.round(&std::mem::take(&mut sent)).unwrap();
        for (run, reply) in std::mem::take(&mut runs).into_iter().zip(replies) {
            match run.reply(&reply).ok()? {
                Next::Round(run, message) => {
                    runs.push(*run);
                    sent.push(message);
                }
                Next::Certified(message) => sent.push(message),
            }
        }
    }
    relay.finish(&sent).ok()
}

fn key(d: &[u8], from: u8) -> Vec<u8> {
    (from..from + 20).find_map(|fresh| generated(d, fresh)).unwrap()
}

/// The link from party 2 to the coordinator. It keeps what it has carried, and one time it brings old bytes ahead of
/// the reply that is due: at this step of the second session, the reply that lies this many places back.
struct Link {
    carried: Vec<Vec<u8>>,
    old: Option<(usize, usize)>,
}

impl Link {
    /// The host of the coordinator takes for party 2 the first bytes that pass the call `answers`.
    fn taken(&mut self, co: &OpenCoordinator, g: &Group, replies: [Vec<u8>; 2]) -> Vec<Vec<u8>> {
        let [first, second] = replies;
        let (at, mut came) = (self.carried.len(), vec![second.clone()]);
        if let Some((step, back)) = self.old.filter(|old| 3 + old.0 == at) {
            came.insert(0, self.carried[3 + step - back].clone());
        }
        self.carried.push(second);
        vec![first, came.into_iter().find(|bytes| co.answers(g, 2, bytes)).unwrap_or_default()]
    }
}

/// Two sessions of the honest parties 1 and 2 under an honest coordinator. It gives the party that is convicted.
fn convicted(x: &[OpenSigner; 2], g: &Group, old: Option<(usize, usize)>) -> Option<u16> {
    let mut co = OpenCoordinator::new(g, &[1, 2, 3]).unwrap();
    let mut link = Link { carried: Vec::new(), old };
    let q = co.offer(g, &[fixed("name", 1), fixed("name", 2)]).unwrap();
    let [(mut o1, h1), (mut o2, h2)] = [0, 1].map(|i| x[i].offer(&q[i], &fixed("offer", i as u64)).unwrap());
    let mut handles = vec![h1, h2];
    for n in 0..2 {
        let session = || {
            let q = co.begin(g, &handles, &[fixed("salt", 2 * n), fixed("salt", 2 * n + 1)])?;
            let (c1, next1, v1) = x[0].commit(o1, &q[0], &fixed("next", 2 * n)).unwrap();
            let (c2, next2, v2) = x[1].commit(o2, &q[1], &fixed("next", 2 * n + 1)).unwrap();
            co.committed(g, &link.taken(&co, g, [v1, v2]))?;
            let q = co.reveal(g, b"", b"approved", &fixed("audits", n))?;
            let reveal = |p: &OpenSigner, c, q| p.reveal(p.read_reveal(c, q)?, g.gid(), 3, b"", b"approved");
            let ((r1, v1), (r2, v2)) = (reveal(&x[0], c1, &q[0]).unwrap(), reveal(&x[1], c2, &q[1]).unwrap());
            let q = co.revealed(g, &link.taken(&co, g, [v1, v2]))?;
            let replies = [x[0].sign(r1, &q[0]).unwrap(), x[1].sign(r2, &q[1]).unwrap()];
            co.signed(g, &link.taken(&co, g, replies))?;
            co.offer(g, &[fixed("name", 3), fixed("name", 4)])?;
            Ok((next1, next2))
        };
        match session() {
            Ok(next) => ((o1, o2), handles) = (next, vec![Vec::new(); 2]),
            Err(Abort::Party(j)) => return Some(j),
            Err(other) => panic!("{other:?}"),
        }
    }
    None
}

#[test]
fn old_replies_reach_the_coordinator_of_the_open_form() {
    let d = description(Suite::Open65);
    let data = key(&d, 1);
    let (g, x) =
        (rime::group(&d, &data).unwrap(), [0, 1].map(|i| OpenSigner::recover(&SEEDS[i], &d, &data).unwrap()));
    let mut cases = vec![("no old reply".to_string(), None)];
    for (step, name) in ["Commit", "Reveal", "Sign"].into_iter().enumerate() {
        cases.push((format!("the reply before comes again at {name}"), Some((step, 1))));
        cases.push((format!("a reply of the session before comes at {name}"), Some((step, 3))));
    }
    for (name, old) in cases {
        let named = convicted(&x, &g, old);
        let figures = named.map_or("both sessions end, and nobody is named".into(), |j| {
            format!("honest party {j} is convicted")
        });
        report(&format!("Rime, open form, {name}"), named.is_some(), false, &figures);
    }
}

/// Sessions of the signers of places 1 and 2, in which the second passes this name with its approval. It says whether
/// stock verifiers take the signature, or why the second refuses Reveal.
fn signed(g: &Group, x: [&Signer; 2], name: &Digest) -> Result<bool, Abort> {
    for n in 0..8 {
        let [(o1, h1), (o2, h2)] = [0, 1].map(|i| x[i].offer(&fixed("offer", 2 * n + i as u64)));
        let salts = [fixed("salt", 2 * n), fixed("salt", 2 * n + 1)];
        let (mut s, q) = Session::begin(g, 3, &[h1, h2], &salts).unwrap();
        let (c1, _, v1) = x[0].commit(o1, &q[0], &fixed("next", 2 * n)).unwrap();
        let (c2, _, v2) = x[1].commit(o2, &q[1], &fixed("next", 2 * n + 1)).unwrap();
        s.committed(g, &[v1, v2]).unwrap();
        let q = s.reveal(b"", b"pay").unwrap();
        let (r1, v1) = x[0].reveal(x[0].read_reveal(c1, &q[0]).unwrap(), g.gid(), 3, b"", b"pay").unwrap();
        let (r2, v2) = x[1].reveal(x[1].read_reveal(c2, &q[1]).unwrap(), name, 3, b"", b"pay")?;
        let q = s.revealed(g, &[v1, v2]).unwrap();
        let made = if g.row().form() == Form::Masked {
            s.signed(g, &[x[0].sign(r1, &q[0]).unwrap(), x[1].sign(r2, &q[1]).unwrap()]).unwrap()
        } else {
            let ((f1, v1), (f2, v2)) = (x[0].flag(r1, &q[0]).unwrap(), x[1].flag(r2, &q[1]).unwrap());
            let Some(q) = s.flagged(g, &[v1, v2]).unwrap() else { continue };
            s.responded(g, &[x[0].respond_to(f1, &q[0]).unwrap(), x[1].respond_to(f2, &q[1]).unwrap()])
                .unwrap()
        };
        if let Some(sig) = made {
            return Ok(stock::verifies(g.public_key(), b"", b"pay", &sig));
        }
    }
    Ok(false)
}

fn told(play: &str, made: Result<bool, Abort>, due: bool, gain: &str, refused: &str) {
    let figures = match made {
        Ok(true) => format!("stock verifiers take a signature {gain}"),
        Ok(false) => "no signature".into(),
        Err(why) => format!("{refused} ({why:?})"),
    };
    report(play, made == Ok(true), due, &figures);
}

/// Two keys stand on one description, and both are in use. Party 1 and the coordinator are corrupt. The application of
/// party 2 approves a message under the second key, and the request comes under the first. The host files approvals by
/// the message alone, against section 10 of specs/rime.md, so it finds this one.
fn approved_for_another_key(from_signer: bool) {
    let d = description(Suite::Masked65);
    let (first, second) = (key(&d, 1), key(&d, 21));
    let (g, approved) = (rime::group(&d, &first).unwrap(), rime::group(&d, &second).unwrap());
    assert!(g.public_key() != approved.public_key());
    let x = [0, 1].map(|i| Signer::recover(&SEEDS[i], &d, &first).unwrap());
    let (from, name) =
        if from_signer { ("signer", x[1].group().gid()) } else { ("approval", approved.gid()) };
    let play = format!("Rime, an approval for another key, with the name from the {from}");
    let gain = "under the key for which no honest party approved";
    told(&play, signed(&g, x.each_ref(), name), from_signer, gain, "party 2 refuses Reveal");
}

#[test]
fn the_name_in_the_approval() {
    approved_for_another_key(false);
}

#[test]
fn the_name_at_the_signer() {
    approved_for_another_key(true);
}

/// Party 1 and the coordinator are corrupt. Honest party 2 asks for a repair on a new device, and they pass the request
/// on to honest party 3 with the key of a device of their own.
#[test]
fn a_false_key_for_a_repair() {
    let d = description(Suite::Seeded65);
    let data = key(&d, 1);
    let x: Vec<_> = SEEDS.iter().map(|seed| Signer::recover(seed, &d, &data).unwrap()).collect();
    let acks: Vec<_> = x.iter().map(|p| p.acknowledge(&[9; 32]).unwrap()).collect();
    let (g, confirmed) = (rime::group(&d, &data).unwrap(), rime::confirm(&d, &data, &acks).unwrap());
    let (theirs, owners) = ([7; 32], [8; 32]);
    let device = |seed| rime::repair_key_for(g.gid(), seed, &d, &confirmed, 2).unwrap();
    for (from, passed, due) in
        [("request", device(&theirs), true), ("word of the owner", device(&owners), false)]
    {
        let parcels =
            [(0, &device(&theirs)), (2, &passed)].map(|(i, ek)| x[i].repair_parcel(g.gid(), 2, ek).unwrap());
        let made = Signer::take_parcels(&theirs, &d, &data, g.gid(), 2, &parcels).map(|boxed| {
            let second = Signer::recover_repaired(&theirs, &d, &data, 2, &boxed).unwrap();
            signed(&g, [&x[0], &second], g.gid()).unwrap()
        });
        let name = format!("Rime, a repair, with the key of the new device from the {from}");
        told(&name, made, due, "that the corrupt party makes alone", "their device lacks a seed of party 2");
    }
}
