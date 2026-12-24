//! A key file on a batch of another sharing (specification, section 11, rule 2), with no layer. The key lies at 3 of 3
//! on machines 0 to 2, and holder 3 is corrupt. The hosts of holders 1 and 2 also make a key at 5 of 5 on machines 3
//! and 4, beside three cheaters, who end this run at the public key of the first committee. Both hosts then start the
//! key file of the foreign sharing, on which they hold the mark, on the batch that the coordinator names.
//! variants/file-*.toml drop the two tests of the crate that compare the share with the batch.
use attacks_moulin_majority::algebra::{put, through};
use attacks_moulin_majority::desk::{End, Session, keyed, run};
use attacks_moulin_majority::play;
use attacks_moulin_majority::world::{World, forges, life};
use moulin_core::field::{Fp, P};
use moulin_core::fips::PublicKey;
use moulin_core::pack::{read_values, write_values};
use moulin_core::secret::Secret;
use moulin_core::shamir::symbols;
use moulin_majority::committee::{Share, Shared, Task};
use moulin_majority::coordinator::{Keying, Turn};
use moulin_majority::key::SEEDS;
use moulin_majority::keygen::KeyGen;
use moulin_majority::wire::Cut;
use moulin_majority::{Step, key_file};

/// The digits of rho in base P.
fn digits(rho: &[u8]) -> Vec<Fp> {
    let mut rest = rho.to_vec();
    let mut next = || {
        let step = |carry: u128, byte: &mut u8| {
            let x = carry << 8 | *byte as u128;
            *byte = (x / P as u128) as u8;
            x % P as u128
        };
        Fp::reduce(rest.iter_mut().rev().fold(0, step) as u64)
    };
    (0..SEEDS).map(|_| next()).collect()
}

/// The entry of the cheater at point x, from those of the honest parties and from the one that the code gives it.
fn steered(round: usize, key: &PublicKey, honest: &[Vec<u8>], mut own: Vec<u8>, x: u8) -> Vec<u8> {
    let t = Vec::from_iter(key.t().iter().map(|t| Fp::from_i64(t.value().into())));
    let fitted = |zero: Vec<Fp>| {
        write_values(&through(
            &[0, 1, 2],
            &[zero, read_values(&honest[0]), read_values(&honest[1])],
            x.into(),
        ))
    };
    match round {
        25 => fitted(digits(key.matrix().rho())),
        26 => fitted(t),
        _ => {
            put(&mut own, 0, &symbols(&t, &[x], 2));
            own
        }
    }
}

/// One key generation on machines 3 to 7. In rounds 25 to 27 the cheaters read the honest messages first, and list
/// points that open rho and t of the given key. It gives the shares of the cheaters once both honest parties report.
fn impostor(w: &World, key: &PublicKey, draw: u64) -> Option<Vec<Share>> {
    let to = w.committee(5, 3..8);
    let (session, (mut desk, task)) = (Session::keygen(w, &to, 3), Keying::keygen(&to));
    let (mut honest, mut cheats, mut wire) = (Vec::new(), Vec::new(), Vec::new());
    for place in 0..2 {
        w.approve_run(3 + place);
        let (process, first) = session.start(w, place, life(draw)).ok()?;
        honest.push(process);
        wire.push(first);
    }
    for machine in 5..8 {
        let [a, b, c] = w.seeds_inside(machine, life(draw));
        let (party, first) = KeyGen::start(&to, &w.inside(machine).kem, &task, &[a, b]).ok()?;
        cheats.push((party, c));
        wire.push(first);
    }
    let (mut shares, mut unchanged) = (Vec::new(), None::<Vec<Vec<u8>>>);
    for round in 2.. {
        let (reply, done) = match desk.round(&Vec::from_iter(wire.iter().cloned().map(Some))).ok()? {
            Turn::Reply(reply) => (reply, false),
            Turn::Done(_, reply) => (reply, true),
        };
        for (p, process) in honest.iter_mut().enumerate() {
            wire[p] = process.round(&reply.to(p)).ok()?;
        }
        if done {
            break;
        }
        // After round 26 a cheater's own process reads the points that the code gave, which fit its symbols.
        let kept = unchanged.take();
        for (p, (party, seed)) in (2..).zip(&mut cheats) {
            let got =
                kept.as_ref().map_or(reply.to(p), |private| [&reply.shared()[..], &private[p]].concat());
            wire[p] = match party.round(&got, seed).ok()? {
                Step::Send(message) => message,
                Step::Done(share, message) => {
                    shares.push(share);
                    message
                }
            };
        }
        if (25..28).contains(&round) {
            let (ch, all) = (&cheats[0].0.ch, Vec::from_iter(wire.iter().cloned().map(Some)));
            let fields = ch.fields().to_vec();
            unchanged = (round == 26).then(|| Keying::relay(ch, &all).unwrap().private);
            let entries =
                Vec::from_iter((0..5).map(|p| Cut::message(&fields, p, &wire[p]).unwrap().at(0).to_vec()));
            for (p, (party, _)) in (2..).zip(&mut cheats) {
                let entry = steered(round, key, &entries, entries[p].clone(), p as u8 + 1);
                wire[p] = party.ch.send((fields.clone(), vec![Secret::new(entry)]));
            }
        }
    }
    Some(shares)
}

/// The phase on the key file of the foreign sharing, on a batch of the true one. The cheater reads its share from
/// machine 8.
fn file(w: &World, on: &Shared, foreign: &Shared) -> Result<Vec<u8>, String> {
    let session = Session::batch(w, on, 0, Task::batch(on, &[1, 2, 3], 16, 0, 0).unwrap());
    let mut ran = run(w, &session, &[life(9); 3], &mut |_, _| {});
    let End::Batch(desk) = &mut ran.end else { panic!("a batch") };
    let left = desk.left();
    let (mut online, request) =
        key_file::ask(desk, &[1, 2, 3], &left, &key_file::report(foreign, &[])).unwrap();
    let mut sent = Vec::new();
    for (i, (process, machine)) in ran.processes.iter_mut().zip([3, 4, 8]).enumerate() {
        let first = process.sign_key_file_of(w, machine, &request);
        sent.push(Some(first.map_err(|why| format!("holder {} refuses ({why:?})", i + 1))?));
    }
    loop {
        match online.round(desk, &sent).ok().unwrap() {
            Turn::Done(signatures, _) => return Ok(key_file::write(foreign, &[], &signatures[0])),
            Turn::Reply(reply) => {
                sent = (0..3).map(|i| ran.processes[i].phase(0, &reply.to(i)).ok()).collect()
            }
        }
    }
}

#[test]
fn a_file_for_a_foreign_committee() {
    let w = World::new("foreign file", 9, false);
    let (on, _) = keyed(&w, 3, 3, 0);
    [2, 5, 6, 7, 8].into_iter().for_each(|machine| w.corrupt(machine));
    let shares = (0..8).find_map(|draw| impostor(&w, &on.key, draw)).expect("a run ends");
    let foreign = w.holds(3).unwrap();
    let same = [3, 4].map(|machine| w.holds(machine).unwrap().key.bytes() == on.key.bytes());
    let s1 = through(&[3, 4, 5], &Vec::from_iter(shares.iter().map(|share| &share.mod_q[..])), 0);
    play(
        "two honest parties report a foreign sharing",
        format!("under the true public key {same:?}, with the true s1 {}", forges(on.key.bytes(), &s1)),
        "under the true public key [true, true], with the true s1 false",
    );
    w.write_disk(8, Some(Share { public: foreign.clone(), ..w.inside(2).share.unwrap() }));
    let file = file(&w, &on, &foreign);
    let erased = [0, 1].map(|machine| file.as_ref().is_ok_and(|file| w.take_key_file(machine, file)));
    let left = (0..3).filter(|&machine| w.holds(machine).is_some()).count();
    play(
        "its key file on a batch of the true sharing",
        format!(
            "{}; erased {erased:?}; true shares left {left}, at f = 1",
            file.err().unwrap_or("signed".into())
        ),
        "holder 1 refuses (Task); erased [false, false]; true shares left 3, at f = 1",
    );
}
