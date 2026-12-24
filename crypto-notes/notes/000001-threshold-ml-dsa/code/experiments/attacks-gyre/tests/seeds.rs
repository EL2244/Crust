//! Plays on seeds and identity keys that are known, read, kept or restored.
mod held;
use attacks_gyre::desk::{Side, at};
use attacks_gyre::ext::KEM_BYTES;
use attacks_gyre::hash::link_kem_seed;
use attacks_gyre::message::GIVEN;
use attacks_gyre::online::give_statement;
use attacks_gyre::outcome::{dropped, dropped_on, event};
use attacks_gyre::switch::Switch::*;
use attacks_gyre::transport::link_record;
use attacks_gyre::world::{Record, World};
use attacks_gyre::{Identity, Kind, Sharing, Task};
use held::*;
use mldsa::Xof;

const FILE: &str = "seeds";
const NEW: [usize; 4] = [4, 5, 6, 7];

/// A key at hosts 0 to 3, at 3 of 4 with f = 1, among nine hosts.
fn key(corrupt: &[usize], label: &'static str) -> (World, Record, Sharing) {
    let mut world = World::new(9, corrupt, label);
    let mut record = world.record(&[0, 1, 2, 3], 3, 1);
    let sharing = world.keygen(&mut record).unwrap();
    (world, record, sharing)
}

/// A locked batch of one attempt among all four parties, with what the corrupt party 4 holds.
fn locked(world: &mut World, record: &Record, sharing: &Sharing) -> (Side, Held) {
    let task = record.task(Kind::Sign, Some(sharing), 1, 1);
    let processes = world.join_all(record, &task);
    let mut side = Side::open(world, &task, processes).unwrap();
    let held = Held::corrupt(world, side.process(4));
    side.lock(world);
    (side, held)
}

/// A move to these hosts, up to the gifts.
fn moving(world: &mut World, record: &Record, sharing: &Sharing, to: &[usize]) -> (Record, Task, Side) {
    let next = world.next_record(to, 3, 1, record, sharing);
    let task = record.moving(sharing, &next);
    let processes = world.join_all(record, &task);
    let side = give(world, &task, processes).unwrap();
    (next, task, side)
}

/// A whole move, with its proof.
fn moved(world: &mut World, record: &Record, sharing: &Sharing, to: &[usize]) -> (Record, Task, Vec<u8>) {
    let (next, task, side) = moving(world, record, sharing, to);
    let proof = taken(world, &side, &next);
    (next, task, proof)
}

fn erase(world: &mut World, record: &Record, parties: &[u32], task: &Task, proof: &[u8]) {
    parties.iter().for_each(|&i| _ = world.erase(record, i, task, proof));
}

/// The draw behind the link seed of party 1 is seen. As a seed it opens the keys to this party and those from it.
#[test]
fn a_known_draw_of_a_link_seed() {
    dropped(FILE, "known draw of a link seed", &[RawLinkSeed], "forgery", || {
        let (mut world, record, sharing) = key(&[3], "known draw");
        let (mut side, mut held) = locked(&mut world, &record, &sharing);
        held.link(record.committee(), 1, world.seen_link_draw(&record, 1));
        let tape = held.tape(&side);
        key_from_tape(&mut world, &mut side, tape)
    });
}

/// The coin of an encapsulation to the key of this seed, by K-PKE.Decrypt of FIPS 203 for ML-KEM-1024.
fn coin(seed: &[u8; 64], ciphertext: &[u8]) -> [u8; 32] {
    let bits = |bytes: &[u8], at: usize, n: usize| {
        (at..at + n).rev().fold(0, |v, i| 2 * v + (bytes[i / 8] >> (i % 8) & 1) as i64)
    };
    let wide = |v: i64, d: usize| (v * 3329 + (1 << (d - 1))) >> d;
    let sigma = Xof::sha3_512().with(&seed[..32]).with(&[4]).digest64();
    let mut w: Vec<_> = (0..256).map(|j| wide(bits(&ciphertext[1408..], 5 * j, 5), 5)).collect();
    for i in 0..4 {
        let mut noise = [0; 128];
        Xof::shake256().with(&sigma[32..]).with(&[i as u8]).finish().squeeze(&mut noise);
        let one = |at| bits(&noise, at, 1);
        for a in 0..256 {
            let s = one(4 * a) + one(4 * a + 1) - one(4 * a + 2) - one(4 * a + 3);
            for b in 0..256 {
                let u = wide(bits(ciphertext, 11 * (256 * i + b), 11), 11);
                w[(a + b) % 256] -= if a + b < 256 { s * u } else { -s * u };
            }
        }
    }
    let bit = |j: usize| ((833..=2496).contains(&w[j].rem_euclid(3329)) as u8) << (j % 8);
    std::array::from_fn(|k| (8 * k..8 * k + 8).map(bit).sum())
}

/// Party 4 decrypts the coin of each link to it, and encapsulates with it to the keys of the others.
#[test]
fn one_coin_for_all_peers() {
    dropped(FILE, "one coin for all peers", &[LinkCoins], "forgery", || {
        let (mut world, record, sharing) = key(&[3], "one coin");
        let (mut side, mut held) = locked(&mut world, &record, &sharing);
        let (seed, who) = (link_kem_seed(&held.links[0].1), record.committee());
        for dealer in 1..=3 {
            let ciphertext = &side.batch.parcel(dealer, 4)[..KEM_BYTES];
            let link =
                |to| attacks_gyre::ext::encapsulate(who.link_key(to), &coin(&seed, ciphertext)).unwrap();
            assert!(link(4).0 == ciphertext, "the coin gives the ciphertext again");
            held.secrets.extend((1..=3).map(|to| (dealer, to, *link(to).1)));
        }
        let tape = held.tape(&side);
        key_from_tape(&mut world, &mut side, tape)
    });
}

/// The key moves on. Then the link seed of party 1 is read, and opens a recorded batch, unless it went on the proof.
fn late_read(shown: bool, damaged: bool) -> String {
    let (mut world, record, sharing) = key(&[3], "late read");
    let (mut side, mut held) = locked(&mut world, &record, &sharing);
    let first = side.sign(&mut world, b"", b"approved").unwrap();
    let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
    if damaged {
        world.damage(&record, 1);
    }
    erase(&mut world, &record, if shown { &[1, 2, 3] } else { &[2, 3] }, &task, &proof);
    held.link(record.committee(), 1, world.read_seed(&record, 1, "late read"));
    let Some(tape) = held.tape(&side) else { return world.outcome("the dealings stay shut") };
    let xi = attacks_gyre::desk::in_clear(&side.batch.task, &tape, &side.sums).xi;
    world.judge(
        &sharing.key,
        &attacks_gyre::algebra::key_from_nonce(&first.responses, &xi.0, &first.challenges[0].c),
    )
}

#[test]
fn a_link_seed_opens_recorded_batches() {
    event(FILE, "a seed that missed the proof", &[], "forgery", |missed| late_read(!missed, false));
    event(FILE, "a seed beside a damaged share", &[], "forgery", |damaged| late_read(true, damaged));
}

/// No party is corrupt, and f + 1 shares of the old committee are read after the move.
#[test]
fn old_shares_count_until_they_are_erased() {
    event(FILE, "f + 1 old shares that missed the proof", &[], "forgery", |missed| {
        let (mut world, record, sharing) = key(&[], "old shares");
        let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
        erase(&mut world, &record, if missed { &[3, 4] } else { &[1, 3, 4] }, &task, &proof);
        let shares: Vec<_> =
            (1..=2).filter_map(|i| Some((i, world.read_share(&record, i, "late read")?))).collect();
        world.judge(&sharing.key, &at(0, &shares))
    });
}

/// Party 3 is corrupt, and the identity key of the absent party 4 is stolen.
#[test]
fn a_stolen_identity_key() {
    event(FILE, "a stolen identity key", &[], "forgery", |stolen| {
        let (mut world, record, sharing) = key(&[2], "stolen key");
        let task = record.task(Kind::Sign, Some(&sharing), 2, 1);
        let me = if stolen {
            world.read_identity(&record, 4, "stolen key")
        } else {
            Identity::new(&[1; 64]).unwrap()
        };
        let processes = (1..=3).map(|i| world.join(&record, &task, i).unwrap()).collect();
        greet(&mut world, &task, processes, 4, &me)
    });
}

/// Party 4 erases on the proof and is then read. Parties 1 and 2 have not seen the proof, and party 3 is corrupt.
#[test]
fn a_kept_key_sits_among_late_holders() {
    dropped(FILE, "a kept key among late holders", &[KeptMaster], "forgery", || {
        let (mut world, record, sharing) = key(&[2], "late holders");
        let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
        assert!(world.erase(&record, 4, &task, &proof));
        let (me, task) =
            (world.read_identity(&record, 4, "late read"), record.task(Kind::Sign, Some(&sharing), 2, 1));
        let processes = (1..=3).map(|i| world.join(&record, &task, i).unwrap()).collect();
        greet(&mut world, &task, processes, 4, &me)
    });
}

/// Newcomer 4 misses the first move, and the key moves again without it. All old holders erase, and three are read.
/// Newcomer 1 is corrupt, and the holders of the first move have not seen the proof.
#[test]
fn kept_keys_plant_a_share() {
    dropped(FILE, "2f + 1 kept keys plant a share", &[KeptMaster], "forgery", || {
        let (mut world, record, sharing) = key(&[4], "plant");
        let (first, task, side) = moving(&mut world, &record, &sharing, &NEW);
        (1..=3).for_each(|j| _ = world.take(&first, &task, j, &gifts(&side, j)).unwrap());
        let (_, later, proof) = moved(&mut world, &record, &sharing, &[4, 5, 6, 8]);
        erase(&mut world, &record, &[1, 2, 3, 4], &later, &proof);
        let old = [1, 2, 3].map(|i| world.read_identity(&record, i, "late read"));
        if world.take(&first, &task, 4, &planted(&task, &side, 4, &old)).is_err() {
            return world.outcome("the newcomer refuses the gifts");
        }
        beside_zero(&mut world, &first, &made(&side), 4, 1, &[1, 2, 3, 4])
    });
}

/// All holders erase after a move, and two are read. No party is corrupt.
#[test]
fn kept_keys_certify_a_key_of_their_own() {
    dropped(FILE, "f + 1 kept keys certify a key", &[KeptMaster], "trusted", || {
        let (mut world, record, sharing) = key(&[], "certify");
        let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
        erase(&mut world, &record, &[1, 2, 3, 4], &task, &proof);
        let (task, own) = (record.task(Kind::Keygen, None, 0, 0), own_key(&mut world));
        let old = [1, 2].map(|i| (i, world.read_identity(&record, i, "late read")));
        world.outcome(trust(world.trusts(&record, &task, &own, &certificates(&task, &own, &old), false)))
    });
}

/// The gifts of a move are held back, and its purpose is given up. Then all newcomers are read.
#[test]
fn kept_keys_acknowledge_gifts_that_were_held_back() {
    dropped(FILE, "kept keys acknowledge held gifts", &[KeptMaster], "lost", || {
        let (mut world, record, sharing) = key(&[], "acknowledge");
        let (next, task, side) = moving(&mut world, &record, &sharing, &NEW);
        (1..=4).for_each(|j| world.discard(&next, j));
        let sign =
            |j| receipt(&world.read_identity(&next, j, "late read"), &made(&side).name, next.committee());
        let proof = proof(&side, &(1..=4).map(sign).collect::<Vec<_>>());
        erase(&mut world, &record, &[1, 2, 3, 4], &task, &proof);
        let holders = world.holders(&record, &sharing.name).len();
        world.outcome(&if holders == 0 { "lost".into() } else { format!("{holders} holders") })
    });
}

/// The key has moved, and two keys of the retired committee are read. They show a move of their own to strangers, beside
/// the words of some callers that have fallen.
fn own_move(fallen: u32) -> String {
    let (mut world, record, sharing) = key(&[], "own move");
    let (next, task, side) = moving(&mut world, &record, &sharing, &NEW);
    let proof = taken(&mut world, &side, &next);
    erase(&mut world, &record, &[1, 2, 3, 4], &task, &proof);
    let (target, ids) = strangers(&mut world, sharing.name, record.committee().name());
    let (task, head, digests) = (Task { target: Some(target.clone()), ..task }, [[1; 64], [2; 64]], [0; 192]);
    let mut proof = [&head.concat()[..], &[2, 1, 2]].concat();
    for i in 1..=2 {
        let what = give_statement(&task.name(), &head[0], &head[1], &digests);
        proof.extend(digests);
        proof.extend(world.read_identity(&record, i, "late read").sign_any(GIVEN, &what, &[0; 64]));
    }
    let name = Sharing::made(&head[0], &head[1], sharing.key.clone()).name;
    proof.extend(ids.iter().flat_map(|id| receipt(id, &name, &target)));
    let words: Vec<_> = (1..=fallen).map(|i| world.false_word(&record, i, &target)).collect();
    (1..=4).for_each(|j| _ = world.erase_on_word(&next, j, &task, &proof, &words));
    let holders = world.holders(&next, &made(&side).name).len();
    world.outcome(&if holders == 0 { "lost".into() } else { format!("{holders} holders") })
}

#[test]
fn kept_keys_show_a_move_of_their_own() {
    dropped_on(FILE, "f + 1 kept keys show a move", &[KeptMaster], &[WordToErase], "lost", || own_move(0));
    event(FILE, "f + 1 kept keys show a move, beside fallen callers", &[(KeptMaster, 1)], "lost", |more| {
        own_move(1 + more as u32)
    });
}

/// The identity key of party 1 was stolen, and the key moves among the same hosts to heal the theft. The thief vouches
/// for a key of its own. After the move and the erasure, newcomer 4 falls.
#[test]
fn an_old_key_vouches_for_a_new_one() {
    dropped(FILE, "an old key vouches", &[VouchedKey], "forgery", || {
        let (mut world, record, sharing) = key(&[], "vouch");
        let (old, new) = (world.read_identity(&record, 1, "stolen key"), world.stranger());
        let what = Xof::labelled(b"host/next key").with(&new.public).digest64();
        let next =
            world.refresh(&record, &sharing, 1, &new.public, &old.sign(b"host/next key", &what, &[0; 64]));
        let (mut task, seed) = (record.moving(&sharing, &next), world.coins());
        let (target, seated) = (task.target.as_mut().unwrap(), next.committee().keys[0] == new.public);
        if seated {
            target.links[0] = link_record(&new, &seed, &target.purpose().unwrap(), &[0; 64]);
        }
        let processes = (2..=4).map(|i| world.join_move(&record, &task, i, &next).unwrap()).collect();
        let side = give(&mut world, &task, processes).unwrap();
        let take = |j| match j == 1 && seated {
            true => receipt(&new, &made(&side).name, task.target.as_ref().unwrap()),
            false => world.take(&next, &task, j, &gifts(&side, j)).unwrap(),
        };
        let proof = proof(&side, &(1..=4).map(take).collect::<Vec<_>>());
        assert!((1..=4).all(|i| world.erase(&record, i, &task, &proof)));
        let shares = [share_of(&side, 1, &seed), (4, world.read_share(&next, 4, "fallen newcomer").unwrap())];
        world.judge(&sharing.key, &at(0, &shares))
    });
}

/// Newcomer 4 stays silent and is dropped. Its seed is read after the next move, beside the corrupt newcomer 1.
#[test]
fn the_seed_of_a_dropped_newcomer() {
    event(FILE, "a seed with no name that was not given up", &[], "forgery", |stays| {
        let (mut world, record, sharing) = key(&[4], "dropped");
        let (first, task, side) = moving(&mut world, &record, &sharing, &NEW);
        (1..=3).for_each(|j| _ = world.take(&first, &task, j, &gifts(&side, j)).unwrap());
        let (_, later, proof) = moved(&mut world, &record, &sharing, &[4, 5, 6, 8]);
        erase(&mut world, &record, &[1, 2, 3, 4], &later, &proof);
        if !stays {
            world.discard(&first, 4);
        }
        let seeds = [(1, world.own(&first, 1).1), (4, world.read_seed(&first, 4, "late read"))];
        world.judge(&sharing.key, &at(0, &seeds.map(|(j, seed)| share_of(&side, j, &seed))))
    });
}

/// A key generation among these parties, up to its last message, with what the corrupt party 4 holds.
fn making(world: &mut World, record: &Record, parties: &[u32]) -> (Side, Held, [u8; 32]) {
    let task = record.task(Kind::Keygen, None, 0, 0);
    let processes = parties.iter().map(|&i| world.join(record, &task, i).unwrap()).collect();
    let mut side = Side::open(world, &task, processes).unwrap();
    let held = Held::corrupt(world, side.process(4));
    let rho = up_to_t(world, &mut side);
    (side, held, rho)
}

/// Party 2 misses the last message of the first key generation, and stores the key of a second one, or none. The
/// first key moves on, and the seed of party 2 is read after it has seen the proof.
#[test]
fn a_seed_under_a_second_key() {
    event(FILE, "a second key generation of one purpose", &[], "forgery", |second| {
        let mut world = World::new(9, &[3], "second key");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let (mut other, _, other_rho) = making(&mut world, &record, &[1, 2, 3, 4]);
        let (mut side, mut held, rho) = making(&mut world, &record, &[1, 2, 3, 4]);
        let sharing = certify(&mut world, &mut side, &rho, &[1, 3, 4]).0;
        if second {
            certify(&mut world, &mut other, &other_rho, &[2]);
        }
        let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
        erase(&mut world, &record, &[1, 2, 3], &task, &proof);
        held.link(record.committee(), 2, world.read_seed(&record, 2, "late read"));
        match held.tape(&side) {
            Some(tape) => world.judge(&sharing.key, &key_of_tape(&side, &tape)),
            None => world.outcome("the dealings stay shut"),
        }
    });
}

#[test]
fn a_restored_disk() {
    // Party 2 certifies one key, starts from an older image and certifies another beside party 3 and the corrupt one.
    event(FILE, "a restored seed with no name", &[], "2 keys", |restored| {
        let mut world = World::new(4, &[3], "restored");
        let record = world.record(&[0, 1, 2, 3], 3, 1);
        let (task, image) = (record.task(Kind::Keygen, None, 0, 0), world.image(&record, 2));
        let cheater = world.read_identity(&record, 4, "read");
        let run = |world: &mut World, parties: [u32; 3]| {
            let (mut side, _, rho) = making(world, &record, &parties);
            let (made, by) = certify(world, &mut side, &rho, &parties[..2]);
            let own = (
                4,
                cheater.sign_any(
                    attacks_gyre::message::CERTIFICATE,
                    &made.certificate(&task.name()),
                    &[0; 64],
                ),
            );
            world.trusts(&record, &task, &made, &[by, vec![own]].concat(), true)
        };
        assert!(run(&mut world, [1, 2, 4]));
        if restored {
            world.restore(image);
        }
        match world.join(&record, &task, 2) {
            Some(_) if run(&mut world, [2, 3, 4]) => world.outcome("2 keys trusted as the only one"),
            _ => world.outcome("party 2 joins no second key generation"),
        }
    });
    // Four newcomers at T = 3 acknowledge, one of them corrupt, the old holders erase, and the gifts are not sent again.
    event(FILE, "a restored newcomer", &[], "honest holders: 2", |restored| {
        let (mut world, record, sharing) = key(&[4], "restored");
        let (next, task, side) = moving(&mut world, &record, &sharing, &NEW);
        let image = world.image(&next, 2);
        let proof = taken(&mut world, &side, &next);
        erase(&mut world, &record, &[1, 2, 3, 4], &task, &proof);
        if restored {
            world.restore(image);
        }
        let holders =
            world.holders(&record, &sharing.name).len() + world.holders(&next, &made(&side).name).len();
        world.outcome(&format!("honest holders: {holders}, where T is 3"))
    });
    // All erase after a move. An image brings one share back, which is read beside the share of the corrupt party.
    event(FILE, "a restored old share", &[], "forgery", |restored| {
        let (mut world, record, sharing) = key(&[3], "restored");
        let image = world.image(&record, 1);
        let (_, task, proof) = moved(&mut world, &record, &sharing, &NEW);
        erase(&mut world, &record, &[1, 2, 3], &task, &proof);
        if restored {
            world.restore(image);
        }
        let shares: Vec<_> = [1, 4]
            .into_iter()
            .filter_map(|i| Some((i, world.read_share(&record, i, "late read")?)))
            .collect();
        world.judge(&sharing.key, &at(0, &shares))
    });
}
