//! A place of a record that holds a blank identity key, 2,592 bytes of 0 or of 255, under which anyone signs.
mod held;
use attacks_gyre::outcome::dropped;
use attacks_gyre::switch::Switch::*;
use attacks_gyre::world::World;
use attacks_gyre::{Identity, Kind};
use held::*;
use mldsa::Set;
use mldsa::encode::{SecretParts, sk_encode};

/// The signer of the key whose bytes are all 0 or all 255. Then t is 0 or 1023 * 2^13 = -1, so s1 = 0 and s2 = t.
fn blank(byte: u8) -> Identity {
    let (public, t) = (vec![byte; 2592], if byte == 0 { 0 } else { mldsa::ring::Q - 1 });
    let parts = SecretParts {
        rho: [byte; 32],
        key: [7; 32],
        tr: mldsa::hash::tr(&public),
        s1: [[0; 256]; mldsa::params::MAX_L],
        s2: [[t; 256]; mldsa::params::MAX_K],
        t0: [[0; 256]; mldsa::params::MAX_K],
    };
    let mut secret = vec![0; Set::MlDsa87.sk_len()];
    sk_encode(Set::MlDsa87, &parts, &mut secret);
    Identity { public, secret, coins: Box::new([9; 32]) }
}

/// Key generation among parties 1 to n - 1, of which the last f are corrupt. No host stands at point n. The callers
/// list a blank key there. The coordinator signs a link key and a hello for it.
fn play(t: usize, n: usize, f: usize, byte: u8) -> String {
    let corrupt: Vec<_> = (n - 1 - f..n - 1).collect();
    let mut world = World::new(n, &corrupt, "blank key");
    let (hosts, seed): (Vec<_>, [u8; 64]) = ((0..n).collect(), world.coins());
    let record = world.record_beside(&hosts, t, f, &blank(byte), &seed);
    let task = record.task(Kind::Keygen, None, 0, 0);
    let present: Vec<u32> = (1..n as u32).collect();
    let Some(processes) = present.iter().map(|&i| world.join(&record, &task, i)).collect::<Option<Vec<_>>>()
    else {
        return world.outcome("honest parties refuse the task");
    };
    let hello = hello(&task, n as u32, &blank(byte), &seed);
    let Some(mut side) = beside(&mut world, &task, processes, (n as u32, &hello), &[]) else {
        return world.outcome("the list is refused");
    };
    let mut held = Held::default();
    for &host in &corrupt {
        let one = Held::corrupt(&world, side.process(host as u32 + 1));
        held.links.extend(one.links);
        held.seeds.extend(one.seeds);
    }
    held.links.push((n as u32, seed));
    let rho = up_to_t(&mut world, &mut side);
    let (made, certificates) = certify(&mut world, &mut side, &rho, &present);
    assert!(world.trusts(&record, &side.batch.task, &made, &certificates, true));
    world.judge(&made.key, &key_of_tape(&side, &held.tape(&side).unwrap()))
}

#[test]
fn a_blank_identity_key() {
    for (t, n, f, byte) in [(3, 4, 1, 0), (5, 7, 2, 0), (3, 4, 1, 255), (5, 7, 2, 255)] {
        let name = format!("blank identity key, bytes {byte}, {t} of {n}");
        dropped("records", &name, &[BlankKey], "forgery", || play(t, n, f, byte));
    }
}
