//! Varve keys: senders with a false root, known or repeated coins, or an old view of the chain. Committee, senders and
//! readers run the calls of the crates. The thief reads the log, the votes and the sealed bytes. The chain is a model:
//! a block is final on T signatures of the voters.
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;

use attacks_varve_freshet::outcome;
use common::{Calm, World, keys, prepare, value};
use harness::Meter;
use harness::seed::Seeds;
use varve::ext::{self, CAPSULE};
use varve::field::{P, add, mul, sub};
use varve::hash::{DIGEST, Digest};
use varve::setup::TAIL;
use varve::{Plan, Setup, Table, tree};
use varve_keys::{Key, Keys, certified, from_path, hash, key, secret};

const PLAN: Plan = Plan { views: 4, spare: 0, first: 2, every: 2, count: 2, timely: true };
const MESSAGE: [u8; 32] = [7; 32];

struct Epoch {
    world: World,
    table: Table,
    keys: Keys,
    proof: Vec<u8>,
}

/// The same four parties serve each epoch.
fn epoch(number: u8) -> Epoch {
    let mut world = World::new(4, PLAN, Seeds::Fixed("senders"));
    world.setup = Setup::new(&[number; 32], PLAN, &world.listings).unwrap();
    let (table, carries) = prepare(&world, &[]);
    let (keys, proof, _) = keys(&mut Meter::new(4), &world, &table, carries, &mut Calm).unwrap();
    Epoch { world, table, keys, proof }
}

impl Epoch {
    fn key(&self, rank: usize) -> &Key {
        self.keys.keys[rank].as_ref().unwrap()
    }

    /// The packed secret of a keyed view, which T votes release.
    fn released(&self, rank: usize) -> Vec<u16> {
        self.key(rank).released(&value(&self.world, &self.table, PLAN.keyed(rank), &[1, 2, 3])).unwrap()
    }
}

/// What lies under the mask, for one who holds the shared key.
fn unmasked(shared: &[u8; 32], sealed: &[u8]) -> [u8; 32] {
    let mask = hash::mask(shared, &sealed[CAPSULE..CAPSULE + 32]);
    std::array::from_fn(|i| mask[i] ^ sealed[CAPSULE + 32 + i])
}

fn verdict(sealed: Option<Vec<u8>>, read: impl FnOnce(&[u8]) -> Option<[u8; 32]>) -> &'static str {
    match sealed {
        None => "the sender refuses",
        Some(sealed) if read(&sealed) == Some(MESSAGE) => "sealed, and read before the view",
        Some(_) => "sealed, and not read",
    }
}

/// View 2 of epoch 1 has opened. A sender wants view 2 of epoch 2, and is handed leaf, path and certified root of the
/// old epoch. It takes the root, and the names of session and run, from its chain or from what came with the leaf.
#[test]
fn a_root_of_another_epoch() {
    let (old, new) = (epoch(1), epoch(2));
    let opened = old.key(0).open(&old.released(0)).unwrap();
    let (leaf, path) = (key::leaf(&old.keys.keys[0]), old.keys.path(0));
    assert!(certified(&old.world.setup, &old.table.root(), &old.keys.root(), &old.proof));
    let seal = |root: &Epoch, names: &Epoch| {
        let key = from_path(&names.world.setup, &root.keys.root(), &names.table.head.run, 2, &leaf, &path);
        key.flatten()?.seal(&new.world.setup, b"label", &MESSAGE, 0, &[9; 32])
    };
    let line =
        |(how, root, names)| format!("{how}: {}", verdict(seal(root, names), |x| opened.unseal(b"label", x)));
    let hosts = [
        ("root and names from its chain", &new, &new),
        ("the root came with the leaf", &old, &new),
        ("root and names came with the leaf", &old, &old),
    ];
    outcome("keys-other-epoch", &hosts.map(line));
}

/// Some voters of the epoch before are corrupt, and sign a block that names an attempt and a root over a key that the
/// thief made. Honest voters ask for T signatures of the members on this root, and are shown those on the true one.
/// The sender reads the final block.
#[test]
fn a_root_of_corrupt_voters() {
    let (now, voters) = (epoch(2), World::new(4, PLAN, Seeds::Fixed("voters")));
    let leaf = [ext::kem_key(&[5; 64]), varve::open::packed(&[0; TAIL])].concat();
    let line = |(corrupt, attempt, run): (u16, u8, Digest)| {
        let setup = Setup::new(&[attempt; 32], PLAN, &now.world.listings).unwrap();
        let nodes = tree::build(&[hash::key_leaf(&run, 2, &leaf), hash::key_leaf(&run, 4, &[])]);
        let forged = hash::keys_root(&setup.sid, &run, &nodes[1]);
        let block = [&[attempt][..], &run, &forged].concat();
        let signs = |j: &u16| *j <= corrupt || certified(&setup, &now.table.root(), &forged, &now.proof);
        let vote = |j| (j, voters.of(j).sign(b"vote", &block, &[0; 32]).unwrap());
        let passes = |(j, sig): &(u16, Vec<u8>)| voters.setup.keys.signed(*j, b"vote", &block, sig);
        let last = (1..=4).filter(signs).map(vote).filter(passes).count() >= voters.setup.t;
        let (setup, root, run) = if last {
            (&setup, forged, run)
        } else {
            (&now.world.setup, now.keys.root(), now.table.head.run)
        };
        let key = from_path(setup, &root, &run, 2, &leaf, &tree::path(&nodes, 0)).flatten();
        let sealed = key.and_then(|key| key.seal(setup, b"label", &MESSAGE, 0, &[9; 32]));
        let shared = |x: &[u8]| ext::decapsulate(&ext::kem_expanded(&[5; 64]), &x[..CAPSULE]);
        let under = if attempt == 2 { "the true attempt" } else { "another attempt" };
        format!("{corrupt} of 4 voters, {under}: {}", verdict(sealed, |x| Some(unmasked(&*shared(x)?, x))))
    };
    let run = now.table.head.run;
    outcome(
        "keys-corrupt-voters",
        &[(3, 2, run), (3, 9, [9; DIGEST]), (2, 2, run), (2, 9, [9; DIGEST])].map(line),
    );
}

/// The values of so many bits in these bytes, scaled to the field (ByteDecode and Decompress of FIPS 203).
fn decompressed(bytes: &[u8], bits: usize) -> Vec<u16> {
    let value = |k: usize| {
        (0..bits).map(|b| k * bits + b).rev().fold(0, |x, at| x << 1 | (bytes[at / 8] >> (at % 8) & 1) as u32)
    };
    (0..bytes.len() * 8 / bits).map(|k| ((value(k) * P + (1 << (bits - 1))) >> bits) as u16).collect()
}

/// The coins inside a capsule, under a secret that has been released (K-PKE.Decrypt of FIPS 203).
fn coins_in(packed: &[u16], capsule: &[u8]) -> [u8; 32] {
    let (s, u, mut w) = (
        secret::unpack(packed).unwrap(),
        decompressed(&capsule[..1408], 11),
        decompressed(&capsule[1408..], 5),
    );
    for (i, j) in (0..1024).flat_map(|i| (0..256).map(move |j| (i, j))) {
        let (term, at) = (mul(s[i], u[i / 256 * 256 + j]), i % 256 + j);
        w[at % 256] = if at < 256 { sub(w[at], term) } else { add(w[at - 256], term) };
    }
    let bit = |k: usize| ((833..2497).contains(&w[k]) as u8) << (k % 8);
    std::array::from_fn(|i| (8 * i..8 * i + 8).map(bit).sum())
}

/// A sender seals to the views 2 and 4. Its source is known, or gives the same bytes twice. It takes them as coins,
/// or hashes them with a secret of its own, the key, the run, the view, the label and the message.
#[test]
fn known_and_repeated_coins() {
    let now = epoch(1);
    let (setup, fresh) = (&now.world.setup, [3; 32]);
    let mut got = Vec::new();
    for hashed in [false, true] {
        let mix = |secret: &[u8; 32], rank: usize, message: &[u8; 32]| {
            let h = varve::hash::start(b"sender/coins", secret).with(&fresh).with(&now.key(rank).ek);
            let h = h.with(&now.table.head.run).with(&[PLAN.keyed(rank) as u8]).with(b"label").with(message);
            if hashed { varve::hash::bytes(h) } else { fresh }
        };
        let seal =
            |rank, message| now.key(rank).seal(setup, b"label", message, 0, &mix(&[1; 32], rank, message));
        let with =
            |coins: [u8; 32], x: &[u8]| Some(unmasked(&ext::encapsulate(&now.key(1).ek, &coins)?.1, x));
        let form = if hashed { "hashed coins" } else { "raw coins" };
        // The thief even guesses the message, and lacks the secret alone.
        let known = verdict(seal(1, &MESSAGE), |x| with(mix(&[0; 32], 1, &MESSAGE), x));
        let first = seal(0, &[8; 32]).unwrap();
        let shown = coins_in(&now.released(0), &first[..CAPSULE]);
        assert_eq!(ext::encapsulate(&now.key(0).ek, &shown).unwrap().0, first[..CAPSULE]);
        let twice = verdict(seal(1, &MESSAGE), |x| with(shown, x));
        got.extend([
            format!("{form}, known source: {known}"),
            format!("{form}, repeated, view 2 open: {twice}"),
        ]);
    }
    outcome("keys-sender-coins", &got);
}

/// View 2 has opened. A copy of the sender from before view 1 seals to it. The test against a clock is the caller's,
/// and is left out.
#[test]
fn a_stale_sender() {
    let now = epoch(1);
    let opened = now.key(0).open(&now.released(0)).unwrap();
    let line = |(who, latest)| {
        let sealed = now.key(0).seal(&now.world.setup, b"label", &MESSAGE, latest, &[9; 32]);
        let read = sealed.map(|x| opened.unseal(b"label", &x) == Some(MESSAGE));
        format!("{who}: {}", read.map_or("refuses".into(), |read| format!("seals, read at once: {read}")))
    };
    outcome("keys-stale-sender", &[("stale copy", 0), ("sender on time", 2)].map(line));
}
