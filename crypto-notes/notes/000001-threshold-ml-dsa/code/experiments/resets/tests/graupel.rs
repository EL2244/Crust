//! Graupel, on its engine in the clear: copies of a prepared batch meet a second message, or the same message in
//! another list of attempts.
#[path = "../../../graupel/core/tests/common/mod.rs"]
mod common;

use common::clear::{self, Clear};
use graupel::arith::sub_all;
use graupel::dealer::{Dealt, deal_with};
use graupel::engine::{Engine, ciphertext_hash, lock_hash, public_vectors};
use graupel::fips::{LEN_L, PublicKey};
use graupel::gate::{P4, refused_cells};
use graupel::hash::{self, Digest, Seed, label};
use graupel::lock::{self, Layout, UNLOCK_KEY};
use graupel::pads::PAIR_KEY;
use graupel::pick::{Offsets, autocorrelation, pick};
use graupel::session::{Prepared, Task, V_SHARE, Z_SHARE, formatted, lock_bytes, read_values, z_mask};
use graupel::sharing::Weighted;
use graupel::table::Table;
use graupel::wire;
use harness::seed::{Seeds, fixed};
use harness::{Meter, stock};
use resets::NEVER;
use resets::algebra::{forge, from_signatures};

type Key = (Dealt, Table<Clear>);

const SIGNERS: [u8; 3] = [1, 2, 3];
const SEEDS: Seeds = Seeds::Fixed("resets");
/// The label of the pad and the modulus, for the shares of v, of the lock and of z.
const SHARES: [(&[u8], u64); 3] =
    [(label::PAD_V, V_SHARE), (label::PAD_LOCK, lock::MODULUS), (label::PAD_Z, Z_SHARE)];

/// What the coordinator sent (four messages of preprocessing, the request, the openers and the values of v), the
/// replies of the last two online rounds, and the signature.
struct Run {
    message: Vec<u8>,
    sent: Vec<Vec<u8>>,
    request: Vec<u8>,
    openers: Vec<u8>,
    values: Vec<u8>,
    shares: Vec<Vec<u8>>,
    responses: Vec<Vec<u8>>,
    sig: Option<Vec<u8>>,
}

/// A batch of three signers on fixed seeds, and one session. If old is given, the second signer is good: the openers
/// are known from the old session, but its shares can only be replayed. The others get the old values if again is set.
/// An old session may list further attempts after the first.
fn run(key: &Key, attempts: &[u8], message: &[u8], old: Option<&Run>, again: bool) -> Option<Run> {
    let (dealt, table) = key;
    let (mut meter, (note, noted)) = (Meter::new(5), std::sync::mpsc::channel());
    meter.tamper(move |hop, bytes| {
        (hop.party > 0 || hop.from_party || note.send(bytes.clone()).is_ok()).then_some(bytes)
    });
    let batch = common::prepare(&mut meter, dealt, table, &SIGNERS, 1, SEEDS, 0).unwrap();
    let (requested, request) = batch.coordinator.request(attempts, b"", message).unwrap();
    let open = |b| {
        let approval = common::approve(&b, b"", message);
        b.open_w(&request, &approval).ok().unwrap()
    };
    let (states, replies): (Vec<_>, Vec<_>) = batch.parties.into_iter().map(open).unzip();
    let (picked, openers) = requested.list_openers(&replies).unwrap();
    let (states, mut shares): (Vec<_>, Vec<_>) =
        states.into_iter().map(|s| s.share_statistic(table, &openers).unwrap()).unzip();
    if let Some(old) = old {
        shares[1] = old.shares[1][..shares[0].len()].to_vec();
    }
    let (returned, mut values) = picked.return_v(&shares).ok()?;
    if let Some(old) = old.filter(|_| again) {
        values = old.values[..values.len()].to_vec();
    }
    let respond = |s: graupel::party::StatisticShared<Clear>| Some(s.respond(table, &values).ok()?.1);
    let mut responses = states.into_iter().map(respond).collect::<Option<Vec<_>>>()?;
    if let Some(old) = old {
        responses[1] = old.responses[1][..responses[0].len()].to_vec();
    }
    let sig = returned.finish(&responses).ok()?.1.pop();
    let (message, sent) = (message.to_vec(), noted.try_iter().collect());
    Some(Run { message, sent, request, openers, values, shares, responses, sig })
}

/// What is left of a share of the first signer, with the view and the hash of ciphertexts that its pads read.
struct Left {
    values: Vec<u64>,
    view: Digest,
    source: Digest,
}

/// The first signer's shares of v, of the lock and of z on the first attempt of a session, less its share of each
/// phase, its unlock key and the mask under that key, which the test forms from the signer's secrets. Noise and pads
/// are left, and in z the share of the nonce, which is the same in all sessions.
fn left(key: &Key, run: &Run) -> [Left; 3] {
    let ((dealt, table), (id, attempts)) = (key, run.request.split_first_chunk::<64>().unwrap());
    let (ring, engine, k) = (table.ring(), table.engine(), attempts[0] as usize);
    let (task, pk) = (Task::decode(&dealt.group, &run.sent[0]), PublicKey::decode(&dealt.group.public_key));
    let (task, mu) = (task.unwrap(), pk.mu(&formatted(b"", &run.message).unwrap()));
    let public = Prepared::read(&task, &run.sent[3], k).unwrap();
    let w = public.open_w(&task, id, &run.openers, attempts.len(), 0).unwrap();
    let pick = pick(&Offsets::new(&pk), &mu, &w).unwrap();
    let coin = task.coin(&run.sent[1], &run.sent[2]).unwrap();
    let own = engine.attempt(&mut engine.evaluate(&public_vectors(&hash::block_id(&coin, 0))), k);
    let statistic = engine.statistic(&own, &pick.c, &autocorrelation(&pick.c));
    let live = run.values.len() / wire::length(1, P4);
    let v = read_values(&run.values, live).unwrap()[0];
    let reject = engine.reject_bit(&own, &refused_cells(v));
    let products = engine.lock_products(&lock::difference(ring, &statistic, v), &reject, true);
    let product = ring.times_x(&pick.c, table.signing_row());
    let source = ciphertext_hash(ring, &statistic);
    let sources = [source, lock_hash(ring, &source, &products), ciphertext_hash(ring, &product)];
    let opening = hash::opening_view(&hash::view_bodies(id, &SIGNERS, &run.sent[3]), attempts, &mu);
    let view = hash::view_openers(&opening, attempts, &SIGNERS, &run.openers);
    let last = hash::view_values(&view, &attempts[..live], &run.values);

    let (share, layout) = (Weighted::new(ring, dealt.shares[0].share(), &SIGNERS, 1), Layout::of(3));
    let context = lock::Context { batch: *id, attempt: k, c_tilde: pick.c_tilde, v };
    let phases = [
        ring.fractions(&share.phase(ring, &statistic), 1),
        lock::share(ring, &share, &products, &context, layout.count),
        ring.fractions(&share.phase(ring, &product), LEN_L),
    ];
    let (coin_key, fresh): (_, Seed) = (dealt.shares[0].coin_key(), SEEDS.get("batch", 0, 0));
    let unlock = hash::draw(coin_key, 1, &fresh, b"unlock", k, &last, Some(&sources[1]), UNLOCK_KEY);
    let mut hidden = [vec![0], vec![0; layout.count], z_mask(id, k, 1, &unlock).to_vec()];
    layout.add_key(0, &unlock, &mut hidden[1]);
    let replies = [&run.shares[0], &run.responses[0], &run.responses[0][lock_bytes(3)..]];
    std::array::from_fn(|j| {
        let (count, m) = (phases[j].len(), SHARES[j].1);
        let mut values = wire::read(&replies[j][..wire::length(count, m)], count, m).unwrap().to_vec();
        let scaled: Vec<u64> = phases[j].iter().map(|x| (((x >> 64) * u128::from(m)) >> 64) as u64).collect();
        sub_all(&mut values, &scaled, m);
        sub_all(&mut values, &hidden[j], m);
        Left { values, view: if j == 0 { view } else { last }, source: sources[j] }
    })
}

/// For each of the three shares, how many eighths of its values differ between two sessions by noise alone, once the
/// pads with the listed signers are taken away.
fn eighths(key: &Key, attempt: u8, old: &[Left; 3], new: &[Left; 3], known: &[u8]) -> [usize; 3] {
    std::array::from_fn(|j| {
        let (step, m) = SHARES[j];
        let less = |x: &Left| {
            let (mut values, count) = (x.values.clone(), x.values.len());
            for &i in known {
                let pair = &key.0.shares[i as usize - 1].pair_keys()[..PAIR_KEY];
                let pad = hash::pad(pair, step, 1, i, &x.view, attempt.into(), Some(&x.source), count, m);
                sub_all(&mut values, &pad, m);
            }
            values
        };
        let mut moved = less(&new[j]);
        sub_all(&mut moved, &less(&old[j]), m);
        8 * moved.iter().filter(|&&d| d < 40 || m - d < 40).count() / moved.len()
    })
}

#[test]
fn copies_of_a_prepared_batch() {
    let dealt =
        deal_with(3, 5, &fixed("resets", 0), &mut |s, table| table.extend_from_slice(&clear::part(s)));
    let table = Table::load_with(&dealt.table, Clear::load).unwrap();
    let key = (dealt, table);
    let signed = |k, m: &[u8]| run(&key, &[k], m, None, false).filter(|r| r.sig.is_some());
    let (attempt, one, two) = (0..6).find_map(|k| Some((k, signed(k, b"one")?, signed(k, b"two")?))).unwrap();
    let s1 = from_signatures(one.sig.as_ref().unwrap(), two.sig.as_ref().unwrap()).unwrap();
    let f = forge(&key.0.group.public_key, &s1).unwrap();
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);

    // The first signer is a copy, the second is good, and the third may be corrupt and knows its pair keys. After a
    // session on a longer list, the same message on the attempt alone keeps each ciphertext and changes the view.
    let longer = run(&key, &[attempt, 6], b"one", None, false).unwrap();
    for (old, all) in [(&one, &two), (&longer, &one)] {
        let before = left(&key, old);
        for again in [false, true] {
            let new = run(&key, &[attempt], &all.message, Some(old), again).expect("the copy answers");
            let after = left(&key, &new);
            let same = (0..3).all(|j| before[j].source == after[j].source);
            assert!(same || !again || old.message != new.message, "the view alone changes");
            let close = |known: &[u8]| eighths(&key, attempt, &before, &after, known);
            assert_eq!([close(&[]), close(&[3])], [[0; 3]; 2], "the pad with the good signer is new");
            assert_eq!(close(&[2, 3]), [8; 3], "with both pair keys only noise is left");
            assert!(new.sig.is_none() && (again || new.values != all.values));
        }
    }
}
