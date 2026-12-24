//! Settings, times and stored numbers at the ends of their range. Overflow panics in this profile and in the proofs, but
//! wraps in the release profile, so none may occur.
mod common;
use common::Rng;
use sylvanite::tokens::logic::accept::Cell;
use sylvanite::tokens::logic::desk::{self, Io};
use sylvanite::tokens::logic::directory::{Directory, Entry};
use sylvanite::tokens::logic::machine::{Event, FORGET, REFILL, SHOW};
use sylvanite::tokens::logic::{auth, issuer, json, lists, message, origin, record};
use sylvanite::tokens::{SpentMemory, SpentStore, Steps, TokenType, defaults};
use sylvanite::{Client, KEY_REF_LEN, Limits, MemoryStore, P192T, Server, V192};
use sylvanite_pw::quota::{Rate, charge};

/// Zero, a power of two, a day or the largest number, or close to one.
fn edge(r: &mut Rng) -> u64 {
    let near = [0, 0, 1, 300, 3600, 7200, 43200, 86400][r.below(8)];
    let at = [0, 86400, 1 << 31, 1 << 32, 1 << 62, 1 << 63, u64::MAX][r.below(7)];
    if r.below(2) == 0 { at.saturating_add(near) } else { at.saturating_sub(near) }
}

fn keys(r: &mut Rng, kind: u16) -> Vec<Entry> {
    let n = 1 + r.below(2);
    let mut entry = |_| {
        let (a, b) = (edge(r), edge(r));
        Entry { kind, key: [vec![kind as u8], r.bytes(KEY_REF_LEN - 1)].concat(), not_before: a.min(b), not_after: a.max(b) }
    };
    (0..n).map(&mut entry).collect()
}

#[test]
fn overflow_is_checked() {
    assert!(std::panic::catch_unwind(|| std::hint::black_box(u64::MAX) + 1).is_err());
}

#[test]
fn tokens() {
    let (r, kind) = (&mut Rng::new(1), TokenType::of::<V192>().unwrap().kind);
    let (spent, mut asked) = (SpentMemory::default(), 0);
    for _ in 0..200_000 {
        let now = edge(r);
        let o = origin::Origin { kind, issuer: b"i".into(), origin_info: vec![], keys: keys(r, kind.value), extensions: vec![], period: edge(r) * r.below(2) as u64, secret: [1; 32] };
        let field = origin::offer(&o, now).map_or(vec![], |x| auth::write_offer(&x));
        let id = sylvanite::tokens::logic::directory::key_id(&o.keys[0]);
        let digest = message::challenge_digest(&origin::challenge_at(&o, now, edge(r)).0);
        let token = message::Token { kind: kind.value, nonce: [0; 32], digest, key_id: id, auth: [0; _] };
        _ = (origin::origin_ok(&o), origin::check(&o, &auth::Credential { token, extensions: vec![] }, edge(r)), issuer::keys_ok(&o.keys));
        _ = issuer::plan(&o.keys, &[], 0, &message::write_request(kind.value, id[31], &vec![0; kind.min_request], &[]), now);
        _ = spent.insert(&[r.below(9) as u8; 32], edge(r), now);

        let mut c = defaults(kind, "i", "https://i");
        (c.period, c.window, c.cells) = (edge(r), edge(r), vec![Cell { info: vec![], extensions: vec![] }]);
        if r.below(8) == 0 {
            (c.batch, c.failures) = (edge(r) as usize, edge(r) as usize);
        }
        let op = [SHOW, REFILL, REFILL, FORGET][r.below(4)];
        let Ok(mut s) = Steps::open(c, &[0; 32], op, b"a") else { continue };
        _ = desk::opens(s.config(), now, edge(r));
        let mut io = s.start(if op == SHOW { &field } else { &[0] }, now, r);
        loop {
            let event = match io {
                Io::Read(..) => Event::Bytes([vec![], vec![], record::write_times(&[edge(r)]), [edge(r).to_be_bytes(), edge(r).to_be_bytes()].concat(),
                    record::write_wallet(&record::Wallet { version: edge(r), held: vec![] })][r.below(5)].clone()),
                Io::Swap(..) | Io::Put(..) => Event::Flag(true),
                Io::File => Event::Bytes(lists::dated([now, edge(r)][r.below(2)], &json::write_directory(&Directory { uri: b"/r".into(), keys: keys(r, kind.value) }))),
                Io::Get(..) => (asked += 1, Event::Bytes(vec![])).1,
                _ => break,
            };
            io = s.step(event, if r.below(16) == 0 { edge(r) } else { now }, r);
        }
    }
    assert!(asked > 100, "{asked}");
}

#[test]
fn limits() {
    let r = &mut Rng::new(2);
    let (server, pk) = Server::<P192T>::generate(r).unwrap();
    let mut store = MemoryStore::default();
    for i in 0..40 {
        let limits = Limits { limit: [0, 1, 1024, edge(r)][i % 4], burst: [0, 1, edge(r)][i % 3], period: edge(r) };
        let Some(mut c) = Client::<P192T, _>::open(std::mem::take(&mut store), limits, &[server.key_ref().as_bytes()]) else { continue };
        c.validate(&pk).unwrap();
        if let Ok((_, job)) = c.blind(&[b"x"], b"", edge(r), r) {
            _ = c.finalize(&job, &[0; <P192T as sylvanite::Suite>::RESPONSE_LEN], edge(r));
        }
        store = c.into_store();
    }
    for _ in 0..200_000 {
        _ = charge([0; 2].map(|_| Rate { burst: edge(r), every_ms: edge(r) }), [edge(r), edge(r)], edge(r), edge(r));
    }
}
