//! A timelock to a future consensus view from the parties' own ML-KEM-1024 keys.
//!
//! Each party announces a key that follows from a 32-byte release. A sender shares a secret over the keys of the
//! view's table and masks its message by a hash of the secret. Votes carry the releases, so a certificate opens the
//! message. Nothing is dealt, and no party acts for the sender.
#![forbid(unsafe_code)]

mod board;
mod ext;
mod field;
mod hash;
mod table;

pub use board::{Batch, Board, Cutoffs, Digests, Keys, NoKeys, Place, Planned, hashed_root, hedged};
use field::{P, VALUE_BYTES, Value};
use mldsa::wipe::StackWipe;
pub use table::{BATCH_CONTEXT, KEM_BYTES, Rule, Vote};
#[cfg(feature = "parts")]
pub use table::{Entry, Epoch, Table, carried, digest_of, key_of, release};
#[cfg(not(feature = "parts"))]
use table::{Entry, Table};
use table::{STACK, same};
use zeroize::Zeroize;

/// The length of a slot: ciphertext c, padded share e and tag h.
pub const SLOT_BYTES: usize = KEM_BYTES + VALUE_BYTES + 32;
/// The length of what follows the slots: the masked message w and the hash v.
pub const TAIL_BYTES: usize = 32 + 64;

/// A slot is kept if a release that passes the check is at hand, and then good if its tag fits or else failed. The
/// reading says what a reader does with fewer than t good slots while t can still be had. An application fixes one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    /// It waits. Plain readers that decide agree, even if decapsulation fails. Spoiled slots can keep it waiting.
    Plain,
    /// It refuses if a kept slot failed, so it decides with any t releases. It can differ from other readers if
    /// decapsulation fails.
    Deciding,
}

/// What a reader decides. A refusal is no evidence against the sender.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The message.
    Accept([u8; 32]),
    /// No message is taken from these bytes.
    Refuse,
    /// No verdict from these releases.
    Wait,
}

/// The point of party j.
fn point(j: usize) -> u16 {
    j as u16 + 1
}

fn xor(a: &[u8; 32], b: &[u8; 32]) -> [u8; 32] {
    let mut out = [0; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

/// The head of a sealed message, beside table digest and label.
struct Head {
    w: [u8; 32],
    v: [u8; 64],
}

/// Appends slot j, which hides the share under the key of a fresh encapsulation.
fn push_slot(
    out: &mut Vec<u8>,
    tb: &Table,
    label: &[u8],
    head: &Head,
    j: usize,
    e: &Entry,
    coins: &[u8; 32],
    share: &Value,
) {
    let (c, mut key) = ext::encaps(&e.key, coins);
    let (mut pad, tag) = hash::wrap(&tb.d, label, &head.w, &head.v, j as u64, &c, &key);
    out.extend_from_slice(&c);
    out.extend_from_slice(&field::encode(&field::add_scaled(share, 1, &pad)));
    out.extend_from_slice(&tag);
    key.zeroize();
    pad.zeroize();
}

/// E(sigma, M): the sealed message as a function of the secret.
fn seal_with(tb: &Table, label: &[u8], sigma: &Value, message: &[u8; 32]) -> Vec<u8> {
    let n = tb.entry.len();
    let (mut a, mut coins) = hash::expand(&tb.cx, sigma, n);
    let (mut p, v) = hash::mask(&tb.d, label, sigma);
    let head = Head { w: xor(message, &p), v };
    let mut out = Vec::with_capacity(tb.slots * SLOT_BYTES + TAIL_BYTES);
    for j in 0..n {
        let entry = tb.entry[j];
        if let Some(e) = entry {
            let mut share = field::poly(tb.t, sigma, &a, point(j));
            push_slot(&mut out, tb, label, &head, j, &e, &coins[j], &share);
            share.zeroize();
        }
    }
    out.extend_from_slice(&head.w);
    out.extend_from_slice(&head.v);
    a.zeroize();
    coins.zeroize();
    p.zeroize();
    out
}

/// Seals a message to the view of the table. The label names sender and purpose. The 64 bytes are secret, uniform,
/// used once and then erased, since they let anyone test a guess of the message.
pub fn seal(tb: &Table, label: &[u8], message: &[u8; 32], fresh: &[u8; 64]) -> Vec<u8> {
    let _wipe = StackWipe::<STACK>;
    seal_fresh(tb, label, message, fresh)
}

#[inline(never)]
fn seal_fresh(tb: &Table, label: &[u8], message: &[u8; 32], fresh: &[u8; 64]) -> Vec<u8> {
    let mut sigma = hash::secret(&tb.d, label, message, fresh);
    let out = seal_with(tb, label, &sigma, message);
    sigma.zeroize();
    ct::open_slice(&out);
    out
}

/// A slot as read from bytes.
struct Slot {
    c: [u8; KEM_BYTES],
    e: Value,
    h: [u8; 32],
}

fn take<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&bytes[at..at + N]);
    out
}

fn slot_at(bytes: &[u8], at: usize) -> Option<Slot> {
    let e = field::decode(&take(bytes, at + KEM_BYTES))?;
    Some(Slot { c: take(bytes, at), e, h: take(bytes, at + KEM_BYTES + VALUE_BYTES) })
}

/// The slots in order and the head, if the length is right and each padded share is a value.
fn parse(tb: &Table, bytes: &[u8]) -> Option<(Vec<Slot>, Head)> {
    let end = tb.slots * SLOT_BYTES;
    if bytes.len() != end + TAIL_BYTES {
        return None;
    }
    let mut slots = Vec::with_capacity(tb.slots);
    for i in 0..tb.slots {
        if let Some(s) = slot_at(bytes, i * SLOT_BYTES) {
            slots.push(s);
        }
    }
    if slots.len() != tb.slots {
        return None;
    }
    Some((slots, Head { w: take(bytes, end), v: take(bytes, end + 32) }))
}

/// The key that the release given for party j gets from its slot, if the release passes.
fn key_from(tb: &Table, given: &[Option<[u8; 32]>], j: usize, s: &Slot) -> Option<[u8; 32]> {
    if j >= given.len() {
        return None;
    }
    let dk = tb.passes(j, &given[j]?)?;
    Some(ext::decaps(&dk, &s.c))
}

/// The share in slot j under this key, if the tag fits.
fn share_from(tb: &Table, label: &[u8], head: &Head, j: usize, s: &Slot, key: &[u8; 32]) -> Option<Value> {
    let (pad, tag) = hash::wrap(&tb.d, label, &head.w, &head.v, j as u64, &s.c, key);
    if same(&tag, &s.h) { Some(field::add_scaled(&s.e, P as u16 - 1, &pad)) } else { None }
}

/// The good slots in order, as points and shares, and the number of failed ones.
struct Found {
    x: Vec<u16>,
    y: Vec<Value>,
    failed: usize,
}

fn look(
    found: &mut Found,
    tb: &Table,
    label: &[u8],
    head: &Head,
    given: &[Option<[u8; 32]>],
    j: usize,
    s: &Slot,
) {
    if let Some(key) = key_from(tb, given, j, s) {
        match share_from(tb, label, head, j, s, &key) {
            Some(y) => {
                found.x.push(point(j));
                found.y.push(y);
            }
            None => found.failed += 1,
        }
    }
}

fn find(tb: &Table, label: &[u8], head: &Head, given: &[Option<[u8; 32]>], slots: &[Slot]) -> Found {
    let mut found = Found { x: Vec::new(), y: Vec::new(), failed: 0 };
    let mut i = 0;
    for j in 0..tb.entry.len() {
        if tb.entry[j].is_some() {
            look(&mut found, tb, label, head, given, j, &slots[i]);
            i += 1;
        }
    }
    found
}

/// Opens a sealed message with the releases at hand, `given[j]` for party j. Those that fail the check are ignored.
/// Releases count as public here, so none is given before its vote has left.
pub fn open(tb: &Table, label: &[u8], given: &[Option<[u8; 32]>], bytes: &[u8], reading: Reading) -> Verdict {
    let (slots, head) = match parse(tb, bytes) {
        Some(parts) => parts,
        None => return Verdict::Refuse,
    };
    let found = find(tb, label, &head, given, &slots);
    if found.x.len() >= tb.t {
        let sigma = field::at_zero(tb.t, &found.x, &found.y);
        let message = xor(&head.w, &hash::mask(&tb.d, label, &sigma).0);
        if same(&seal_with(tb, label, &sigma, &message), bytes) {
            Verdict::Accept(message)
        } else {
            Verdict::Refuse
        }
    } else if tb.slots < found.failed + tb.t || (reading == Reading::Deciding && found.failed > 0) {
        Verdict::Refuse
    } else {
        Verdict::Wait
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use harness::seed::fixed;

    const M: [u8; 32] = [0x22; 32];

    fn start() -> (Table, Vec<Option<[u8; 32]>>) {
        let epoch = Epoch { chain: [1; 32], number: 2, committee: [3; 64], n: 7, rule: Rule::Late };
        let cx = epoch.context(5);
        let r: Vec<_> = (0..7).map(|j| release(&fixed("root", j as u64), &cx, j)).collect();
        let entry =
            |j: usize| Some(Entry { key: key_of(&cx, &[9; 32], j, &r[j]), digest: digest_of(&cx, j, &r[j]) });
        let table = Table::for_rule(&epoch, 5, &[9; 32], &(0..7).map(entry).collect::<Vec<_>>()).unwrap();
        (table, r.into_iter().map(Some).collect())
    }

    #[test]
    fn fewer_than_t_shares_and_the_bytes_show_no_secret() {
        let (tb, given) = start();
        let sigma = hash::secret(&tb.d, b"l", &M, &[0x33; 64]);
        let bytes = seal(&tb, b"l", &M, &[0x33; 64]);
        let (slots, head) = parse(&tb, &bytes).unwrap();
        let found = find(&tb, b"l", &head, &given, &slots);
        assert_eq!(field::at_zero(3, &found.x, &found.y), sigma);
        for first in 0..4 {
            assert_ne!(field::at_zero(2, &found.x[first..], &found.y[first..]), sigma);
        }
        assert!(found.y.iter().zip(&slots).all(|(y, s)| *y != sigma && *y != s.e) && head.w != M);
        assert!(found.x.iter().all(|x| *x != 0));
        let (a, coins) = hash::expand(&tb.cx, &sigma, 7);
        assert!((0..7).all(|i| (0..i).all(|k| a[i] != a[k] && coins[i] != coins[k])));
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/inner.txt");
        let mut file = harness::Vectors::open(
            path,
            "Inner values of one sealing (the unit test in src/lib.rs names the inputs).",
        );
        file.bytes("root 0", &fixed::<32>("root", 0));
        file.bytes("D", &tb.d);
        file.bytes("sigma", &field::encode(&sigma));
        file.bytes("coefficient 1", &field::encode(&a[0]));
        file.bytes("coins 0", &coins[0]);
        file.bytes("share 0", &field::encode(&found.y[0]));
        file.finish();
    }

    /// A sender whose tags all fit, with shares on a polynomial of degree top - 1.
    fn cheat(tb: &Table, sigma: &Value, top: usize, shown: &Value) -> Vec<u8> {
        let ((a, coins), (p, v)) = (hash::expand(&tb.cx, sigma, 7), hash::mask(&tb.d, b"l", shown));
        let (head, mut out) = (Head { w: xor(&M, &p), v }, Vec::new());
        for j in 0..5 {
            let share = field::poly(top, sigma, &a, point(j));
            push_slot(&mut out, tb, b"l", &head, j, &tb.entry[j].unwrap(), &coins[j], &share);
        }
        [&out[..], &head.w, &head.v].concat()
    }

    #[test]
    fn a_cheating_sender_with_valid_tags_is_refused_by_each_set() {
        let (tb, given) = start();
        let (sigma, other) = ([5; 21], [6; 21]);
        let cases = [
            (cheat(&tb, &sigma, 3, &sigma), Verdict::Accept(M)),
            (cheat(&tb, &sigma, 4, &sigma), Verdict::Refuse),
            (cheat(&tb, &sigma, 2, &sigma), Verdict::Refuse),
            (cheat(&tb, &sigma, 3, &other), Verdict::Refuse),
        ];
        for (bytes, verdict) in cases {
            for set in (0u32..32).filter(|s| s.count_ones() >= 3) {
                let some: Vec<_> = (0..5).map(|j| given[j].filter(|_| set >> j & 1 == 1)).collect();
                assert_eq!(open(&tb, b"l", &some, &bytes, Reading::Plain), verdict);
            }
        }
    }
}
