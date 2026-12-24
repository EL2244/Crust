//! The bytes of entries, records and stored boards.
//!
//! Numbers are big-endian, but for the sets in entries. A length takes seven bits a byte, low bits first, in its
//! shortest form, and a value that may be absent follows a flag. These are the forms of Commonware's codec.

use crate::board::{
    Board, COVER, ENTRIES, Entry, Parties, Place, Post, Record, Roots, SKIPPED, Session, Stage, max_entry,
};
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, Read, Write};
use std::sync::Arc;
use varve::{
    Setup,
    setup::MAX_PARTIES,
    wire::{DIGEST, Digest, SIGNATURE, digest_at, key_at},
};

fn put_length(out: &mut Vec<u8>, len: usize) {
    let mut rest = len;
    while rest >= 128 {
        out.push(rest as u8 | 128);
        rest >>= 7;
    }
    out.push(rest as u8);
}

fn put_string(out: &mut Vec<u8>, bytes: &[u8]) {
    put_length(out, bytes.len());
    out.extend_from_slice(bytes);
}

fn put_digest(out: &mut Vec<u8>, digest: &Option<Digest>) {
    match digest {
        Some(digest) => {
            out.push(1);
            out.extend_from_slice(digest);
        }
        None => out.push(0),
    }
}

fn put_roots(out: &mut Vec<u8>, roots: &Roots) {
    put_digest(out, &roots.table);
    out.extend_from_slice(&roots.size.to_be_bytes());
    put_digest(out, &roots.keys);
}

fn put_entry(out: &mut Vec<u8>, entry: &Entry) {
    entry.fields(out);
    if let Entry::Root { cover, .. } = entry {
        put_string(out, cover);
    }
    put_string(out, entry.signature());
}

fn put_seeds(out: &mut Vec<u8>, seeds: &[[u8; 32]]) {
    put_length(out, seeds.len());
    for i in 0..seeds.len() {
        out.extend_from_slice(&seeds[i]);
    }
}

fn put_entries(out: &mut Vec<u8>, entries: &[Entry]) {
    put_length(out, entries.len());
    for i in 0..entries.len() {
        put_entry(out, &entries[i]);
    }
}

fn put_place(out: &mut Vec<u8>, at: &Place) {
    out.push(at.post.step);
    out.extend_from_slice(&at.post.size.to_be_bytes());
    out.extend_from_slice(&at.post.digest);
    out.extend_from_slice(&at.heads.to_be_bytes());
    out.extend_from_slice(&at.owed.to_be_bytes());
    match &at.show {
        Some((size, digest)) => {
            out.push(1);
            out.extend_from_slice(&size.to_be_bytes());
            out.extend_from_slice(digest);
        }
        None => out.push(0),
    }
    out.extend_from_slice(&at.bundles.to_be_bytes());
}

fn put_places(out: &mut Vec<u8>, steps: &[u8], posts: &[Option<Place>]) {
    for i in 0..posts.len() {
        out.push(steps[i]);
        match &posts[i] {
            Some(at) => {
                out.push(1);
                put_place(out, at);
            }
            None => out.push(0),
        }
    }
}

fn put_session(out: &mut Vec<u8>, session: &Session) {
    out.extend_from_slice(&session.round.to_be_bytes());
    out.extend_from_slice(&session.named.to_be_bytes());
    out.push(session.stage as u8);
    out.extend_from_slice(&session.since.to_be_bytes());
    out.extend_from_slice(&session.participants.to_be_bytes());
    out.extend_from_slice(&session.readers.to_be_bytes());
    put_roots(out, &session.roots);
    put_places(out, &session.steps, &session.posts);
}

/// Whether `len` bytes are left from this place, which lies within the bytes.
fn left(bytes: &[u8], at: usize, len: usize) -> bool {
    bytes.len() - at >= len
}

/// The N bytes from this place, which are there.
fn fixed<const N: usize>(bytes: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&bytes[at..at + N]);
    out
}

/// A length of three bytes at most, which hold each length that these forms allow, and the place after it.
fn length(bytes: &[u8], at: usize) -> Option<(usize, usize)> {
    if !left(bytes, at, 1) {
        return None;
    }
    let first = usize::from(bytes[at]);
    if first < 128 {
        return Some((first, at + 1));
    }
    if !left(bytes, at, 2) || bytes[at + 1] == 0 {
        return None;
    }
    let second = usize::from(bytes[at + 1]);
    if second < 128 {
        return Some((first - 128 + 128 * second, at + 2));
    }
    if !left(bytes, at, 3) || bytes[at + 2] == 0 || bytes[at + 2] >= 128 {
        return None;
    }
    Some((first - 128 + 128 * (second - 128) + 16384 * usize::from(bytes[at + 2]), at + 3))
}

fn string(bytes: &Bytes, at: usize, least: usize, most: usize) -> Option<(Bytes, usize)> {
    let (len, from) = length(bytes, at)?;
    if len < least || len > most || !left(bytes, from, len) {
        return None;
    }
    Some((bytes.slice(from..from + len), from + len))
}

/// A flag, if the `len` bytes that it announces follow.
fn flag(bytes: &[u8], at: usize, len: usize) -> Option<bool> {
    if !left(bytes, at, 1) || bytes[at] > 1 || (bytes[at] == 1 && !left(bytes, at + 1, len)) {
        None
    } else {
        Some(bytes[at] == 1)
    }
}

fn digest(bytes: &[u8], at: usize) -> Option<(Option<Digest>, usize)> {
    if flag(bytes, at, DIGEST)? {
        Some((Some(digest_at(bytes, at + 1)), at + 1 + DIGEST))
    } else {
        Some((None, at + 1))
    }
}

fn roots(bytes: &[u8], at: usize) -> Option<(Roots, usize)> {
    let (table, at) = digest(bytes, at)?;
    if !left(bytes, at, 4) {
        return None;
    }
    let (keys, end) = digest(bytes, at + 4)?;
    Some((Roots { table, size: u32::from_be_bytes(fixed(bytes, at)), keys }, end))
}

fn post(bytes: &[u8], at: usize) -> Post {
    Post { step: bytes[at], size: u32::from_be_bytes(fixed(bytes, at + 1)), digest: digest_at(bytes, at + 5) }
}

fn set(bytes: &[u8], at: usize) -> Parties {
    Parties::from_le_bytes(fixed(bytes, at))
}

fn root(bytes: &Bytes, at: usize) -> Option<(Entry, usize)> {
    if !left(bytes, at, 1 + DIGEST) {
        return None;
    }
    let (cover, next) = string(bytes, at + 1 + DIGEST, 0, COVER)?;
    let (proof, end) = string(bytes, next, 0, max_entry(MAX_PARTIES))?;
    Some((Entry::Root { root: digest_at(bytes, at + 1), cover, proof }, end))
}

/// The bytes before the signature, in an entry of the kinds 0 to 3.
fn fields(kind: u8) -> usize {
    match kind {
        0 => 10 + DIGEST,
        1 => 37,
        2 => 9 + DIGEST,
        _ => 21,
    }
}

/// The entry of such a kind whose fields stand at this place.
fn signed(bytes: &[u8], at: usize, signature: Bytes) -> Entry {
    let (round, j) = (u16::from_be_bytes(fixed(bytes, at + 1)), u16::from_be_bytes(fixed(bytes, at + 3)));
    match bytes[at] {
        0 => Entry::Post { round, sender: j, post: post(bytes, at + 5), signature },
        1 => Entry::Heads {
            round,
            reader: j,
            heads: set(bytes, at + 5),
            parts: set(bytes, at + 21),
            signature,
        },
        2 => {
            let size = u32::from_be_bytes(fixed(bytes, at + 5));
            Entry::Show { round, sender: j, size, digest: digest_at(bytes, at + 9), signature }
        }
        _ => Entry::Bundles { round, reader: j, bundles: set(bytes, at + 5), signature },
    }
}

/// The entry at this place, and the place after it.
fn entry(bytes: &Bytes, at: usize) -> Option<(Entry, usize)> {
    if !left(bytes, at, 1) || bytes[at] > 4 {
        return None;
    }
    if bytes[at] == 4 {
        return root(bytes, at);
    }
    let fields = fields(bytes[at]);
    if !left(bytes, at, fields) {
        return None;
    }
    let (signature, end) = string(bytes, at + fields, SIGNATURE, SIGNATURE)?;
    Some((signed(bytes, at, signature), end))
}

fn seeds(bytes: &[u8], at: usize) -> Option<(Vec<[u8; 32]>, usize)> {
    let (count, from) = length(bytes, at)?;
    if count > SKIPPED as usize + 1 || !left(bytes, from, 32 * count) {
        return None;
    }
    let mut seeds = Vec::new();
    for i in 0..count {
        seeds.push(key_at(bytes, from + 32 * i));
    }
    Some((seeds, from + 32 * count))
}

fn entries(bytes: &Bytes, at: usize) -> Option<Vec<Entry>> {
    let (count, mut at) = length(bytes, at)?;
    if count > ENTRIES {
        return None;
    }
    let (mut entries, mut valid) = (Vec::new(), true);
    for _ in 0..count {
        if valid {
            match entry(bytes, at) {
                Some((entry, end)) => {
                    entries.push(entry);
                    at = end;
                }
                None => valid = false,
            }
        }
    }
    if valid { Some(entries) } else { None }
}

fn wide(bytes: &[u8], at: usize) -> Parties {
    Parties::from_be_bytes(fixed(bytes, at))
}

fn place(bytes: &[u8], at: usize) -> Option<(Place, usize)> {
    let shown = at + 5 + DIGEST + 32;
    if !left(bytes, at, 5 + DIGEST + 32) {
        return None;
    }
    let (show, next) = if flag(bytes, shown, 4 + DIGEST)? {
        let size = u32::from_be_bytes(fixed(bytes, shown + 1));
        (Some((size, digest_at(bytes, shown + 5))), shown + 5 + DIGEST)
    } else {
        (None, shown + 1)
    };
    if !left(bytes, next, 16) {
        return None;
    }
    let (heads, owed) = (wide(bytes, shown - 32), wide(bytes, shown - 16));
    Some((Place { post: post(bytes, at), heads, owed, show, bundles: wide(bytes, next) }, next + 16))
}

/// The last step and the post of one party.
fn party(bytes: &[u8], at: usize) -> Option<(u8, Option<Place>, usize)> {
    if !left(bytes, at, 1) {
        return None;
    }
    if flag(bytes, at + 1, 0)? {
        let (place, end) = place(bytes, at + 2)?;
        Some((bytes[at], Some(place), end))
    } else {
        Some((bytes[at], None, at + 2))
    }
}

/// The steps and posts of n parties, which end the bytes.
fn parties(bytes: &[u8], from: usize, n: usize) -> Option<(Vec<u8>, Vec<Option<Place>>)> {
    let (mut steps, mut posts, mut at, mut valid) = (Vec::new(), Vec::new(), from, true);
    for _ in 0..n {
        if valid {
            match party(bytes, at) {
                Some((step, post, end)) => {
                    steps.push(step);
                    posts.push(post);
                    at = end;
                }
                None => valid = false,
            }
        }
    }
    if valid && at == bytes.len() { Some((steps, posts)) } else { None }
}

fn stage(number: u8) -> Option<Stage> {
    match number {
        0 => Some(Stage::Posts),
        1 => Some(Stage::Heads),
        2 => Some(Stage::Shows),
        3 => Some(Stage::Bundles),
        _ => None,
    }
}

fn session(bytes: &[u8], at: usize, setup: &Arc<Setup>) -> Option<Session> {
    if !left(bytes, at, 45) {
        return None;
    }
    let stage = stage(bytes[at + 4])?;
    let (roots, next) = roots(bytes, at + 45)?;
    let (steps, posts) = parties(bytes, next, setup.n)?;
    Some(Session {
        setup: setup.clone(),
        round: u16::from_be_bytes(fixed(bytes, at)),
        stage,
        since: u64::from_be_bytes(fixed(bytes, at + 5)),
        participants: wide(bytes, at + 13),
        steps,
        posts,
        readers: wide(bytes, at + 29),
        named: u16::from_be_bytes(fixed(bytes, at + 2)),
        roots,
        closed: None,
    })
}

impl Entry {
    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_entry(&mut out, self);
        out
    }

    /// The entry that these bytes are.
    pub fn from_bytes(bytes: &Bytes) -> Option<Entry> {
        let (entry, end) = entry(bytes, 0)?;
        if end == bytes.len() { Some(entry) } else { None }
    }
}

impl Record {
    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = self.view.to_be_bytes().to_vec();
        out.extend_from_slice(&self.parent.to_be_bytes());
        put_seeds(&mut out, &self.seeds);
        put_roots(&mut out, &self.next);
        put_entries(&mut out, &self.entries);
        out
    }

    /// The record with which these bytes begin.
    pub fn from_head(bytes: &Bytes) -> Option<Record> {
        if !left(bytes, 0, 16) {
            return None;
        }
        let (view, parent) = (u64::from_be_bytes(fixed(bytes, 0)), u64::from_be_bytes(fixed(bytes, 8)));
        if parent == u64::MAX {
            return None;
        }
        let (seeds, at) = seeds(bytes, 16)?;
        let (next, at) = roots(bytes, at)?;
        Some(Record { view, parent, seeds, next, entries: entries(bytes, at)? })
    }
}

impl Board {
    /// The board as it is stored, with no counted posts.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        put_roots(&mut out, &self.running);
        if let Some(session) = &self.session {
            put_session(&mut out, session);
        }
        out
    }

    /// A stored board. Its session is read only under a set-up.
    pub fn from_bytes(bytes: &[u8], setup: Option<&Arc<Setup>>) -> Option<Board> {
        let (running, at) = roots(bytes, 0)?;
        match setup {
            Some(setup) if at < bytes.len() => {
                Some(Board { running, session: Some(session(bytes, at, setup)?) })
            }
            _ => Some(Board { running, session: None }),
        }
    }
}

impl Write for Entry {
    fn write(&self, buf: &mut impl BufMut) {
        buf.put_slice(&self.to_bytes());
    }
}

impl EncodeSize for Entry {
    fn encode_size(&self) -> usize {
        self.size()
    }
}

/// An entry ends its message, so it takes all the bytes that are left.
impl Read for Entry {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let bytes = buf.try_take_owned(buf.remaining()).map_err(|_| Error::EndOfBuffer)?;
        Entry::from_bytes(&bytes).ok_or(Error::Invalid("Entry", "form"))
    }
}
