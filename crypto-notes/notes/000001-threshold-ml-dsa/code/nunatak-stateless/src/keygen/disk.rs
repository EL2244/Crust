//! What a party of key generation keeps on disk, its byte form, and the tests that a restart makes on it.
//!
//! The head holds the version of the rules, pi, the party's number, the draw number, the note of a loss and the
//! purpose seed, under a digest of its own, so that a party whose other writes are damaged keeps its seed. The body
//! holds the names of the coordinators, the parts of peers, the mark, the commits and the final state. A digest of
//! head and body ends the bytes. A restart takes a disk only if both digests hold, the head names this version,
//! purpose and party, and its lists, bytes and signatures pass their tests again ([Disk::sound]). Parts and sets of
//! key tags rest on the digests alone.
use super::seeds::{
    self, Bytes, COMMITS, Certificate, DRAWS, Listed, Part, QUORUM, enough, put_list, read_list, signed,
};
use super::wire::{Signatures, distinct, put_sigs, put_values, read_replies, read_sigs};
use super::{STACK, key};
use crate::Abort;
use crate::bytes::Reader;
use crate::code::same;
use crate::oracle::{View, view_at};
use crate::params::PARTIES;
use crate::tags::{LASTING, TAG_BYTES, Tag};
use zeroize::{Zeroize, Zeroizing};

/// Bytes of the head before its digest.
const HEAD_FIELDS: usize = 4 + 64 + 3 + 64;
/// Bytes of the head.
pub const HEAD: usize = HEAD_FIELDS + 64;
/// The most coordinators that the callers can name for one purpose.
pub const NAMED: usize = 64;
/// Bytes of one set of key tags.
const SET_BYTES: usize = LASTING * TAG_BYTES;
/// More bytes than any disk takes beside its sets of key tags, so that encode takes its room at once.
const ROOM: usize = 1 << 18;

/// The mark: a list, the party's bytes of it and the certificate that it was shown.
pub struct Marked {
    /// The list.
    pub list: Listed,
    /// The party's contributions of the list.
    pub bytes: Bytes,
    /// The certificate.
    pub certificate: Certificate,
}

/// The list to which the party is bound, with its bytes of it and the Q commits.
pub struct Committed {
    /// The list.
    pub list: Listed,
    /// The party's contributions of the list.
    pub bytes: Bytes,
    /// Q commits of the list.
    pub commits: Signatures,
}

/// The rest of a final state, whose list and bytes are those of the commits: from these the party rebuilds its share
/// after a restart, and serves repairs.
pub struct Last {
    /// The public replies: the squares, the cubes, the cubes with v, and t.
    pub replies: Vec<Vec<u32>>,
    /// The party's own final signature, and those of others as they come.
    pub finals: Signatures,
    /// The key tags held: at [w][g] the set from giver g about W, empty where none is held; never replaced.
    pub tags: [[Vec<Tag>; 4]; 4],
    /// The digest of each set held, which a giver's hash is compared with.
    pub sums: [[Option<View>; 4]; 4],
    /// Whether a last delivery ended with these tags.
    pub finished: bool,
}

impl Drop for Last {
    fn drop(&mut self) {
        for w in 0..PARTIES {
            for g in 0..PARTIES {
                self.tags[w][g].zeroize();
            }
        }
        self.sums.zeroize();
    }
}

/// What a party keeps on disk. Each value is written before the reply that rests on it leaves: the purpose seed
/// before the hello, a part before a tag under its pair key, the mark before the commit, the commits before the first
/// point of the cubes, and the final state before the final signature.
pub struct Disk {
    /// The version of the rules.
    pub rules: u32,
    /// pi.
    pub purpose: View,
    /// The party.
    pub me: usize,
    /// The draw number of the purpose seed.
    pub draw: u8,
    /// Whether the party lost writes after it began, so that it signs no accept or commit until it is repaired.
    pub lost: bool,
    /// The purpose seed.
    pub sigma: [u8; 64],
    /// The names of the coordinators that the callers named.
    pub named: Vec<View>,
    /// The part of each peer that the party holds: the first of the highest draw that it was shown.
    pub parts: [Option<Part>; 4],
    /// The mark, which is never replaced.
    pub marked: Option<Box<Marked>>,
    /// The commits; from then on the party runs no other list.
    pub committed: Option<Box<Committed>>,
    /// The final state.
    pub last: Option<Box<Last>>,
}

impl Drop for Disk {
    fn drop(&mut self) {
        self.sigma.zeroize();
        wipe_parts(&mut self.parts);
    }
}

/// Zeroes the places of the parts of peers, the empty ones too.
pub fn wipe_parts(parts: &mut [Option<Part>; 4]) {
    parts.zeroize();
}

/// Appends the contributions that a list needs at the party, in the order of seeds::needed.
fn put_bytes(list: &Listed, me: usize, bytes: &Bytes, out: &mut Vec<u8>) {
    let need = seeds::needed(list, me);
    for k in 0..need.len() {
        out.extend_from_slice(&bytes.b[need[k].0][need[k].1]);
    }
}

/// Reads them.
fn read_bytes(list: &Listed, me: usize, r: &mut Reader) -> Result<Bytes, Abort> {
    let need = seeds::needed(list, me);
    let mut bytes = Bytes::default();
    for k in 0..need.len() {
        let mut b = r.key()?;
        bytes.put(need[k].0, need[k].1, &b);
        b.zeroize();
    }
    Ok(bytes)
}

/// The digest of the head's fields, under the version that they name.
fn head_digest(rules: u32, fields: &[u8]) -> View {
    view_at(rules, b"disk-head", fields)
}

/// The digest of head and body.
fn digest(rules: u32, bytes: &[u8]) -> View {
    view_at(rules, b"disk", bytes)
}

/// Reads a byte that is 0 or 1.
pub(super) fn read_flag(r: &mut Reader) -> Result<bool, Abort> {
    match r.byte()? {
        0 => Ok(false),
        1 => Ok(true),
        _ => Err(Abort::Malformed),
    }
}

impl Last {
    /// Appends the final state. The higher giver's set is left out if it has the digest of the lower giver's.
    fn put(&self, me: usize, out: &mut Vec<u8>) {
        for k in 0..self.replies.len() {
            put_values(&self.replies[k], out);
        }
        put_sigs(&self.finals, out);
        for w in 0..PARTIES {
            if w != me {
                let g = key::givers(me, w);
                self.put_set(w, g[0], out);
                match (&self.sums[w][g[0]], &self.sums[w][g[1]]) {
                    (Some(a), Some(b)) if same(a, b) => out.push(2),
                    _ => self.put_set(w, g[1], out),
                }
            }
        }
        out.push(self.finished as u8);
    }

    /// Appends 0 for no set, or 1, the set and its digest.
    fn put_set(&self, w: usize, g: usize, out: &mut Vec<u8>) {
        match &self.sums[w][g] {
            Some(sum) => {
                out.push(1);
                let mut bytes = key::tag_bytes(&self.tags[w][g]);
                out.extend_from_slice(&bytes);
                bytes.zeroize();
                out.extend_from_slice(sum);
            }
            None => out.push(0),
        }
    }

    /// Reads a final state.
    fn read(me: usize, r: &mut Reader) -> Result<Last, Abort> {
        let replies = read_replies(r)?;
        let mut last = Last {
            replies,
            finals: read_sigs(r)?,
            tags: crate::keys::no_key_tags(),
            sums: [[None; 4]; 4],
            finished: false,
        };
        last.read_sets(me, r)?;
        last.finished = read_flag(r)?;
        Ok(last)
    }

    /// Reads the sets about each W.
    fn read_sets(&mut self, me: usize, r: &mut Reader) -> Result<(), Abort> {
        for w in 0..PARTIES {
            if w != me {
                self.read_both(me, w, r)?;
            }
        }
        Ok(())
    }

    /// Reads the sets of both givers about W.
    fn read_both(&mut self, me: usize, w: usize, r: &mut Reader) -> Result<(), Abort> {
        let g = key::givers(me, w);
        self.read_set(w, g[0], g[0], r)?;
        self.read_set(w, g[1], g[0], r)
    }

    /// Reads the set of giver g. The form 2 takes the set of the lower giver, which must be there.
    fn read_set(&mut self, w: usize, g: usize, lower: usize, r: &mut Reader) -> Result<(), Abort> {
        match r.byte()? {
            0 => Ok(()),
            1 => {
                self.tags[w][g] = key::read_key_tags(r.take(SET_BYTES)?).ok_or(Abort::Malformed)?;
                self.sums[w][g] = Some(r.view()?);
                Ok(())
            }
            2 if self.sums[w][lower].is_some() => {
                self.tags[w][g] = self.tags[w][lower].clone();
                self.sums[w][g] = self.sums[w][lower];
                Ok(())
            }
            _ => Err(Abort::Malformed),
        }
    }

    /// Whether the party's own final signature is stored, each stored one is of another signer and verifies on the
    /// body that the stored replies give, an end rests on 2 f + 1 of them, and each set of key tags has its digest
    /// under kd.
    pub fn sound(&self, ids: &[Vec<u8>; 4], purpose: &View, me: usize, kd: &View, body: &[u8]) -> bool {
        let mut own = false;
        let mut ok = distinct(&self.finals) && (!self.finished || self.finals.len() >= QUORUM);
        for k in 0..self.finals.len() {
            own = own || self.finals[k].0 == me;
            ok = ok && signed(ids, purpose, self.finals[k].0, b"final", body, &self.finals[k].1);
        }
        for w in 0..PARTIES {
            for g in 0..PARTIES {
                if let Some(sum) = &self.sums[w][g] {
                    let mut bytes = key::tag_bytes(&self.tags[w][g]);
                    ok = ok && same(&key::tags_digest(kd, me, w, &bytes), sum);
                    bytes.zeroize();
                }
            }
        }
        own && ok
    }
}

impl Disk {
    /// A disk that holds a purpose seed alone.
    pub fn start(rules: u32, purpose: &View, me: usize, draw: u8, lost: bool, sigma: &[u8; 64]) -> Disk {
        Disk {
            rules,
            purpose: *purpose,
            me,
            draw,
            lost,
            sigma: *sigma,
            named: Vec::new(),
            parts: [None; 4],
            marked: None,
            committed: None,
            last: None,
        }
    }

    /// Lambda of the list that the party marked.
    pub fn mark(&self) -> Option<View> {
        match &self.marked {
            Some(m) => Some(seeds::list_digest(&self.purpose, &m.list)),
            None => None,
        }
    }

    /// Lambda of the list to which the commits bind the party.
    pub fn bound(&self) -> Option<View> {
        match &self.committed {
            Some(c) => Some(seeds::list_digest(&self.purpose, &c.list)),
            None => None,
        }
    }

    /// The disk as bytes, which hold secrets and are wiped when they drop.
    pub fn encode(&self) -> Zeroizing<Vec<u8>> {
        ct::wiped!(STACK, { Zeroizing::new(self.bytes()) })
    }

    /// The body of [Disk::encode].
    fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(ROOM + if self.last.is_some() { 6 * SET_BYTES } else { 0 });
        out.extend_from_slice(&self.rules.to_le_bytes());
        out.extend_from_slice(&self.purpose);
        out.push(self.me as u8);
        out.push(self.draw);
        out.push(self.lost as u8);
        out.extend_from_slice(&self.sigma);
        let head = head_digest(self.rules, &out);
        out.extend_from_slice(&head);
        out.push(self.named.len() as u8);
        for k in 0..self.named.len() {
            out.extend_from_slice(&self.named[k]);
        }
        for j in 0..PARTIES {
            if j != self.me {
                out.push(self.parts[j].is_some() as u8);
                if let Some(x) = &self.parts[j] {
                    out.push(x.draw);
                    out.extend_from_slice(&x.p);
                }
            }
        }
        out.push(self.marked.is_some() as u8);
        if let Some(m) = &self.marked {
            put_list(&m.list, &mut out);
            put_bytes(&m.list, self.me, &m.bytes, &mut out);
            m.certificate.put(&mut out);
        }
        out.push(self.committed.is_some() as u8);
        if let Some(c) = &self.committed {
            put_list(&c.list, &mut out);
            put_bytes(&c.list, self.me, &c.bytes, &mut out);
            put_sigs(&c.commits, &mut out);
        }
        out.push(self.last.is_some() as u8);
        if let Some(last) = &self.last {
            last.put(self.me, &mut out);
        }
        let digest = digest(self.rules, &out);
        out.extend_from_slice(&digest);
        out
    }

    /// The head of stored bytes, as a disk with nothing else, or Abort::Key if its digest fails or a field is out of
    /// its range. The bytes after the head are not read. The value lies in a box, so that a move leaves no copy of it.
    pub fn head(bytes: &[u8]) -> Result<Box<Disk>, Abort> {
        ct::wiped!(STACK, { Disk::read_head(bytes) })
    }

    /// The body of [Disk::head].
    fn read_head(bytes: &[u8]) -> Result<Box<Disk>, Abort> {
        if bytes.len() < HEAD {
            return Err(Abort::Key);
        }
        let rules = u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]);
        if !same(&head_digest(rules, &bytes[..HEAD_FIELDS]), &bytes[HEAD_FIELDS..HEAD]) {
            return Err(Abort::Key);
        }
        let (me, draw, lost) = (bytes[68] as usize, bytes[69], bytes[70]);
        if me >= PARTIES || draw >= DRAWS || lost > 1 {
            return Err(Abort::Key);
        }
        let mut disk = Box::new(Disk::start(rules, &[0; 64], me, draw, lost == 1, &[0; 64]));
        disk.purpose.copy_from_slice(&bytes[4..68]);
        disk.sigma.copy_from_slice(&bytes[71..HEAD_FIELDS]);
        Ok(disk)
    }

    /// A disk from its bytes, in a box, or Abort::Key if a digest fails or the bytes do not have the form.
    pub fn decode(bytes: &[u8]) -> Result<Box<Disk>, Abort> {
        ct::wiped!(STACK, { Disk::read(bytes) })
    }

    /// The body of [Disk::decode].
    fn read(bytes: &[u8]) -> Result<Box<Disk>, Abort> {
        let mut disk = Disk::read_head(bytes)?;
        if bytes.len() < HEAD + 64 {
            return Err(Abort::Key);
        }
        let end = bytes.len() - 64;
        if !same(&digest(disk.rules, &bytes[..end]), &bytes[end..]) {
            return Err(Abort::Key);
        }
        match disk.read_body(&bytes[HEAD..end]) {
            Ok(()) => Ok(disk),
            Err(_) => Err(Abort::Key),
        }
    }

    /// Reads the body, which must fill the bytes.
    fn read_body(&mut self, body: &[u8]) -> Result<(), Abort> {
        let mut r = Reader::new(body);
        self.read_names(&mut r)?;
        self.read_parts(&mut r)?;
        if read_flag(&mut r)? {
            let list = read_list(&mut r)?;
            let bytes = read_bytes(&list, self.me, &mut r)?;
            self.marked = Some(Box::new(Marked { list, bytes, certificate: Certificate::read(&mut r)? }));
        }
        if read_flag(&mut r)? {
            let list = read_list(&mut r)?;
            let bytes = read_bytes(&list, self.me, &mut r)?;
            self.committed = Some(Box::new(Committed { list, bytes, commits: read_sigs(&mut r)? }));
        }
        if read_flag(&mut r)? {
            self.last = Some(Box::new(Last::read(self.me, &mut r)?));
        }
        if r.done() { Ok(()) } else { Err(Abort::Malformed) }
    }

    /// Reads the names of coordinators.
    fn read_names(&mut self, r: &mut Reader) -> Result<(), Abort> {
        let count = r.byte()? as usize;
        if count > NAMED {
            return Err(Abort::Malformed);
        }
        for _ in 0..count {
            self.named.push(r.view()?);
        }
        Ok(())
    }

    /// Reads the parts of peers.
    fn read_parts(&mut self, r: &mut Reader) -> Result<(), Abort> {
        for j in 0..PARTIES {
            if j != self.me {
                self.read_part(j, r)?;
            }
        }
        Ok(())
    }

    /// Reads a flag, and the part of peer j if the flag is 1.
    fn read_part(&mut self, j: usize, r: &mut Reader) -> Result<(), Abort> {
        if read_flag(r)? {
            self.parts[j] = Some(Part { draw: r.byte()?, p: r.key()? });
        }
        Ok(())
    }

    /// Whether each part has a draw number in range, and the mark and the commits pass their tests again: the list is
    /// valid, each byte matches its table, and the certificate or the Q commits hold on the list.
    /// A final state needs commits, whose list and bytes it uses; [Last::sound] tests the rest of it.
    pub fn sound(&self, ids: &[Vec<u8>; 4]) -> bool {
        let pi = &self.purpose;
        let mut ok = self.last.is_none() || self.committed.is_some();
        for j in 0..PARTIES {
            if let Some(x) = &self.parts[j] {
                ok = ok && x.draw < DRAWS;
            }
        }
        if let Some(m) = &self.marked {
            ok = ok
                && seeds::list_valid(ids, pi, &m.list)
                && seeds::holds(pi, &m.list, self.me, &m.bytes)
                && m.certificate.valid(ids, pi, &self.named, &seeds::list_digest(pi, &m.list));
        }
        if let Some(c) = &self.committed {
            ok = ok
                && seeds::list_valid(ids, pi, &c.list)
                && seeds::holds(pi, &c.list, self.me, &c.bytes)
                && enough(ids, pi, &c.commits, b"commit", &seeds::list_digest(pi, &c.list), COMMITS);
        }
        ok
    }
}
