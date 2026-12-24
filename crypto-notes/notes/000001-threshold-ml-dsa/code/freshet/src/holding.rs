//! What a party keeps of a session, and its two votes.
use crate::notarization::Opened;
use crate::setting::{LOCKS, POLY_LEN, Setting};
use crate::table::Table;
use crate::{Abort, Digest, label};
use mldsa::Poly;
use mldsa::encode::{pack, unpack};
use mldsa::ring::{add, add_assign, multiply_out, ntt, reduce_once};
use nilas::commit::digest_from;
use quorum_lock::field::{BYTES, Elem, ZERO, decode, encode, mul_add, scale_add};
use zeroize::{Zeroize, Zeroizing};

/// The bytes before the shares of the keys: the party, the digest of the table and a secret seed.
const HEAD: usize = 1 + 64 + 32;
/// The mark of a plain vote.
const PLAIN: Digest = [0xff; 64];
/// No mark.
const BLANK: Digest = [0; 64];

type Secret = Zeroizing<Vec<Elem>>;

/// The secret state of one party. The marks live in memory, so across restarts the caller's record of votes keeps
/// the rule of one notarize vote for each view.
pub struct Holding {
    me: usize,
    tab: Digest,
    bytes: Zeroizing<Vec<u8>>,
    /// The transforms of the shares of each key.
    keys: Zeroizing<Vec<Poly>>,
    records: usize,
    first: Vec<Digest>,
    second: Vec<Digest>,
}

/// Appends secret values mod q, 256 at a time, through buffers that are wiped.
pub fn put_share(out: &mut Vec<u8>, values: &[u32]) {
    let mut p = [0; 256];
    let mut row = [0; POLY_LEN];
    for g in 0..values.len() / 256 {
        p.copy_from_slice(&values[256 * g..256 * (g + 1)]);
        pack(&p, 23, &mut row, 0);
        out.extend_from_slice(&row);
    }
    p.zeroize();
    row.zeroize();
}

/// Appends elements of the field.
pub fn put_elements(out: &mut Vec<u8>, elements: &[Elem]) {
    for k in 0..elements.len() {
        encode(&elements[k], out);
    }
}

/// The polynomial at place at, mod q.
fn poly_at(bytes: &[u8], at: usize) -> Poly {
    let mut raw = unpack(bytes, at, 23);
    let mut p = [0; 256];
    for j in 0..256 {
        p[j] = reduce_once(raw[j]);
    }
    raw.zeroize();
    p
}

/// The first part plus the multipliers times the second and third, for three parts of one length.
fn mix(parts: &[Elem], alpha: &[Elem; 2]) -> Vec<Elem> {
    let len = parts.len() / 3;
    let mut out = Vec::with_capacity(len);
    for k in 0..len {
        out.push(mul_add(&parts[2 * len + k], &alpha[1], &mul_add(&parts[len + k], &alpha[0], &parts[k])));
    }
    out
}

/// The weighted sum of the values of a column.
pub fn carry(column: &[Elem], weights: &[u32]) -> Elem {
    let mut sum = ZERO;
    for b in 0..weights.len() {
        sum = scale_add(&column[b], weights[b], &sum);
    }
    sum
}

impl Holding {
    /// The head of a holding. The records follow it: for each view four rows, four columns at the base and the share
    /// of the nonce. The shares of the keys hold 256 values for each group.
    pub fn head(me: usize, tab: &Digest, seed: &[u8; 32], keys: &[u32]) -> Zeroizing<Vec<u8>> {
        let mut out = Zeroizing::new(Vec::with_capacity(HEAD + POLY_LEN * (keys.len() / 256)));
        out.push(me as u8);
        out.extend_from_slice(tab);
        out.extend_from_slice(seed);
        put_share(&mut out, keys);
        out
    }

    /// Reads a holding that belongs to this table. Callers load through [crate::stored].
    pub(crate) fn load(table: &Table, bytes: Zeroizing<Vec<u8>>) -> Result<Holding, Abort> {
        ct::wiped!(16384, {
            let s = &table.setting;
            let records = HEAD + s.share_len() * table.keys.len();
            if bytes.len() != records + s.record_len() * table.terms.views {
                return Err(Abort::Malformed);
            }
            let me = ct::open(bytes[0]) as usize;
            let tab = ct::open(digest_from(&bytes, 1));
            if me == 0 || me > s.n {
                return Err(Abort::Malformed);
            }
            if tab != table.tab {
                return Err(Abort::Table);
            }
            let mut keys = Zeroizing::new(Vec::with_capacity(s.groups * table.keys.len()));
            for g in 0..s.groups * table.keys.len() {
                keys.push(poly_at(&bytes, HEAD + POLY_LEN * g));
                ntt(&mut keys[g]);
            }
            let views = table.terms.views;
            Ok(Holding {
                me,
                tab,
                bytes,
                keys,
                records,
                first: vec![BLANK; views],
                second: vec![BLANK; views],
            })
        })
    }

    /// The bytes with no check, which do not load again.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The number of the party.
    pub fn me(&self) -> usize {
        self.me
    }

    fn elements(&self, at: usize, count: usize) -> Result<Secret, Abort> {
        match decode(&self.bytes, at, count) {
            Some(elements) => Ok(Zeroizing::new(elements)),
            None => Err(Abort::Malformed),
        }
    }

    /// The rows and columns of count polynomials, from number from on.
    fn parts(&self, s: &Setting, place: usize, from: usize, count: usize) -> Result<(Secret, Secret), Abort> {
        let at = self.records + s.record_len() * place;
        let rows = self.elements(at + s.row_len() * from, (s.f + 1) * count)?;
        Ok((rows, self.elements(at + s.row_len() * LOCKS + BYTES * s.t * from, s.t * count)?))
    }

    /// Check, spice, row and tags, with room for a share, and the value of the column at X = 0.
    fn ballot(
        &self,
        table: &Table,
        lock: u8,
        dig: &Digest,
        row: &[Elem],
        column: &[Elem],
    ) -> (Vec<u8>, Elem) {
        let me = self.me as u8;
        let key = carry(column, &table.extend[0]);
        let spice = label::spice(&self.bytes[65..HEAD], lock, dig);
        let mut out = Vec::with_capacity(table.setting.second_len());
        let mut check = label::check(dig, lock, me, &key);
        out.extend_from_slice(&check);
        check.zeroize();
        out.extend_from_slice(&spice);
        put_elements(&mut out, row);
        let mut next = 0;
        for j in 1..table.setting.n + 1 {
            let mut value = carry(column, &table.extend[j]);
            if table.extend[j].is_empty() {
                value = column[next];
                next += 1;
            }
            out.extend_from_slice(&label::tag(dig, lock, &spice, me, j as u8, &value));
            value.zeroize();
        }
        (out, key)
    }

    /// Notes a plain notarize vote before it is cast, after which no row of the first lock leaves in this view.
    pub fn pass(&mut self, table: &Table, view: u64) -> Result<(), Abort> {
        if self.tab != table.tab {
            return Err(Abort::Table);
        }
        match table.terms.place(view) {
            Ok(place) => mark(&mut self.first, place, &PLAIN),
            Err(_) => Ok(()),
        }
    }

    /// The same for a plain finalize vote and the second lock.
    pub fn pass_final(&mut self, table: &Table, view: u64) -> Result<(), Abort> {
        if self.tab != table.tab {
            return Err(Abort::Table);
        }
        match table.terms.place(view) {
            Ok(place) => mark(&mut self.second, place, &PLAIN),
            Err(_) => Ok(()),
        }
    }

    /// Step V1 without the signature. To give the message is to approve it. The party then signs
    /// [crate::notarization::statement] on the first 32 bytes.
    pub fn notarize(&mut self, table: &Table, message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(8192, {
            if self.tab != table.tab {
                return Err(Abort::Table);
            }
            let place = table.place(table.terms.view_of(message)?)?;
            let dig = label::digest(&self.tab, message);
            let (rows, columns) = self.parts(&table.setting, place, 0, 3)?;
            mark(&mut self.first, place, &dig)?;
            let alpha = label::multipliers(&dig);
            let column = Zeroizing::new(mix(&columns, &alpha));
            let row = Zeroizing::new(mix(&rows, &alpha));
            let (out, mut key) = self.ballot(table, 0, &dig, &row, &column);
            key.zeroize();
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Appends the share of the response under the pad.
    fn respond(&self, table: &Table, place: usize, c: &Poly, pad: &mut [u32], out: &mut Vec<u8>) {
        let s = &table.setting;
        let at = self.records + s.record_len() * (place + 1) - s.share_len();
        let mut hat = *c;
        ntt(&mut hat);
        for g in 0..s.groups {
            let mut z = multiply_out(&hat, &self.keys[s.groups * (place / table.terms.span) + g]);
            let mut y = poly_at(&self.bytes, at + POLY_LEN * g);
            add_assign(&mut z, &y);
            for j in 0..256 {
                pad[256 * g + j] = add(pad[256 * g + j], z[j]);
            }
            y.zeroize();
            z.zeroize();
        }
        put_share(out, pad);
    }

    /// Step V3, on a notarization that passed. To give the message is to consent to its finality. A nonce answers one
    /// challenge.
    pub fn finalize(&mut self, table: &Table, message: &[u8], opened: &Opened) -> Result<Vec<u8>, Abort> {
        ct::wiped!(32768, {
            if self.tab != table.tab {
                return Err(Abort::Table);
            }
            if opened.message[..] != *message {
                return Err(Abort::Message);
            }
            let challenge = opened.challenge(table)?;
            let (row, column) = self.parts(&table.setting, challenge.place, 3, 1)?;
            mark(&mut self.second, challenge.place, &challenge.mu)?;
            let (mut out, mut key) = self.ballot(table, 1, &opened.dig, &row, &column);
            let mut pad = label::pad(&opened.dig, self.me as u8, &key, 256 * table.setting.groups);
            key.zeroize();
            self.respond(table, challenge.place, &challenge.c, &mut pad, &mut out);
            pad.zeroize();
            ct::open_slice(&out);
            Ok(out)
        })
    }
}

/// Sets the mark of a view, or passes if it is set to the same value.
fn mark(marks: &mut [Digest], place: usize, value: &Digest) -> Result<(), Abort> {
    if marks[place] != BLANK && marks[place] != *value {
        return Err(Abort::Voted);
    }
    marks[place] = *value;
    Ok(())
}
