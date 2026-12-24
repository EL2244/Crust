//! The public side of key generation, which parties and the coordinator share: entries, views, and the tests that need
//! no secret.
use super::describe::Description;
use super::describe::identity_verify;
use super::piece::image_len;
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::ext;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::frame::hk;
use crate::frame::hr;
use crate::pack::join;
use crate::params::Row;
use crate::rows::matrix_seed;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;
use mldsa::Poly;
use mldsa::encode::unpack;
use mldsa::verify::reduced;

/// What one party contributes to a round: its entry and, in round 2, its signature.
pub(crate) struct Listed {
    pub entry: Vec<u8>,
    pub sig: Vec<u8>,
}

/// The entries of a run so far, and the views that hash them.
pub(crate) struct Transcript {
    pub d: Description,
    /// The open round, from 1 to 4, then 5 for the certification.
    pub round: u16,
    /// The views 0 to round - 1.
    pub views: Vec<Digest>,
    /// The entries of each closed round, by party.
    entries: Vec<Vec<Listed>>,
    pub rho: [u8; 32],
    pub sid: Digest,
    /// The public data of the key, after round 4.
    pub public: Vec<u8>,
}

/// Bytes of the identifiers that party j of t lists in round 3.
pub(crate) fn ids_len(t: Party, j: Party) -> usize {
    64 * usize::from(t - j + 1)
}
/// Bytes of the entry of party j in round k.
fn entry_len(row: &Row, k: u16, j: Party) -> usize {
    let t = row.t as Party;
    let above = usize::from(t - j);
    match k {
        1 => 96 + 64 * above,
        2 => KEM + 32,
        3 => 64 * above + ids_len(t, j) + 64 + image_len(row),
        _ => 48,
    }
}
/// A failed test on signed values names the least party that fails it.
fn require(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}
/// A failed test on other values names nobody, since the network or the coordinator can change them.
pub(crate) fn nobody(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Nobody) }
}
/// j if it is the first to fail.
pub(crate) fn first(failed: Party, j: Party, passes: bool) -> Party {
    if failed == 0 && !passes { j } else { failed }
}
fn total(lens: &[usize]) -> usize {
    let mut sum = 0;
    for a in 0..lens.len() {
        sum += lens[a];
    }
    sum
}
fn parts(b: &[u8], lens: &[usize]) -> Vec<Vec<u8>> {
    let (mut out, mut at) = (Vec::new(), 0);
    for a in 0..lens.len() {
        let end = at + lens[a];
        out.push(b[at..end].to_vec());
        at = end;
    }
    out
}
/// The parts of b with the given lengths, which must fill it.
pub(crate) fn split(b: &[u8], lens: &[usize]) -> Result<Vec<Vec<u8>>, Abort> {
    if total(lens) == b.len() { Ok(parts(b, lens)) } else { Err(Abort::Malformed) }
}
/// The strings of a list, one after the other.
pub(crate) fn concat(list: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        out.extend_from_slice(&list[a]);
    }
    out
}
fn entry_digest(entry: &[u8]) -> Digest {
    hk(b"entry").part(entry).public()
}
fn entry_digests(listed: &[Listed]) -> Vec<u8> {
    let mut out = Vec::new();
    for a in 0..listed.len() {
        out.extend_from_slice(&entry_digest(&listed[a].entry));
    }
    out
}
/// The least party whose key of ML-KEM fails its check, or 0 (V4).
fn invalid_key(listed: &[Listed]) -> Party {
    let mut failed = 0;
    for a in 0..listed.len() {
        failed = first(failed, a as Party + 1, ext::kem_valid(&listed[a].entry[..KEM]));
    }
    failed
}
/// The k polynomials of a packed image, whose values may pass q.
pub(crate) fn unpacked(b: &[u8], k: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(k);
    for l in 0..k {
        out.push(unpack(b, 736 * l, 23));
    }
    out
}
/// Whether an opened string starts with 64 zero bytes.
fn zeros(string: &[u8]) -> bool {
    same(&string[..64], &[0; 64])
}
/// Whether the image in an opened string has no value of q or more.
fn narrow(string: &[u8], k: usize) -> bool {
    reduced(&unpacked(&string[64..], k), k)
}
/// The least party whose opened string lacks its 64 zero bytes, or 0.
fn unopened(strings: &[Vec<u8>]) -> Party {
    let mut failed = 0;
    for a in 0..strings.len() {
        failed = first(failed, a as Party + 1, zeros(&strings[a]));
    }
    failed
}
/// The least party whose image has a value of q or more, or 0.
fn too_wide(strings: &[Vec<u8>], k: usize) -> Party {
    let mut failed = 0;
    for a in 0..strings.len() {
        failed = first(failed, a as Party + 1, narrow(&strings[a], k));
    }
    failed
}

impl Transcript {
    pub(crate) fn new(d: Description) -> Self {
        let mut views = Vec::new();
        views.push(d.pid);
        Self { d, round: 1, views, entries: Vec::new(), rho: [0; 32], sid: [0; 64], public: Vec::new() }
    }
    /// The latest view.
    pub(crate) fn view(&self) -> &Digest {
        &self.views[self.views.len() - 1]
    }
    /// The name of the description, rho, sid and all views.
    pub(crate) fn fixed(&self) -> Vec<u8> {
        let mut out = join(&join(&self.d.pid, &self.rho), &self.sid);
        for a in 0..self.views.len() {
            out.extend_from_slice(&self.views[a]);
        }
        out
    }
    /// The entry of party j in a closed round k.
    pub(crate) fn entry(&self, k: usize, j: Party) -> &[u8] {
        &self.entries[k - 1][usize::from(j) - 1].entry
    }
    /// Bytes of a signature in the open round.
    fn sig_len(&self) -> usize {
        if self.round == 2 { SIGNATURE } else { 0 }
    }
    /// Bytes of the entry of party j in the open round, with its signature.
    pub(crate) fn listed_len(&self, j: Party) -> usize {
        entry_len(&self.d.row, self.round, j) + self.sig_len()
    }
    /// The same for each party below end.
    pub(crate) fn listed_lens(&self, end: Party) -> Vec<usize> {
        let mut out = Vec::new();
        for j in 1..end {
            out.push(self.listed_len(j));
        }
        out
    }
    /// An entry and its signature, from bytes of their length.
    fn listed(&self, x: &[u8]) -> Listed {
        let at = x.len() - self.sig_len();
        Listed { entry: x[..at].to_vec(), sig: x[at..].to_vec() }
    }
    pub(crate) fn all_listed(&self, list: &[Vec<u8>]) -> Vec<Listed> {
        let mut out = Vec::new();
        for a in 0..list.len() {
            out.push(self.listed(&list[a]));
        }
        out
    }
    pub(crate) fn coin_digest(&self, j: Party, coin: &[u8]) -> Digest {
        hr(self.d.row.set, b"dkg/coin").part(&self.d.pid).word(j).part(coin).public()
    }
    /// The digest of the deal from i to j, which is empty since each piece has one holder.
    pub(crate) fn deal_digest(&self, i: Party, j: Party) -> Digest {
        hr(self.d.row.set, b"dkg/deal").part(&self.d.pid).word(i).word(j).part(&[]).public()
    }
    /// The message that party j signs in round 2.
    pub(crate) fn signed(&self, j: Party, entry: &[u8]) -> Digest {
        hk(b"round").part(self.view()).word(self.round).word(j).part(&entry_digest(entry)).public()
    }
    /// The pad of the image that party j deals.
    pub(crate) fn image_pad(&self, j: Party, opening: &[u8]) -> Wiped<Vec<u8>> {
        hr(self.d.row.set, b"dkg/image")
            .part(&self.views[2])
            .word(j)
            .part(opening)
            .stream(64 + image_len(&self.d.row))
    }

    /// Whether the first entry of i lists the digest of the empty string for each party above it and below end (V2).
    fn empty_deals(&self, i: Party, end: Party, entry: &[u8]) -> bool {
        let mut fine = true;
        for j in i + 1..end {
            let at = 96 + 64 * usize::from(j - i - 1);
            fine &= same(&entry[at..at + 64], &self.deal_digest(i, j));
        }
        fine
    }
    /// The least party with a false empty deal, or 0, where end is T + 1.
    fn false_empty(&self, listed: &[Listed], end: Party) -> Party {
        let mut failed = 0;
        for a in 0..listed.len() {
            failed = first(failed, a as Party + 1, self.empty_deals(a as Party + 1, end, &listed[a].entry));
        }
        failed
    }
    /// Whether party j signed its entry of round 2 (V3).
    fn is_signed(&self, j: Party, x: &Listed) -> bool {
        identity_verify(self.d.key(j), b"round", &self.signed(j, &x.entry), &x.sig)
    }
    fn unsigned(&self, listed: &[Listed]) -> Party {
        let mut failed = 0;
        for a in 0..listed.len() {
            failed = first(failed, a as Party + 1, self.is_signed(a as Party + 1, &listed[a]));
        }
        failed
    }
    /// Whether the coin in an entry of round 2 has the digest of round 1.
    fn opens_coin(&self, j: Party, entry: &[u8]) -> bool {
        same(&self.entry(1, j)[32..96], &self.coin_digest(j, &entry[KEM..]))
    }
    fn false_coin(&self, listed: &[Listed]) -> Party {
        let mut failed = 0;
        for a in 0..listed.len() {
            failed = first(failed, a as Party + 1, self.opens_coin(a as Party + 1, &listed[a].entry));
        }
        failed
    }
    /// The signatures of all parties, the own one included, then the keys of ML-KEM, then the coins.
    fn test_second(&self, listed: &[Listed]) -> Result<(), Abort> {
        nobody(self.unsigned(listed))?;
        require(invalid_key(listed))?;
        require(self.false_coin(listed))
    }
    /// The string of party j from round 3, less its pad: 64 zero bytes and the image, if it opens.
    fn opened(&self, j: Party, opening: &[u8]) -> Vec<u8> {
        let entry = self.entry(3, j);
        let mut out = self.image_pad(j, opening).0.to_vec();
        xor(&mut out, &entry[entry.len() - 64 - image_len(&self.d.row)..]);
        out
    }
    fn all_opened(&self, listed: &[Listed]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for a in 0..listed.len() {
            out.push(self.opened(a as Party + 1, &listed[a].entry));
        }
        out
    }
    /// The public data, if the strings of all parties open (V7).
    fn test_fourth(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        let strings = self.all_opened(listed);
        nobody(unopened(&strings))?;
        nobody(too_wide(&strings, self.d.row.k2()))?;
        Ok(self.publish(&strings))
    }
    /// The tests of the open round, and the public data, which are empty before round 4.
    fn test(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        match self.round {
            1 => nobody(self.false_empty(listed, self.d.t() + 1))?,
            2 => self.test_second(listed)?,
            3 => (),
            _ => return self.test_fourth(listed),
        }
        Ok(Vec::new())
    }
    /// Whether the opening of party j passes (V7).
    fn opens_image(&self, j: Party, opening: &[u8]) -> bool {
        let string = self.opened(j, opening);
        zeros(&string) && narrow(&string, self.d.row.k2())
    }
    /// Whether an entry of party j with its signature, in bytes of their length, passes the tests of the open round
    /// that name nobody.
    pub(crate) fn fits(&self, j: Party, x: &[u8]) -> bool {
        let x = self.listed(x);
        match self.round {
            1 => self.empty_deals(j, self.d.t() + 1, &x.entry),
            2 => self.is_signed(j, &x),
            3 => true,
            _ => self.opens_image(j, &x.entry),
        }
    }
    /// The coins of the parties below end.
    fn coins(&self, end: Party) -> Vec<u8> {
        let mut out = Vec::new();
        for j in 1..end {
            out.extend_from_slice(&self.entry(2, j)[KEM..]);
        }
        out
    }
    /// rho and sid, from all coins.
    fn toss(&mut self) {
        let coins = self.coins(self.d.t() + 1);
        let both: [u8; 96] = hr(self.d.row.set, b"dkg/rho").part(&self.views[1]).part(&coins).public();
        self.rho.copy_from_slice(&both[..32]);
        self.rho = matrix_seed(&self.d.row, self.rho);
        self.sid.copy_from_slice(&both[32..]);
    }
    /// The identifiers that party j listed in round 3.
    fn ids(&self, j: Party) -> &[u8] {
        let at = 64 * usize::from(self.d.t() - j);
        &self.entry(3, j)[at..at + ids_len(self.d.t(), j)]
    }
    fn put_ids(&self, end: Party, out: &mut Vec<u8>) {
        for j in 1..end {
            out.extend_from_slice(self.ids(j));
        }
    }
    /// The public data: rho, sid, the identifiers by party, and the images by set, so from party T down to 1.
    fn publish(&self, strings: &[Vec<u8>]) -> Vec<u8> {
        let mut out = join(&self.rho, &self.sid);
        self.put_ids(self.d.t() + 1, &mut out);
        for a in 0..strings.len() {
            out.extend_from_slice(&strings[strings.len() - 1 - a][64..]);
        }
        out
    }
    /// Tests the entries of the open round, and closes it. A failed test changes nothing.
    pub(crate) fn close(&mut self, listed: Vec<Listed>) -> Result<(), Abort> {
        self.public = self.test(&listed)?;
        let view =
            hk(b"view").part(self.view()).word(self.round).part(&entry_digests(&listed)).part(&[]).public();
        self.views.push(view);
        self.entries.push(listed);
        if self.round == 2 {
            self.toss();
        }
        self.round += 1;
        Ok(())
    }
}
