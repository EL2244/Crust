//! The public side of key generation, which parties and the coordinator share: entries, views, and the tests that need
//! no secret.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::describe::Description;
use crate::describe::identity_verify;
use crate::ext;
use crate::fips::Q;
use crate::frame::h;
use crate::frame::hk;
use crate::gate::GATE;
use crate::gate::dealers_below;
use crate::pack;
use crate::params::KEM;
use crate::params::Row;
use crate::params::SIGNATURE;
use crate::sets;
use crate::wipe::Wiped;
use crate::wipe::same;
use crate::wipe::xor;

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

/// Bytes of the entry of party j in round k.
fn entry_len(row: &Row, k: u16, j: Party) -> usize {
    let (dealt, above) = (sets::dealt(row.t, row.n, j).len(), usize::from(row.n - j));
    match k {
        1 => 32 + row.coin_len() + 64 * above,
        2 => KEM + 32,
        3 => 64 * above + row.ids_len(j) + 64 * dealt.min(1) + row.image_len() * dealt,
        _ => 48 * (dealt.min(1) + dealers_below(row, j)),
    }
}
/// Bytes of the private message from i to j in round 3.
pub(crate) fn private_len(row: &Row, i: Party, j: Party) -> usize {
    KEM + 32 * sets::sent(row.t, row.n, i, j).len()
}
/// The digest of the deal from i to j in the first entry of i.
fn listed_deal<'a>(row: &Row, first: &'a [u8], i: Party, j: Party) -> &'a [u8] {
    let at = 32 + row.coin_len() + 64 * usize::from(j - i - 1);
    &first[at..at + 64]
}
/// A failed test on bytes with no valid signature names nobody, since the network can change them.
pub(crate) fn require(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Nobody) }
}
/// A failed test on signed entries names the least party that fails it.
fn convict(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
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
pub(crate) fn split(b: &[u8], lens: &[usize], refusal: Abort) -> Result<Vec<Vec<u8>>, Abort> {
    if total(lens) == b.len() { Ok(parts(b, lens)) } else { Err(refusal) }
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
/// Whether an opened string begins with its 64 zero bytes.
fn has_zeros(x: &[u8]) -> bool {
    let head = x.len().min(64);
    same(&x[..head], &[0; 64][..head])
}
/// Whether the images in an opened string lie below q.
fn has_images(x: &[u8]) -> bool {
    let images = &x[x.len().min(64)..];
    pack::below(&pack::take(images, 23, images.len() / 736), Q)
}
fn unopened(strings: &[Vec<u8>]) -> Party {
    let mut failed = 0;
    for a in 0..strings.len() {
        failed = first(failed, a as Party + 1, has_zeros(&strings[a]));
    }
    failed
}
fn too_wide(strings: &[Vec<u8>]) -> Party {
    let mut failed = 0;
    for a in 0..strings.len() {
        failed = first(failed, a as Party + 1, has_images(&strings[a]));
    }
    failed
}
/// The gate for dealer j that party l above it lists at the end of its fourth entry.
fn listed_gate<'a>(row: &Row, listed: &'a [Listed], l: Party, j: Party) -> &'a [u8] {
    let at = GATE * (usize::from(l <= row.t) + usize::from(j) - 1);
    &listed[usize::from(l) - 1].entry[at..at + GATE]
}
fn remove_gates(row: &Row, listed: &[Listed], j: Party, end: Party, opening: &mut [u8]) {
    for l in j + 1..end {
        xor(opening, listed_gate(row, listed, l, j));
    }
}
/// The opening of party j: the head of its fourth entry less the gates that the higher parties list for it. It is empty
/// if j deals no piece.
fn opening_of(row: &Row, listed: &[Listed], j: Party) -> Listed {
    let deals = u16::from(j <= row.t);
    let mut entry = listed[usize::from(j) - 1].entry[..GATE * usize::from(deals)].to_vec();
    remove_gates(row, listed, j, deals * (row.n + 1), &mut entry);
    Listed { entry, sig: Vec::new() }
}
/// The entries of round 4 as they stand where sessions are not bound: the openings alone.
fn openings(row: &Row, listed: &[Listed]) -> Vec<Listed> {
    let mut out = Vec::new();
    for a in 0..listed.len() {
        out.push(opening_of(row, listed, a as Party + 1));
    }
    out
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
    pub(crate) fn coin_digest(&self, j: Party, coin: &[u8]) -> Vec<u8> {
        let row = &self.d.row;
        h(row, b"dkg/coin").part(&self.d.pid).word(j).part(coin).stream(row.coin_len()).0.to_vec()
    }
    pub(crate) fn deal_digest(&self, i: Party, j: Party, deal: &[u8]) -> Digest {
        h(&self.d.row, b"dkg/deal").part(&self.d.pid).word(i).word(j).part(deal).public()
    }
    /// Whether the deal from i to j has the digest that round 1 lists.
    pub(crate) fn opens_deal(&self, i: Party, j: Party, deal: &[u8]) -> bool {
        same(listed_deal(&self.d.row, self.entry(1, i), i, j), &self.deal_digest(i, j, deal))
    }
    /// The message that party j signs in round 2.
    pub(crate) fn signed(&self, j: Party, entry: &[u8]) -> Digest {
        hk(b"round").part(self.view()).word(self.round).word(j).part(&entry_digest(entry)).public()
    }
    /// The pad of the images that party j deals.
    pub(crate) fn image_pad(&self, j: Party, opening: &[u8], len: usize) -> Wiped<Vec<u8>> {
        h(&self.d.row, b"dkg/image").part(&self.views[2]).word(j).part(opening).stream(len)
    }

    /// Whether the deal from i to j holds a seed, or has the digest of the empty string (V2).
    fn empty_deal(&self, i: Party, j: Party, entry: &[u8]) -> bool {
        let row = &self.d.row;
        !sets::sent(row.t, row.n, i, j).is_empty()
            || same(listed_deal(row, entry, i, j), &self.deal_digest(i, j, &[]))
    }
    fn empty_deals(&self, i: Party, end: Party, entry: &[u8]) -> bool {
        let mut fine = true;
        for j in i + 1..end {
            fine &= self.empty_deal(i, j, entry);
        }
        fine
    }
    /// The least party with a false empty deal, or 0, where end is N + 1.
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
        same(&self.entry(1, j)[32..32 + self.d.row.coin_len()], &self.coin_digest(j, &entry[KEM..]))
    }
    fn false_coin(&self, listed: &[Listed]) -> Party {
        let mut failed = 0;
        for a in 0..listed.len() {
            failed = first(failed, a as Party + 1, self.opens_coin(a as Party + 1, &listed[a].entry));
        }
        failed
    }
    /// The signatures of all parties, the own one included, then the keys of ML-KEM, then the coins. The signature of
    /// a party covers its entry and the view that holds the digest of its coin, so the last two tests name it (V4).
    fn test_second(&self, listed: &[Listed]) -> Result<(), Abort> {
        require(self.unsigned(listed))?;
        convict(invalid_key(listed))?;
        convict(self.false_coin(listed))
    }
    /// The string of party j from round 3, less its pad: 64 zero bytes and the images, if it opens. A party that deals
    /// no piece has an empty string.
    fn opened(&self, j: Party, opening: &[u8]) -> Vec<u8> {
        let row = &self.d.row;
        let hidden = &self.entry(3, j)[64 * usize::from(row.n - j) + row.ids_len(j)..];
        let mut out = self.image_pad(j, opening, hidden.len()).0.to_vec();
        xor(&mut out, hidden);
        out
    }
    fn all_opened(&self, listed: &[Listed]) -> Vec<Vec<u8>> {
        let mut out = Vec::new();
        for a in 0..listed.len() {
            out.push(self.opened(a as Party + 1, &listed[a].entry));
        }
        out
    }
    /// The strings of all parties, after the gates are removed where sessions are bound.
    fn strings(&self, listed: &[Listed]) -> Vec<Vec<u8>> {
        if self.d.row.bound {
            self.all_opened(&openings(&self.d.row, listed))
        } else {
            self.all_opened(listed)
        }
    }
    /// The public data, if the strings of all parties open (V7).
    fn test_fourth(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        let strings = self.strings(listed);
        require(unopened(&strings))?;
        require(too_wide(&strings))?;
        Ok(self.publish(&strings))
    }
    /// The tests of the open round, and the public data, which are empty before round 4.
    fn test(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        match self.round {
            1 => require(self.false_empty(listed, self.d.row.n + 1))?,
            2 => self.test_second(listed)?,
            3 => (),
            _ => return self.test_fourth(listed),
        }
        Ok(Vec::new())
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
        let coins = self.coins(self.d.row.n + 1);
        let both: [u8; 96] = h(&self.d.row, b"dkg/rho").part(&self.views[1]).part(&coins).public();
        self.rho.copy_from_slice(&both[..32]);
        self.sid.copy_from_slice(&both[32..]);
    }
    /// The identifiers that party j listed in round 3.
    fn ids(&self, j: Party) -> &[u8] {
        let at = 64 * usize::from(self.d.row.n - j);
        &self.entry(3, j)[at..at + self.d.row.ids_len(j)]
    }
    fn put_ids(&self, end: Party, out: &mut Vec<u8>) {
        for j in 1..end {
            out.extend_from_slice(self.ids(j));
        }
    }
    /// Appends the image of piece c, from the opened string of its dealer.
    fn put_image(&self, strings: &[Vec<u8>], c: Parties, out: &mut Vec<u8>) {
        let (row, j) = (&self.d.row, sets::dealer(c));
        let at = 64 + row.image_len() * sets::index(&sets::dealt(row.t, row.n, j), c);
        out.extend_from_slice(&strings[usize::from(j) - 1][at..at + row.image_len()]);
    }
    fn put_images(&self, strings: &[Vec<u8>], all: &[Parties], out: &mut Vec<u8>) {
        for m in 0..all.len() {
            self.put_image(strings, all[m], out);
        }
    }
    /// The public data: rho, sid, the identifiers by party and the images by set.
    fn publish(&self, strings: &[Vec<u8>]) -> Vec<u8> {
        let row = &self.d.row;
        let mut out = pack::join(&self.rho, &self.sid);
        self.put_ids(row.n + 1, &mut out);
        self.put_images(strings, &sets::pieces(row.t, row.n), &mut out);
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
