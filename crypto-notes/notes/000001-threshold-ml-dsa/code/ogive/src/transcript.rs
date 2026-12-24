//! The public side of key generation, which parties and the coordinator share: entries, views, and the tests that need
//! no secret.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::describe::Description;
use crate::describe::Terms;
use crate::describe::identity_verify;
use crate::ext;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::frame::h;
use crate::frame::hk;
use crate::pack::join;
use crate::piece::IMAGE;
use crate::sets;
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

/// Bytes of the digest of a coin.
fn coin_len(terms: &Terms) -> usize {
    if terms.seeded() { 96 } else { 64 }
}
/// Bytes of the identifiers that party j lists in round 3: of the seeds that it deals, or of its own key and its pair
/// keys with higher parties.
pub(crate) fn ids_len(terms: &Terms, j: Party) -> usize {
    64 * if terms.seeded() { sets::dealt(&terms.blocks, j).len() } else { usize::from(terms.n - j + 1) }
}
/// The blocks whose seeds i deals to j.
pub(crate) fn sent(terms: &Terms, i: Party, j: Party) -> Vec<Parties> {
    sets::without(&sets::dealt(&terms.blocks, i), j)
}
/// Bytes of the entry of party j in round k.
fn entry_len(terms: &Terms, k: u16, j: Party) -> usize {
    let (dealt, above) = (sets::dealt(&terms.blocks, j).len(), usize::from(terms.n - j));
    match k {
        1 => 32 + coin_len(terms) + 64 * above,
        2 => KEM + 32,
        3 => 64 * above + ids_len(terms, j) + 64 * dealt.min(1) + IMAGE * dealt,
        _ => 48 * dealt.min(1),
    }
}
/// Bytes of the private message from i to j in round 3.
pub(crate) fn private_len(terms: &Terms, i: Party, j: Party) -> usize {
    KEM + 32 * sent(terms, i, j).len()
}
/// The digest of the deal from i to j in the first entry of i.
fn listed_deal<'a>(terms: &Terms, first: &'a [u8], i: Party, j: Party) -> &'a [u8] {
    let at = 32 + coin_len(terms) + 64 * usize::from(j - i - 1);
    &first[at..at + 64]
}
/// The polynomials of a string of packed images, whose values may pass q.
pub(crate) fn unpacked(b: &[u8]) -> Vec<Poly> {
    let mut out = Vec::with_capacity(b.len() / 736);
    for l in 0..b.len() / 736 {
        out.push(unpack(b, 736 * l, 23));
    }
    out
}
/// A failed test on bytes with no valid signature names nobody, since they can be late or changed on the way.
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
    let images = unpacked(&x[x.len().min(64)..]);
    reduced(&images, images.len())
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

impl Transcript {
    pub(crate) fn new(d: Description) -> Self {
        let mut views = Vec::new();
        views.push(d.did);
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
        entry_len(&self.d.terms, self.round, j) + self.sig_len()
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
        let terms = &self.d.terms;
        h(terms.form, b"dkg/coin").part(&self.d.did).word(j).part(coin).stream(coin_len(terms)).0.to_vec()
    }
    pub(crate) fn deal_digest(&self, i: Party, j: Party, deal: &[u8]) -> Digest {
        h(self.d.terms.form, b"dkg/deal").part(&self.d.did).word(i).word(j).part(deal).public()
    }
    /// Whether the deal from i to j has the digest that round 1 lists.
    pub(crate) fn opens_deal(&self, i: Party, j: Party, deal: &[u8]) -> bool {
        same(listed_deal(&self.d.terms, self.entry(1, i), i, j), &self.deal_digest(i, j, deal))
    }
    /// The message that party j signs in round 2.
    pub(crate) fn signed(&self, j: Party, entry: &[u8]) -> Digest {
        hk(b"round").part(self.view()).word(self.round).word(j).part(&entry_digest(entry)).public()
    }
    /// The pad of the images that party j deals.
    pub(crate) fn image_pad(&self, j: Party, opening: &[u8], len: usize) -> Wiped<Vec<u8>> {
        h(self.d.terms.form, b"dkg/image").part(&self.views[2]).word(j).part(opening).stream(len)
    }

    /// Whether the deal from i to j holds a seed, or has the digest of the empty string (V2).
    fn empty_deal(&self, i: Party, j: Party, entry: &[u8]) -> bool {
        let terms = &self.d.terms;
        !sent(terms, i, j).is_empty() || same(listed_deal(terms, entry, i, j), &self.deal_digest(i, j, &[]))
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
        same(&self.entry(1, j)[32..32 + coin_len(&self.d.terms)], &self.coin_digest(j, &entry[KEM..]))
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
        let terms = &self.d.terms;
        let hidden = &self.entry(3, j)[64 * usize::from(terms.n - j) + ids_len(terms, j)..];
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
    /// The public data, if the strings of all parties open (V7).
    fn test_fourth(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        let strings = self.all_opened(listed);
        require(unopened(&strings))?;
        require(too_wide(&strings))?;
        Ok(self.publish(&strings))
    }
    /// The tests of the open round, and the public data, which are empty before round 4.
    fn test(&self, listed: &[Listed]) -> Result<Vec<u8>, Abort> {
        match self.round {
            1 => require(self.false_empty(listed, self.d.terms.n + 1))?,
            2 => self.test_second(listed)?,
            3 => (),
            _ => return self.test_fourth(listed),
        }
        Ok(Vec::new())
    }
    /// Whether the string of party j opens to its zero bytes and to images with values below q.
    fn opens(&self, j: Party, opening: &[u8]) -> bool {
        let string = self.opened(j, opening);
        has_zeros(&string) && has_images(&string)
    }
    /// Whether the entry of party j in one of the four rounds, in bytes of its length, passes the tests that name nobody.
    pub(crate) fn passes(&self, j: Party, x: &[u8]) -> bool {
        let listed = self.listed(x);
        match self.round {
            1 => self.empty_deals(j, self.d.terms.n + 1, &listed.entry),
            2 => self.is_signed(j, &listed),
            3 => true,
            _ => self.opens(j, &listed.entry),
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
        let coins = self.coins(self.d.terms.n + 1);
        let both: [u8; 96] = h(self.d.terms.form, b"dkg/rho").part(&self.views[1]).part(&coins).public();
        self.rho.copy_from_slice(&both[..32]);
        self.sid.copy_from_slice(&both[32..]);
    }
    /// The identifiers that party j listed in round 3.
    fn ids(&self, j: Party) -> &[u8] {
        let at = 64 * usize::from(self.d.terms.n - j);
        &self.entry(3, j)[at..at + ids_len(&self.d.terms, j)]
    }
    fn put_ids(&self, end: Party, out: &mut Vec<u8>) {
        for j in 1..end {
            out.extend_from_slice(self.ids(j));
        }
    }
    /// Appends the image of piece c, from the opened string of its dealer.
    fn put_image(&self, strings: &[Vec<u8>], c: Parties, out: &mut Vec<u8>) {
        let j = sets::dealer(c);
        let at = 64 + IMAGE * sets::index(&sets::dealt(&self.d.terms.blocks, j), c);
        out.extend_from_slice(&strings[usize::from(j) - 1][at..at + IMAGE]);
    }
    fn put_images(&self, strings: &[Vec<u8>], all: &[Parties], out: &mut Vec<u8>) {
        for m in 0..all.len() {
            self.put_image(strings, all[m], out);
        }
    }
    /// The public data: rho, sid, the identifiers by party and the images by block.
    fn publish(&self, strings: &[Vec<u8>]) -> Vec<u8> {
        let mut out = join(&self.rho, &self.sid);
        self.put_ids(self.d.terms.n + 1, &mut out);
        self.put_images(strings, &self.d.terms.blocks, &mut out);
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
