//! Disputes of the clear form. Two signers disagree on one cell of F under their pair key: a pair seed of an audited
//! attempt, or a tag. Both sign a hash of the value that they hold. If the hashes differ, each sees the other's
//! signature, and the honest one opens the pair key.
use crate::Abort;
use crate::Digest;
use crate::Key;
use crate::Parties;
use crate::Party;
use crate::clear::ClearRecord;
use crate::clear::ClearSigner;
use crate::describe::identity_sign;
use crate::describe::identity_verify;
use crate::frame::TAG;
use crate::frame::h;
use crate::frame::hk;
use crate::frame::pair_number;
use crate::group::Group;
use crate::halves::ClearGroup;
use crate::halves::RESIDUE;
use crate::hash::f;
use crate::pack::Reader;
use crate::pack::join;
use crate::params::SIGNATURE;
use crate::sets;
use crate::share::key_id;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use core::hint::black_box;

/// A cell of F under the key of a pair: the purpose, the counter and the label.
#[derive(Clone, Copy)]
pub(crate) struct Cell {
    purpose: u8,
    counter: u32,
    label: Digest,
}
impl Cell {
    /// Cell number x of the pair of i and l: an audited pair seed for x below 4, the tag of the lesser party for 4, and
    /// that of the greater party for 5.
    pub(crate) fn new(x: u8, audited: &[usize], rl: &Digest, ssid: &Digest, i: Party, l: Party) -> Self {
        if x < 4 {
            return Self { purpose: RESIDUE, counter: audited[usize::from(x)] as u32, label: *rl };
        }
        let maker = if (i < l) == (x == 4) { i } else { l };
        Self { purpose: TAG, counter: u32::from(maker), label: *ssid }
    }
    fn bytes(&self) -> Vec<u8> {
        join(&join(&[self.purpose], &self.counter.to_le_bytes()), &self.label)
    }
    /// The cell of 69 bytes, if its purpose is RESIDUE or TAG.
    fn read(b: &[u8]) -> Result<Self, Abort> {
        let mut r = Reader::new(Abort::Malformed);
        let cell = Self { purpose: r.byte(b)?, counter: u32::from_le_bytes(r.array(b)?), label: r.array(b)? };
        r.done(b)?;
        if cell.purpose == RESIDUE || cell.purpose == TAG { Ok(cell) } else { Err(Abort::Malformed) }
    }
    /// The hash of a value at this cell.
    fn hash(&self, g: &Group, i: Party, l: Party, value: &[u8]) -> Digest {
        let pair = pair_number(i, l).to_le_bytes();
        h(&g.row, b"attest").part(&g.gid).part(&pair).part(&self.bytes()).part(value).public()
    }
    /// Claim: the hash of the value that a key gives at this cell, 48 bytes for a seed and 32 for a tag.
    fn claim(&self, g: &Group, i: Party, l: Party, key: &Key) -> Digest {
        let block = f(key, self.purpose, self.counter, 1, &self.label);
        self.hash(g, i, l, &block.0[0][..if self.purpose == RESIDUE { 48 } else { 32 }])
    }
    /// The string that party i signs on its claim a in a dispute with l.
    fn attested(&self, g: &Group, i: Party, l: Party, a: &[u8]) -> Digest {
        hk(b"attest").part(&g.gid).word(i).word(l).part(&self.bytes()).part(a).public()
    }
    fn signed(&self, c: &ClearGroup, i: Party, l: Party, a: &[u8], sig: &[u8]) -> bool {
        identity_verify(c.d.key(i), b"attest", &self.attested(&c.g, i, l, a), sig)
    }
}
/// Whether a key has the identifier that the public data list for the pair of i and l.
fn matches(g: &Group, key: &Key, i: Party, l: Party) -> bool {
    same(&key_id(&g.row, key, &g.sid, i, l), g.key_id(i, l))
}

impl ClearGroup {
    /// The judge of an outsider that trusts this group. It convicts i if said, a claim and then a signature, is signed
    /// by i for this cell of its pair with l, the key has the listed identifier, and the claim is wrong under the key.
    pub fn convicts(&self, i: Party, l: Party, cell: &[u8], said: &[u8], key: &Key) -> bool {
        let (g, inside) = (&self.g, |j: Party| (1..=self.g.row.n).contains(&j));
        let Ok(cell) = Cell::read(cell) else { return false };
        if !inside(i) || !inside(l) || i == l || said.len() != 64 + SIGNATURE {
            return false;
        }
        let (a, sig) = said.split_at(64);
        cell.signed(self, i, l, a, sig) && matches(g, key, i, l) && *a != cell.claim(g, i, l, key)
    }
}

/// What Attest keeps for Accuse.
pub struct ClearAttested {
    r: ClearRecord,
    l: Party,
    x: u8,
}

impl ClearSigner {
    /// The acknowledgement of this key, as Signer::acknowledge gives it.
    pub fn acknowledge(&self, fresh: &Key) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::STEP, { identity_sign(&self.seed.0, b"ack", &self.c.g.gid, fresh) })
    }
    /// The cell of a dispute and this party's claim on it, computed afresh.
    #[inline(never)]
    fn claim(&self, k: &ClearAttested) -> (Cell, Digest) {
        let (k, i) = (black_box(k), self.party());
        let cell = Cell::new(k.x, &k.r.audited, &k.r.rl, &k.r.ssid, i, k.l);
        let a = cell.claim(&self.c.g, i, k.l, self.share.pair(k.l));
        #[cfg(test)]
        let a = self.cheat.claim(a);
        #[cfg(test)]
        let cell = Cell { counter: cell.counter ^ self.cheat.cell(), ..cell };
        (cell, a)
    }
    /// Sound: the key shared with l has its listed identifier.
    #[inline(never)]
    fn sound(&self, l: Party) -> bool {
        matches(&self.c.g, black_box(self.share.pair(l)), self.party(), l)
    }

    /// Attest. The request holds the handle, another signer l and the number x of a cell, below 6, and at L = 1 from 4
    /// on (V25). The party signs its claim with 32 fresh bytes, computes cell and claim again, and sends the new claim
    /// and the signature only if the signature holds on them and the pair key is sound.
    pub fn attest(
        &self,
        r: ClearRecord,
        request: &[u8],
        fresh: &Key,
    ) -> Result<(ClearAttested, Vec<u8>), Abort> {
        ct::wiped!(crate::wipe::VERIFYING, {
            let (g, i) = (&self.c.g, self.party());
            let mut rd = Reader::new(Abort::Malformed);
            let (hd, l, x): (Digest, Party, u8) = (rd.array(request)?, rd.word(request)?, rd.byte(request)?);
            rd.done(request)?;
            if hd != r.hd || r.owner != self.me {
                return Err(Abort::Refused);
            }
            if !sets::has(r.s, l) || l == i || x >= 6 || (x < 4 && g.row.d == 1) {
                return Err(Abort::Malformed);
            }
            let k = ClearAttested { r: r.ended(), l, x };
            #[cfg(test)]
            let k = ClearAttested { l: k.l ^ self.cheat.partner, ..k };
            let (cell, a) = self.claim(&k);
            let sig = identity_sign(&self.seed.0, b"attest", &cell.attested(g, i, l, &ct::open(a)), fresh)?;
            // After a fault this signature is not sent.
            let sig = Wiped::new(sig);
            let (cell, a) = self.claim(&k);
            // The tests read the partner where the claims read it.
            let l = black_box(&k).l;
            if !self.sound(l) || !cell.signed(&self.c, i, l, &ct::open(a), &sig.0) {
                return Err(Abort::Nobody);
            }
            Ok((k, join(&a, &sig.0)))
        })
    }

    /// (V26): l signed the claim a, the claim differs from the own one, and the pair key is sound.
    fn evidence(&self, k: &ClearAttested, a: &Digest, sig: &[u8]) -> Result<(), Abort> {
        let (cell, own) = self.claim(k);
        if !cell.signed(&self.c, k.l, self.party(), a, sig) || same(a, &own) {
            return Err(Abort::Refused);
        }
        if self.sound(k.l) { Ok(()) } else { Err(Abort::Nobody) }
    }
    /// Accuse. The request holds the handle, the partner's claim and its signature. If (V26) holds twice over, the
    /// reply is the pair key, which unmasks the responses of this pair in sessions with no third honest signer. The
    /// caller reports it to its operator.
    pub fn accuse(&self, k: ClearAttested, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(crate::wipe::VERIFYING, {
            let mut rd = Reader::new(Abort::Malformed);
            let (hd, a): (Digest, Digest) = (rd.array(request)?, rd.array(request)?);
            let sig = rd.take(request, SIGNATURE)?;
            rd.done(request)?;
            if hd != k.r.hd || k.r.owner != self.me {
                return Err(Abort::Refused);
            }
            // The key is read before the tests and held against the partner after them.
            let key = cut::<32>(self.share.pair(k.l), 0);
            self.evidence(&k, &a, &sig)?;
            self.evidence(&k, black_box(&a), black_box(&sig))?;
            #[cfg(test)]
            let k = ClearAttested { l: k.l ^ self.cheat.accused, ..k };
            if !matches(&self.c.g, &key.0, self.party(), black_box(&k).l) {
                return Err(Abort::Nobody);
            }
            Ok(key.0.to_vec())
        })
    }
}

/// A dispute of two signers, for the coordinator to settle. The session that gave it sends no further request.
pub struct Dispute {
    pub(crate) x: u8,
    pub(crate) cell: Cell,
    pub(crate) pair: [Party; 2],
    pub(crate) handles: [Digest; 2],
    /// The value that each party sent, which is empty for the party that complained.
    pub(crate) sent: [Vec<u8>; 2],
}
/// A dispute in which the two signed claims differ.
pub struct Accusal {
    d: Dispute,
    said: [Vec<u8>; 2],
}
/// The end of a dispute.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Verdict {
    /// The parties whose messages failed a test.
    pub convicted: Parties,
    /// The parties that were silent, if nobody is convicted. A suspicion is no conviction.
    pub suspects: Parties,
}
/// What the replies to Attest give.
pub enum Attested {
    /// The dispute has ended.
    Verdict(Verdict),
    /// The claims differ, and Accuse follows.
    Accuse(Box<Accusal>),
}

/// A reply that is not empty.
fn given(reply: Option<Vec<u8>>) -> Option<Vec<u8>> {
    reply.filter(|b| !b.is_empty())
}
fn verdict(convicted: Parties, silent: Parties) -> Verdict {
    Verdict { convicted, suspects: if convicted == 0 { silent } else { 0 } }
}

impl Dispute {
    /// The two parties in rising order, which is that of all requests and replies.
    pub fn pair(&self) -> [Party; 2] {
        self.pair
    }
    /// The two parties and the bytes of the cell.
    pub(crate) fn subject(&self) -> ([Party; 2], Vec<u8>) {
        (self.pair, self.cell.bytes())
    }
    /// The set that holds party number e of the pair if the test holds, and else nobody.
    fn named(&self, e: usize, test: bool) -> Parties {
        u16::from(test) << (self.pair[e] - 1)
    }
    fn request(&self, e: usize) -> Vec<u8> {
        join(&join(&self.handles[e], &self.pair[1 - e].to_le_bytes()), &[self.x])
    }
    /// The Attest requests.
    pub fn requests(&self) -> [Vec<u8>; 2] {
        [self.request(0), self.request(1)]
    }
    /// Whether a reply of party number e is no claim with its signature.
    fn unsigned(&self, c: &ClearGroup, e: usize, reply: &Option<Vec<u8>>) -> bool {
        match reply {
            Some(b) if b.len() == 64 + SIGNATURE => {
                !self.cell.signed(c, self.pair[e], self.pair[1 - e], &b[..64], &b[64..])
            }
            Some(_) => true,
            None => false,
        }
    }
    /// Whether party number e sent a value that does not give the hash a.
    fn departs(&self, g: &Group, e: usize, a: &[u8]) -> bool {
        !self.sent[e].is_empty() && self.cell.hash(g, self.pair[0], self.pair[1], &self.sent[e]) != a
    }
    /// Judges the replies to Attest, with None or the empty value for a party that was silent or aborted.
    pub fn attested(self, c: &ClearGroup, said: [Option<Vec<u8>>; 2]) -> Attested {
        let said = said.map(given);
        let bad = self.named(0, self.unsigned(c, 0, &said[0])) | self.named(1, self.unsigned(c, 1, &said[1]));
        let silent = self.named(0, said[0].is_none()) | self.named(1, said[1].is_none());
        match said {
            [Some(a), Some(b)] if bad == 0 => self.compare(&c.g, a, b),
            _ => Attested::Verdict(verdict(bad, silent)),
        }
    }
    /// With equal hashes: a party whose value does not give the hash, and else the party that complained.
    fn compare(self, g: &Group, a: Vec<u8>, b: Vec<u8>) -> Attested {
        if a[..64] != b[..64] {
            return Attested::Accuse(Box::new(Accusal { d: self, said: [a, b] }));
        }
        let wrong = self.named(0, self.departs(g, 0, &a[..64])) | self.named(1, self.departs(g, 1, &a[..64]));
        let complained = self.named(0, self.sent[0].is_empty()) | self.named(1, self.sent[1].is_empty());
        Attested::Verdict(verdict(if wrong != 0 { wrong } else { complained }, 0))
    }
}

impl Accusal {
    /// The two parties in rising order.
    pub fn pair(&self) -> [Party; 2] {
        self.d.pair
    }
    /// The two parties and the bytes of the cell.
    pub(crate) fn subject(&self) -> ([Party; 2], Vec<u8>) {
        self.d.subject()
    }
    /// The Accuse requests, in the order of the pair: each holds the other party's signed claim.
    pub fn requests(&self) -> [Vec<u8>; 2] {
        [join(&self.d.handles[0], &self.said[1]), join(&self.d.handles[1], &self.said[0])]
    }
    /// The parties that the reply of party number e convicts: itself if it is no matching key, and else each party
    /// whose hash is wrong.
    fn shown(&self, g: &Group, e: usize, reply: &Option<Vec<u8>>) -> Parties {
        let (d, mut key) = (&self.d, [0; 32]);
        match reply {
            Some(b) if b.len() == 32 => key.copy_from_slice(b),
            Some(_) => return d.named(e, true),
            None => return 0,
        }
        if !matches(g, &key, d.pair[0], d.pair[1]) {
            return d.named(e, true);
        }
        let truth = d.cell.claim(g, d.pair[0], d.pair[1], &key);
        d.named(0, self.said[0][..64] != truth) | d.named(1, self.said[1][..64] != truth)
    }
    /// Judges the replies to Accuse, with None or the empty value for a party that was silent or aborted.
    pub fn accused(self, c: &ClearGroup, keys: [Option<Vec<u8>>; 2]) -> Verdict {
        let keys = keys.map(given);
        let silent = self.d.named(0, keys[0].is_none()) | self.d.named(1, keys[1].is_none());
        verdict(self.shown(&c.g, 0, &keys[0]) | self.shown(&c.g, 1, &keys[1]), silent)
    }
}
