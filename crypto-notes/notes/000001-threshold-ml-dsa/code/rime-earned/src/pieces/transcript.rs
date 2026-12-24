//! The public side of key generation, which parties and the coordinator share: entries, views, and the tests that need
//! no secret.
use crate::Abort;
use crate::Digest;
use crate::Parties;
use crate::Party;
use crate::ext::KEM;
use crate::ext::SIGNATURE;
use crate::pack::digest_at;
use crate::params::Row;
use crate::pieces::describe::Description;
use crate::pieces::family;
use crate::pieces::labels;
use crate::pieces::ramp;
use crate::pieces::record;
use crate::wipe::Wiped;
use crate::wipe::same;
use mldsa::Poly;
use mldsa::encode::unpack;
use mldsa::ring;
use mldsa::verify::reduced;

/// Bytes of a masked image.
pub(crate) fn image_len(row: &Row) -> usize {
    736 * row.k2()
}

/// One party's entry of a round.
pub(crate) struct Entry {
    pub body: Vec<u8>,
    pub sig: Vec<u8>,
}

/// What the entries of a run have fixed so far.
pub(crate) struct Transcript {
    pub d: Description,
    pub holders: Vec<Parties>,
    /// The open round, from 1 to 8.
    pub round: u8,
    /// The view after the last closed round, after round 1 and after round 4.
    pub view: Digest,
    pub first: Digest,
    pub fourth: Digest,
    /// The bodies of round 1, and the commitments of round 5.
    pledges: Vec<Vec<u8>>,
    commitments: Vec<Vec<u8>>,
    pub salt: Digest,
    pub rho: [u8; 32],
    /// The record and the key's identifier, after round 7.
    pub record: Vec<u8>,
    pub kid: Digest,
}

/// A failed test names the least party that fails it.
fn require(failed: Party) -> Result<(), Abort> {
    if failed == 0 { Ok(()) } else { Err(Abort::Party(failed)) }
}
/// j if it is the first to fail.
fn first(failed: Party, j: Party, passes: bool) -> Party {
    if failed == 0 && !passes { j } else { failed }
}
/// The strings of a list, one after the other.
pub(crate) fn concat(list: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for a in 0..list.len() {
        out.extend_from_slice(&list[a]);
    }
    out
}
fn bodies(entries: &[Entry]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for a in 0..entries.len() {
        out.push(entries[a].body.clone());
    }
    out
}
/// The k polynomials of a packed image, whose values may pass q.
fn unpacked(b: &[u8], k: usize) -> Vec<Poly> {
    let mut out = Vec::with_capacity(k);
    for l in 0..k {
        out.push(unpack(b, 736 * l, 23));
    }
    out
}
fn add_image(sum: &mut [Poly], b: &[u8]) {
    let x = unpacked(b, sum.len());
    for l in 0..x.len() {
        ring::add_assign(&mut sum[l], &x[l]);
    }
}

impl Transcript {
    pub(crate) fn new(d: Description) -> Self {
        Self {
            holders: family::holders(&d.row),
            round: 1,
            view: d.did,
            first: [0; 64],
            fourth: [0; 64],
            pledges: Vec::new(),
            commitments: Vec::new(),
            salt: [0; 64],
            rho: [0; 32],
            record: Vec::new(),
            kid: [0; 64],
            d,
        }
    }
    /// The number of seeds that j sends to the parties below end.
    pub(crate) fn sent_below(&self, j: Party, end: Party) -> usize {
        let mut count = 0;
        for l in 1..end {
            count += family::dealt(&self.holders, j, l).len();
        }
        count
    }
    /// The number of seeds that j sends in all: one to each other holder of each set whose least party is j. It reads
    /// no list, so a test of a length costs little.
    pub(crate) fn sent(&self, j: Party) -> usize {
        let others = self.d.row.holders() - 1;
        others * family::choose(self.d.row.n - usize::from(j), others)
    }
    /// Bytes of the body of party j in the open round.
    fn body_len(&self, j: Party) -> usize {
        match self.round {
            1 => 64 + KEM * (self.d.row.n - 1),
            2 => 32 * self.sent(j),
            3 => 64 * family::held(&self.d.row),
            4 => 32,
            5 => 64,
            7 => image_len(&self.d.row) + 32,
            _ => 0,
        }
    }
    /// Bytes of the entry of party j in the open round.
    fn entry_len(&self, j: Party) -> usize {
        self.body_len(j) + SIGNATURE
    }
    pub(crate) fn total_len(&self) -> usize {
        let mut sum = 0;
        for j in 1..self.d.n() + 1 {
            sum += self.entry_len(j);
        }
        sum
    }
    fn cut_entries(&self, b: &[u8]) -> Vec<Entry> {
        let (mut out, mut at) = (Vec::new(), 0);
        for j in 1..self.d.n() + 1 {
            let end = at + self.body_len(j);
            out.push(Entry { body: b[at..end].to_vec(), sig: b[end..end + SIGNATURE].to_vec() });
            at = end + SIGNATURE;
        }
        out
    }
    /// The entries of the open round, in a reply of their exact length.
    pub(crate) fn entries(&self, b: &[u8]) -> Result<Vec<Entry>, Abort> {
        if b.len() == self.total_len() { Ok(self.cut_entries(b)) } else { Err(Abort::Malformed) }
    }
    /// The digest under which entries of the open round are signed.
    pub(crate) fn over(&self) -> &Digest {
        if self.round == 8 { &self.kid } else { &self.view }
    }
    /// Whether each entry bears the signature of its party (V2).
    pub(crate) fn signed(&self, entries: &[Entry]) -> bool {
        let mut fine = true;
        for a in 0..entries.len() {
            let (j, x) = (a as Party + 1, &entries[a]);
            fine = fine && self.d.signed(self.over(), self.round, j, &x.body, &x.sig);
        }
        fine
    }
    /// Whether one entry has the length and the signature of party j.
    pub(crate) fn fits(&self, j: Party, entry: &[u8]) -> bool {
        let len = self.body_len(j);
        entry.len() == len + SIGNATURE
            && self.d.signed(self.over(), self.round, j, &entry[..len], &entry[len..])
    }
    /// Whether the coin of party j opens its commitment (V4).
    fn opens(&self, j: Party, body: &[u8]) -> bool {
        let pledge = &self.pledges[usize::from(j) - 1];
        let digest = ramp::coin_commitment(&self.d.did, j, &pledge[64..], body);
        same(&digest, &pledge[..64])
    }
    /// Whether the image in an opening has no value of q or more. The own opening comes here before it leaves.
    fn in_range(&self, body: &[u8]) -> bool {
        let k = self.d.row.k2();
        let x = Wiped::new(unpacked(body, k));
        reduced(&x.0, k)
    }
    /// Whether the opening of party j has its digest and an image in range (V5).
    fn shows(&self, j: Party, body: &[u8]) -> bool {
        let digest = ramp::contribution(&self.d.did, &self.fourth, j, body);
        same(&digest, &self.commitments[usize::from(j) - 1]) && self.in_range(body)
    }
    /// Whether the body of party j passes (V4) in round 4 and (V5) in round 7.
    pub(crate) fn passes(&self, j: Party, body: &[u8]) -> bool {
        match self.round {
            4 => self.opens(j, body),
            7 => self.shows(j, body),
            _ => true,
        }
    }
    /// The least party whose entry fails, or 0.
    fn failing(&self, entries: &[Entry]) -> Party {
        let mut failed = 0;
        for a in 0..entries.len() {
            let j = a as Party + 1;
            failed = first(failed, j, self.passes(j, &entries[a].body));
        }
        failed
    }
    /// The salt and rho, from all coins.
    fn toss(&mut self, entries: &[Entry]) {
        let both = labels::salt(&self.d.did, &self.first, &concat(&bodies(entries)));
        self.salt = digest_at(&both, 0);
        self.rho.copy_from_slice(&both[64..]);
        self.rho = crate::rows::matrix_seed(&self.d.row, self.rho);
        self.fourth = self.view;
    }
    /// The record and the key's identifier, from all openings.
    fn publish(&mut self, entries: &[Entry]) {
        let (mut t, mut digests) = (vec![[0u32; 256]; self.d.row.k2()], Vec::new());
        for a in 0..entries.len() {
            add_image(&mut t, &entries[a].body);
            digests.extend_from_slice(&labels::opening(&entries[a].body));
        }
        self.record = record::record(&self.d, &self.rho, &mut t, &self.salt, &digests);
        self.kid = record::identifier(&self.d, &self.first, &self.record);
    }
    /// Tests the signed entries of the open round, which all holds, and closes it. A failed test changes nothing.
    pub(crate) fn close(&mut self, all: &[u8], entries: &[Entry]) -> Result<(), Abort> {
        require(self.failing(entries))?;
        self.view = labels::view(&self.view, self.round, all);
        match self.round {
            1 => {
                self.first = self.view;
                self.pledges = bodies(entries);
            }
            4 => self.toss(entries),
            5 => self.commitments = bodies(entries),
            7 => self.publish(entries),
            _ => (),
        }
        self.round += 1;
        Ok(())
    }
}
