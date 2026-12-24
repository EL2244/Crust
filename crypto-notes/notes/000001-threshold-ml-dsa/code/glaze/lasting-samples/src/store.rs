//! The store of a party, its list of marks, and both as a process holds them.
use crate::error::{Abort, Wiped, check};
use crate::member::Member;
use crate::params::{COLUMNS, Form};
use crate::ring;
use crate::samples::{On, Toward};
use crate::zq::{self, Zq};
use core::hint::black_box;
use mldsa::keccak::Xof;
use moulin_core::secret::Secret;
use moulin_mpc::channel::same;
use zeroize::Zeroizing;

#[path = "../../lasting/src/ext.rs"]
mod ext;
pub(crate) use ext::Load;

/// Bytes of the head: form, key, party, T, N, name and sid.
const HEAD: usize = 5 + 64 + 3 + 64 + 64;
const TAG: usize = 32;
/// Bytes of a list of marks: a bit for each party, and the tag.
pub const MARKS_BYTES: usize = 4 + TAG;
const WIPE: usize = 1 << 14;

/// What a set-up leaves at a party.
pub struct Store {
    pub(crate) form: Form,
    pub(crate) key: [u8; 64],
    pub(crate) party: usize,
    pub(crate) threshold: usize,
    pub(crate) name: [u8; 64],
    pub(crate) sid: [u8; 64],
    /// The share of sk and tr, as coefficients.
    pub(crate) share: Secret<Vec<Zq>>,
    /// The own secret os.
    pub(crate) own: Secret<Vec<i32>>,
    /// By partner in rising order, the own number left out.
    pub(crate) provers: Vec<Toward>,
    pub(crate) verifiers: Vec<On>,
    /// The own key, under which both tags are made. It is not written, and a move of the store does not copy it.
    pub(crate) own_key: Box<Zeroizing<[u8; 32]>>,
}

/// No entry of an own secret lies outside [-2^8, 2^8).
const OWN_BITS: usize = 9;

/// Bytes of the long and joined tags, or keys, for one partner.
fn part(form: &Form) -> usize {
    3 * COLUMNS * form.long() + zq::bytes(form.keyed())
}

/// Appends long tags or keys in three bytes each, and the joined ones.
fn put(long: &[i32], joined: &[Zq], out: &mut Vec<u8>) {
    for x in 0..long.len() {
        out.extend_from_slice(&(long[x] as u32).to_le_bytes()[..3]);
    }
    zq::pack(joined, out);
}

/// Appends numbers of so many bits with a sign, each moved up by half its range, in two bytes.
fn put_small(values: &[i32], bits: usize, out: &mut Vec<u8>) {
    for x in 0..values.len() {
        out.extend_from_slice(&(values[x].wrapping_add(1 << (bits - 1)) as u32).to_le_bytes()[..2]);
    }
}

/// Such numbers. It sets off unless each lies in its range.
fn get_small(bytes: &[u8], bits: usize, off: &mut u64) -> Secret<Vec<i32>> {
    let mut out = Secret::new(vec![0i32; bytes.len() / 2]);
    for x in 0..out.len() {
        let value = bytes[2 * x] as i32 | (bytes[2 * x + 1] as i32) << 8;
        *off |= (value >> bits) as u64;
        out[x] = value.wrapping_sub(1 << (bits - 1));
    }
    out
}

/// Long and joined tags or keys. It sets off unless each residue lies below Q.
fn get(form: &Form, bytes: &[u8], off: &mut u64) -> (Secret<Vec<i32>>, Secret<Vec<Zq>>) {
    let mut long = Secret::new(vec![0i32; COLUMNS * form.long()]);
    for x in 0..long.len() {
        long[x] = u32::from_le_bytes([0, bytes[3 * x], bytes[3 * x + 1], bytes[3 * x + 2]]) as i32 >> 8;
    }
    let (joined, past) = zq::unpack_masked(&bytes[3 * long.len()..], form.keyed());
    *off |= past;
    (long, Secret::new(joined))
}

fn tag(own: &[u8; 32], label: &[u8], bytes: &[u8]) -> [u8; TAG] {
    let mut out = [0u8; TAG];
    Xof::kmac256(own, label).with(bytes).finish_kmac_xof().squeeze(&mut out);
    out
}

/// The bytes of a list of marks, which are wiped when they are dropped. The translation to Lean reads them as Vec.
#[cfg(not(lean))]
type Marks = Zeroizing<Vec<u8>>;
#[cfg(lean)]
type Marks = Vec<u8>;

/// The empty list of a new store, which shows no verdict, as plain bytes.
#[cfg(not(lean))]
macro_rules! plain {
    ($marks:expr) => {
        $marks.to_vec()
    };
}

#[cfg(lean)]
macro_rules! plain {
    ($marks:expr) => {
        $marks
    };
}

/// The list of marks under a tag that names store and party.
fn record(own: &[u8; 32], name: &[u8; 64], party: usize, marks: u32) -> Marks {
    let (mut named, mut out) = (Zeroizing::new(Vec::with_capacity(69)), Vec::with_capacity(MARKS_BYTES));
    named.extend_from_slice(name);
    named.push(party as u8);
    named.extend_from_slice(&marks.to_le_bytes());
    out.extend_from_slice(&marks.to_le_bytes());
    out.extend_from_slice(&tag(own, b"glaze-samples/marks", &named));
    #[cfg(not(lean))]
    let out = Zeroizing::new(out);
    out
}

/// What the head holds before name and sid.
fn owner(form: &Form, key: &[u8; 64], numbers: [usize; 3]) -> Vec<u8> {
    let mut out = form.bytes().to_vec();
    out.extend_from_slice(key);
    out.extend_from_slice(&[numbers[0] as u8, numbers[1] as u8, numbers[2] as u8]);
    out
}

impl Store {
    /// The name, which is public.
    pub fn name(&self) -> &[u8; 64] {
        &self.name
    }

    /// The length of the bytes.
    pub fn size(form: &Form, parties: usize) -> usize {
        HEAD + zq::bytes(form.dealt())
            + 2 * form.long()
            + (parties - 1) * (2 * part(form) + 2 * COLUMNS)
            + TAG
    }

    /// The bytes of the store and of its empty list of marks, each under a tag of the own key. The host writes the
    /// list first.
    pub fn write(self) -> (Zeroizing<Vec<u8>>, Vec<u8>) {
        ct::wiped!(WIPE, {
            let (own, parties) = (&self.own_key, self.provers.len() + 1);
            let mut out = Zeroizing::new(Vec::with_capacity(Store::size(&self.form, parties)));
            out.extend_from_slice(&owner(&self.form, &self.key, [self.party, self.threshold, parties]));
            out.extend_from_slice(&self.name);
            out.extend_from_slice(&self.sid);
            zq::pack(&self.share, &mut out);
            put_small(&self.own, OWN_BITS, &mut out);
            for k in 0..parties - 1 {
                let (p, v) = (&self.provers[k], &self.verifiers[k]);
                put(&p.long, &p.joined, &mut out);
                put_small(&v.digits, self.form.digit(), &mut out);
                put(&v.long, &v.joined, &mut out);
            }
            let made = tag(own, b"glaze-samples/store", &out);
            out.extend_from_slice(&made);
            (out, plain!(record(own, &self.name, self.party, 0)))
        })
    }

    /// The store of these bytes, after the tests of length, owner, tag and ranges.
    fn read(member: &Member, bytes: &[u8]) -> Result<Store, Abort> {
        check(Abort::Faulty, bytes.len() > HEAD)?;
        ct::open_slice(&bytes[..HEAD]);
        let form = Form::read(&bytes[..5]).ok_or(Abort::Task)?;
        let (party, threshold, parties) = (member.party(), member.threshold(), member.parties());
        check(Abort::Task, bytes.starts_with(&owner(&form, member.key(), [party, threshold, parties])))?;
        check(Abort::Faulty, bytes.len() == Store::size(&form, parties))?;
        let end = bytes.len() - TAG;
        let due = tag(member.pair(party), b"glaze-samples/store", &bytes[..end]);
        check(Abort::Faulty, same(&due, &bytes[end..]))?;
        let (mut name, mut sid, from) = ([0u8; 64], [0u8; 64], HEAD + zq::bytes(form.dealt()));
        name.copy_from_slice(&bytes[HEAD - 128..HEAD - 64]);
        sid.copy_from_slice(&bytes[HEAD - 64..HEAD]);
        let (share, mut off) = zq::unpack_masked(&bytes[HEAD..from], form.dealt());
        let (share, mut at, size) = (Secret::new(share), from + 2 * form.long(), part(&form));
        let own = get_small(&bytes[from..at], OWN_BITS, &mut off);
        let (mut provers, mut verifiers) = (Vec::with_capacity(parties - 1), Vec::with_capacity(parties - 1));
        for _ in 0..parties - 1 {
            let (long, joined) = get(&form, &bytes[at..at + size], &mut off);
            provers.push(Toward { long, joined });
            at += size + 2 * COLUMNS;
            let digits = get_small(&bytes[at - 2 * COLUMNS..at], form.digit(), &mut off);
            let (long, joined) = get(&form, &bytes[at..at + size], &mut off);
            verifiers.push(On { digits, long, joined });
            at += size;
        }
        check(Abort::Faulty, black_box(off) == 0)?;
        let (key, own_key) = (*member.key(), Box::new(Zeroizing::new(*member.pair(party))));
        Ok(Store { form, key, party, threshold, name, sid, share, own, provers, verifiers, own_key })
    }
}

/// A store with its marks. One value serves all sessions and pools on this store, and each step takes it.
pub struct Loaded {
    pub(crate) store: Store,
    /// The share at the roots.
    pub(crate) hat: Secret<Vec<Zq>>,
    /// Secret while a write is owed, and so in a box that a move leaves in place.
    marks: Wiped<u32>,
    owed: bool,
    /// The digest of the member under which the store was loaded.
    keys: Box<Zeroizing<[u8; 32]>>,
    load: Load,
}

/// A list of marks that the host must write durably before any step goes on. Its bytes repeat after a pass, so neither
/// the time nor a failure of its write may show a verdict.
pub struct Write(Marks, Load);

impl Write {
    /// The bytes, of one length whatever the verdicts.
    pub fn bytes(&self) -> &[u8] {
        &self.0
    }
}

/// Loads a store with its marks, after tests of both tags, form, key, party and committee. The list may not be durable
/// yet, so its write is owed: no step and no call of marked passes before the host has written it anew and reports it.
pub fn load(member: &Member, store: &[u8], marks: &[u8]) -> Result<(Loaded, Write), Abort> {
    ct::wiped!(WIPE, {
        let mut loaded = Loaded::load(member, store, marks)?;
        let write = loaded.mark(&[], &[]);
        Ok((loaded, write))
    })
}

impl Loaded {
    /// The tests of a load. The list stays unopened, and the caller owes its write at once.
    fn load(member: &Member, store: &[u8], marks: &[u8]) -> Result<Loaded, Abort> {
        ct::wiped!(WIPE, {
            let store = Store::read(member, store)?;
            check(Abort::Faulty, marks.len() == MARKS_BYTES)?;
            let list = u32::from_le_bytes([marks[0], marks[1], marks[2], marks[3]]);
            check(Abort::Faulty, same(&record(&store.own_key, &store.name, store.party, list), marks))?;
            let mut hat = Secret::new(store.share.to_vec());
            ring::forward(&mut hat);
            Ok(Loaded {
                store,
                hat,
                marks: Wiped::new(list),
                owed: false,
                keys: Box::new(member.digest()),
                load: Load::fresh(),
            })
        })
    }

    /// The name of the store.
    pub fn name(&self) -> &[u8; 64] {
        &self.store.name
    }

    /// The form.
    pub fn form(&self) -> Form {
        self.store.form
    }

    /// The marked parties, once the last list is written.
    pub fn marked(&self) -> Result<Vec<usize>, Abort> {
        check(Abort::Unwritten, !self.owed)?;
        let mut out = Vec::new();
        for j in 0..self.store.provers.len() + 1 {
            if *self.marks >> j & 1 == 1 {
                out.push(j);
            }
        }
        Ok(out)
    }

    /// The name of this load.
    pub(crate) fn load_name(&self) -> Load {
        self.load.copy()
    }

    /// Whether the store was loaded under this member, with all its keys.
    pub(crate) fn serves(&self, member: &Member) -> bool {
        same(&self.keys[..], &member.digest()[..])
    }

    /// The test that opens each step: this load, no write owed, and no member of the set marked.
    pub(crate) fn admits(&self, load: &Load, set: &[usize]) -> Result<(), Abort> {
        check(Abort::Task, load.same(&self.load))?;
        check(Abort::Unwritten, !self.owed)?;
        let (mut inside, mut marked) = (true, 0);
        for i in 0..set.len() {
            inside &= set[i] <= self.store.provers.len();
            marked |= *self.marks >> (set[i] % 32) & 1;
        }
        check(Abort::Task, inside)?;
        check(Abort::Marked, marked == 0)
    }

    /// Marks parties[i] where failed[i] is not zero, in fixed time, and owes a write.
    pub(crate) fn mark(&mut self, parties: &[usize], failed: &[u64]) -> Write {
        for i in 0..parties.len() {
            let any = black_box((failed[i] | failed[i].wrapping_neg()) >> 63);
            *self.marks |= (any as u32) << parties[i];
        }
        self.owed = true;
        Write(record(&self.store.own_key, &self.store.name, self.store.party, *self.marks), self.load_name())
    }

    /// The host has written these bytes durably. A list other than the one owed is refused.
    pub fn written(&mut self, write: Write) -> Result<(), Abort> {
        ct::wiped!(1 << 12, {
            check(Abort::State, self.owed && write.1.same(&self.load))?;
            check(
                Abort::State,
                same(&record(&self.store.own_key, &self.store.name, self.store.party, *self.marks), &write.0),
            )?;
            (*self.marks, self.owed) = (ct::open(*self.marks), false);
            Ok(())
        })
    }

    /// What the party keeps toward partner j, as prover and as verifier.
    pub(crate) fn toward(&self, j: usize) -> (&Toward, &On) {
        let k = j - (j > self.store.party) as usize;
        (&self.store.provers[k], &self.store.verifiers[k])
    }
}

/// Views for tests.
#[cfg(feature = "lab")]
pub mod lab {
    use super::*;

    impl Store {
        /// The share.
        pub fn share(&mut self) -> &mut [Zq] {
            &mut self.share
        }

        /// The own secret.
        pub fn own(&mut self) -> &mut [i32] {
            &mut self.own
        }

        /// The sid of the set-up.
        pub fn sid(&self) -> &[u8; 64] {
            &self.sid
        }

        /// The parts toward partner j.
        pub fn parts(&mut self, j: usize) -> (&mut Toward, &mut On) {
            let k = j - (j > self.party) as usize;
            (&mut self.provers[k], &mut self.verifiers[k])
        }
    }

    /// A true tag on changed bytes of a store.
    pub fn retag(member: &Member, bytes: &mut [u8]) {
        let end = bytes.len() - TAG;
        let made = tag(member.pair(member.party()), b"glaze-samples/store", &bytes[..end]);
        bytes[end..].copy_from_slice(&made);
    }

    impl Loaded {
        /// A load whose write the host has reported.
        pub fn settled(member: &Member, store: &[u8], marks: &[u8]) -> Result<Loaded, Abort> {
            let (mut loaded, write) = load(member, store, marks)?;
            loaded.written(write)?;
            Ok(loaded)
        }

        /// The parts that steps read toward partner j.
        pub fn facing(&self, j: usize) -> (&Toward, &On) {
            self.toward(j)
        }

        /// The store.
        pub fn store(&mut self) -> &mut Store {
            &mut self.store
        }

        /// The test that opens each step.
        pub fn lets(&self, name: &[u8; 64], set: &[usize]) -> Result<(), Abort> {
            check(Abort::Task, *name == self.store.name)?;
            self.admits(&self.load, set)
        }

        /// Marks, as after column tests.
        pub fn tested(&mut self, parties: &[usize], failed: &[u64]) -> Write {
            self.mark(parties, failed)
        }
    }
}
