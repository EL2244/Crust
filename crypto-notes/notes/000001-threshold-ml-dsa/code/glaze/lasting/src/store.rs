//! The store of a party, its list of marks, and both as a process holds them.
use crate::code::{self, Table};
use crate::columns::{Prover, Verifier};
use crate::error::{Abort, Wiped, check};
pub(crate) use crate::ext::Load;
use crate::member::Member;
use crate::params::{COLUMNS, Form};
use crate::ring;
use crate::trees::{Names, Punctured};
use crate::zq::{self, Zq};
use core::hint::black_box;
use mldsa::keccak::Xof;
use moulin_core::secret::Secret;
use moulin_mpc::channel::same;
use zeroize::Zeroizing;

/// Bytes of the head: form, key, party, T, N, name and sid.
const HEAD: usize = 3 + 64 + 3 + 64 + 64;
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
    /// By partner in rising order, the own number left out.
    pub(crate) provers: Vec<Prover>,
    pub(crate) verifiers: Vec<Verifier>,
    /// The own key, under which both tags are made. It is not written, and a move of the store leaves no copy.
    pub(crate) own: Box<Zeroizing<[u8; 32]>>,
}

/// The lengths of the parts for one partner: roots, tags, digits, paths and keys.
fn parts(form: &Form) -> [usize; 5] {
    let table = zq::bytes(COLUMNS * form.rows());
    [32 * COLUMNS, table, 2 * COLUMNS, 32 * COLUMNS * form.digit(), table]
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
    out.extend_from_slice(&tag(own, b"glaze-lasting/marks", &named));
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
        let p = parts(form);
        HEAD + zq::bytes(form.dealt()) + (parties - 1) * (p[0] + p[1] + p[2] + p[3] + p[4]) + TAG
    }

    /// The bytes of the store and of its empty list of marks, each under a tag of the own key. The host writes the
    /// list first.
    pub fn write(self) -> (Zeroizing<Vec<u8>>, Vec<u8>) {
        ct::wiped!(WIPE, {
            let (own, parties) = (&self.own, self.provers.len() + 1);
            let mut out = Zeroizing::new(Vec::with_capacity(Store::size(&self.form, parties)));
            out.extend_from_slice(&owner(&self.form, &self.key, [self.party, self.threshold, parties]));
            out.extend_from_slice(&self.name);
            out.extend_from_slice(&self.sid);
            zq::pack(&self.share, &mut out);
            for k in 0..parties - 1 {
                let (p, v) = (&self.provers[k], &self.verifiers[k]);
                out.extend_from_slice(&p.roots);
                zq::pack(&p.tags.data, &mut out);
                for c in 0..COLUMNS {
                    out.extend_from_slice(&v.held.digits[c].to_le_bytes());
                }
                out.extend_from_slice(&v.held.paths);
                zq::pack(&v.keys.data, &mut out);
            }
            let made = tag(own, b"glaze-lasting/store", &out);
            out.extend_from_slice(&made);
            (out, plain!(record(own, &self.name, self.party, 0)))
        })
    }

    /// The parts for partner j, and 0 just if all values lie in their ranges.
    fn take(&mut self, j: usize, bytes: &[u8]) -> u64 {
        let (p, rows, depth) = (parts(&self.form), self.form.rows(), self.form.digit());
        let at = [p[0], p[0] + p[1], p[0] + p[1] + p[2], p[0] + p[1] + p[2] + p[3]];
        let (tags, first) = zq::unpack_masked(&bytes[at[0]..at[1]], COLUMNS * rows);
        let (keys, second) = zq::unpack_masked(&bytes[at[3]..], COLUMNS * rows);
        let (mut digits, mut off) = (Secret::new(vec![0u16; COLUMNS]), first | second);
        for c in 0..COLUMNS {
            digits[c] = bytes[at[1] + 2 * c] as u16 | (bytes[at[1] + 2 * c + 1] as u16) << 8;
            off |= (digits[c] >> depth) as u64;
        }
        let (roots, paths) =
            (Secret::new(bytes[..at[0]].to_vec()), Secret::new(bytes[at[2]..at[3]].to_vec()));
        let (tags, keys) = (Table { rows, data: Secret::new(tags) }, Table { rows, data: Secret::new(keys) });
        self.provers.push(Prover { names: Names::new(&self.sid, self.party, j, 0), depth, roots, tags });
        let held = Punctured { digits, paths };
        self.verifiers.push(Verifier { names: Names::new(&self.sid, j, self.party, 0), depth, held, keys });
        off
    }

    /// The store of these bytes, after the tests of length, owner, tag and ranges.
    fn read(member: &Member, bytes: &[u8]) -> Result<Store, Abort> {
        check(Abort::Faulty, bytes.len() > HEAD)?;
        ct::open_slice(&bytes[..HEAD]);
        let form = Form::read(&bytes[..3]).ok_or(Abort::Task)?;
        let (party, threshold, parties) = (member.party(), member.threshold(), member.parties());
        check(Abort::Task, bytes.starts_with(&owner(&form, member.key(), [party, threshold, parties])))?;
        check(Abort::Faulty, bytes.len() == Store::size(&form, parties))?;
        let end = bytes.len() - TAG;
        check(
            Abort::Faulty,
            same(&tag(member.pair(party), b"glaze-lasting/store", &bytes[..end]), &bytes[end..]),
        )?;
        let (mut name, mut sid, from) = ([0u8; 64], [0u8; 64], HEAD + zq::bytes(form.dealt()));
        name.copy_from_slice(&bytes[HEAD - 128..HEAD - 64]);
        sid.copy_from_slice(&bytes[HEAD - 64..HEAD]);
        let (share, mut off) = zq::unpack_masked(&bytes[HEAD..from], form.dealt());
        let (provers, verifiers) = (Vec::with_capacity(parties - 1), Vec::with_capacity(parties - 1));
        let (key, share, own) =
            (*member.key(), Secret::new(share), Box::new(Zeroizing::new(*member.pair(party))));
        let mut store = Store { form, key, party, threshold, name, sid, share, provers, verifiers, own };
        let each = (end - from) / (parties - 1);
        for k in 0..parties - 1 {
            off |= store.take(k + (k >= party) as usize, &bytes[from + each * k..from + each * (k + 1)]);
        }
        check(Abort::Faulty, black_box(off) == 0)?;
        Ok(store)
    }
}

/// A store with its marks. One value serves all sessions and pools on this store, and each step takes it.
pub struct Loaded {
    pub(crate) store: Store,
    /// The share at the roots.
    pub(crate) hat: Secret<Vec<Zq>>,
    /// The lasting rows at the columns.
    pub(crate) rows: Table,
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
            check(Abort::Faulty, same(&record(&store.own, &store.name, store.party, list), marks))?;
            let mut hat = Secret::new(store.share.to_vec());
            ring::forward(&mut hat);
            let rows = code::encode(&store.share[..store.form.keyed()]);
            Ok(Loaded {
                store,
                hat,
                rows,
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
        Write(record(&self.store.own, &self.store.name, self.store.party, *self.marks), self.load_name())
    }

    /// The host has written these bytes durably. A list other than the one owed is refused.
    pub fn written(&mut self, write: Write) -> Result<(), Abort> {
        ct::wiped!(WIPE, {
            check(Abort::State, self.owed && write.1.same(&self.load))?;
            check(
                Abort::State,
                same(&record(&self.store.own, &self.store.name, self.store.party, *self.marks), &write.0),
            )?;
            (*self.marks, self.owed) = (ct::open(*self.marks), false);
            Ok(())
        })
    }

    /// What the party keeps toward partner j, as prover and as verifier.
    pub(crate) fn toward(&self, j: usize) -> (&Prover, &Verifier) {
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

        /// The parts toward partner j.
        pub fn parts(&mut self, j: usize) -> (&mut Prover, &mut Verifier) {
            let k = j - (j > self.party) as usize;
            (&mut self.provers[k], &mut self.verifiers[k])
        }
    }

    /// A true tag on changed bytes of a store.
    pub fn retag(member: &Member, bytes: &mut [u8]) {
        let end = bytes.len() - TAG;
        let made = tag(member.pair(member.party()), b"glaze-lasting/store", &bytes[..end]);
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
        pub fn facing(&self, j: usize) -> (&Prover, &Verifier) {
            self.toward(j)
        }

        /// The store.
        pub fn store(&mut self) -> &mut Store {
            &mut self.store
        }

        /// The lasting rows at the columns.
        pub fn rows(&self) -> &Table {
            &self.rows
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
