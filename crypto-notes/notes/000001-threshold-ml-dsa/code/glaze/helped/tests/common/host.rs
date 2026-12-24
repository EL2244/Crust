//! A sample host: the process of one party, over a folder that stands for its disk. It shows how the duties of section 8
//! of specs/glaze-helped.md and of section 10 of specs/pingo.md can be met. Swap, core files, limits on memory,
//! the transport, the channel of the description and the group's agreement on a kid stay outside.
#[path = "host_ahead.rs"]
pub mod ahead;
#[path = "host_dealt.rs"]
pub mod dealt;

use glaze_helped::key::{Key, Outside, Store};
use glaze_helped::keygen::{self, KeyGen, Next};
use glaze_helped::session::{Approval, Pool};
use glaze_helped::{Abort, Layout};
use std::collections::HashMap;
use std::fs::{self, File};
use std::io::Write;
use std::os::fd::OwnedFd;
use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use zeroize::Zeroizing;

pub type Digest = [u8; 64];
/// The machine's source of secret bytes.
pub type Source = Box<dyn FnMut() -> [u8; 64] + Send>;

/// Why the host gave no reply.
#[derive(Debug, PartialEq, Eq)]
pub enum No {
    /// A duty of the host bars the call. It may have read the source or raised the count of runs, no more.
    Duty(&'static str),
    /// A step of the protocol refused.
    Step(Abort),
    /// The disk failed.
    Disk,
}

impl From<Abort> for No {
    fn from(a: Abort) -> No {
        No::Step(a)
    }
}

impl From<std::io::Error> for No {
    fn from(_: std::io::Error) -> No {
        No::Disk
    }
}

/// What the operator sets.
#[derive(Clone, Copy)]
pub struct Limits {
    /// The one link, authenticated by the transport, on which relay and coordinator are heard.
    pub link: u64,
    /// A digest that two builds share only if they form all values of a key alike.
    pub build: [u8; 32],
    /// Runs of key generation under the lasting seed, over all starts.
    pub runs: u64,
    /// Pools in flight.
    pub pools: usize,
    /// Blocks of a pool (of a series, with helpers ahead), and attempts of a block.
    pub most: Layout,
}

/// The steps of a pool after Name. At Reveal the coordinator names context and message, which pick an approval.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Step<'a> {
    Start,
    Coins,
    Toss,
    Ready,
    Commit,
    Reveal(&'a [u8], &'a [u8]),
    Score,
    Prove,
    Answer,
}

/// A pool, and the last message with its number, kind and reply.
struct Open {
    pool: Pool,
    key: Arc<Key>,
    last: (u64, u8, Vec<u8>, Vec<u8>),
}

/// One process. All that it holds but its folder ends with it.
pub struct Host {
    dir: PathBuf,
    _lock: File,
    party: usize,
    description: Vec<u8>,
    limits: Limits,
    source: Source,
    runs: HashMap<u64, KeyGen>,
    store: Option<Store>,
    keys: Vec<Arc<Key>>,
    inside: Vec<Approval>,
    outside: Vec<Outside>,
    pools: HashMap<u64, Open>,
    early: ahead::State,
    dealt: dealt::State,
}

/// What stands for did until the first run. It is not zero, so that a zeroed field binds the seed to nothing new.
const UNUSED: [u8; 64] = [0x5a; 64];

/// Writes a file whole and durably. With fresh set, it replaces nothing.
pub fn put(dir: &Path, name: &str, bytes: &[u8], fresh: bool) -> Result<(), No> {
    let (part, whole) = (dir.join("part"), dir.join(name));
    clear(&part)?;
    let mut file = File::options().write(true).create_new(true).mode(0o600).open(&part)?;
    file.write_all(bytes)?;
    file.sync_all()?;
    if fresh {
        fs::hard_link(&part, &whole)?;
        fs::remove_file(&part)?;
    } else {
        fs::rename(&part, &whole)?;
    }
    Ok(File::open(dir)?.sync_all()?)
}

/// Reads a file, if it is there. Any other failure is an error. Counts and did are never taken as absent.
fn get(dir: &Path, name: &str) -> Result<Option<Zeroizing<Vec<u8>>>, No> {
    match fs::read(dir.join(name)) {
        Ok(bytes) => Ok(Some(Zeroizing::new(bytes))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(_) => Err(No::Disk),
    }
}

/// Overwrites a file and removes it, as a best effort on disks that move blocks.
fn wipe(path: &Path) -> Result<(), No> {
    let mut file = File::options().write(true).open(path)?;
    file.write_all(&vec![0; file.metadata()?.len() as usize])?;
    file.sync_all()?;
    Ok(fs::remove_file(path)?)
}

/// Removes what a crash left of a write. It may be a second name of a finished file, which must keep its bytes.
fn clear(part: &Path) -> Result<(), No> {
    match fs::metadata(part) {
        Ok(left) if left.nlink() > 1 => Ok(fs::remove_file(part)?),
        Ok(_) => wipe(part),
        Err(_) => Ok(()),
    }
}

/// A count as it stands on disk, beside its complement, so that a file of zeros is no count.
fn counted(x: u64) -> Vec<u8> {
    [x.to_le_bytes(), (!x).to_le_bytes()].concat()
}

/// Raises a count on disk, and gives its new value. Enrolment wrote it, so a missing count is a failure.
fn raise(dir: &Path, name: &str) -> Result<u64, No> {
    let kept = get(dir, name)?.ok_or(No::Disk)?;
    let old = u64::from_le_bytes(*kept.first_chunk().ok_or(No::Disk)?);
    if kept[..] != counted(old) {
        return Err(No::Disk);
    }
    put(dir, name, &counted(old + 1), false)?;
    Ok(old + 1)
}

/// The lasting seed and, in the same file so that neither is lost alone, the did that it serves.
fn lasting(dir: &Path) -> Result<Option<Zeroizing<Vec<u8>>>, No> {
    let kept = get(dir, "seed")?;
    if kept.as_ref().is_none_or(|x| x.len() == 128) { Ok(kept) } else { Err(No::Disk) }
}

fn file(kind: &str, kid: &Digest, party: usize) -> String {
    format!("{kind}-{}-{party}", harness::hex(&kid[..]))
}

/// Makes a new folder that its owner alone can read, draws the lasting seed, and gives the keys for the description.
pub fn enrol(dir: &Path, mut source: Source) -> Result<Vec<u8>, No> {
    fs::DirBuilder::new().mode(0o700).create(dir)?;
    let (seed, mut kept) = (Zeroizing::new(source()), Zeroizing::new([0; 128]));
    kept[..64].copy_from_slice(&seed[..]);
    kept[64..].copy_from_slice(&UNUSED);
    put(dir, "calls", &counted(0), true)?;
    put(dir, "runs", &counted(0), true)?;
    put(dir, "seed", &kept[..], true)?;
    Ok(keygen::enrol(&seed))
}

/// Whether the group may name a kid: each of the n parties has said itself that it has loaded it. The kid comes from the
/// group's one record, which lies outside the hosts. Hosts that are told two kids wipe both keys.
pub fn all_loaded(words: &[(Digest, usize)], kid: &Digest, n: usize) -> bool {
    (0..n).all(|i| words.contains(&(*kid, i)))
}

impl Host {
    /// Starts a process on the description that the operator trusts. One process at a time holds the folder. If the
    /// group has named a kid, it loads the key and ends an erasure that a crash cut short. If Load fails, it holds no key
    /// until the last delivery and the name come again.
    pub fn start(
        dir: &Path,
        party: usize,
        description: &[u8],
        limits: Limits,
        source: Source,
    ) -> Result<Host, No> {
        // A new pipe shows who runs this process.
        let (own, folder) = (File::from(OwnedFd::from(std::io::pipe()?.0)).metadata()?, fs::metadata(dir)?);
        if folder.uid() != own.uid() {
            return Err(No::Duty("another user owns the folder"));
        }
        if folder.mode() & 0o077 != 0 {
            return Err(No::Duty("others can reach the folder"));
        }
        let lock = File::open(dir)?;
        lock.try_lock().map_err(|_| No::Duty("another process holds the folder"))?;
        // Once a kid is named, Load tests did and no run starts, so an erasure that tore the file bars nothing.
        let bound = |x: Zeroizing<Vec<u8>>| x[64..] != UNUSED && x[64..] != keygen::digest(description);
        if lasting(dir)?.is_some_and(bound) && get(dir, "named")?.is_none() {
            return Err(No::Duty("the lasting seed serves another description"));
        }
        let mut host = Host {
            dir: dir.into(),
            _lock: lock,
            party,
            description: description.to_vec(),
            limits,
            source,
            runs: HashMap::new(),
            store: None,
            keys: Vec::new(),
            inside: Vec::new(),
            outside: Vec::new(),
            pools: HashMap::new(),
            early: Default::default(),
            dealt: Default::default(),
        };
        if let Some(kid) = host.named()?
            && host.take_up(&kid) == Err(No::Disk)
        {
            return Err(No::Disk);
        }
        Ok(host)
    }

    /// 64 bytes of the source, with a number over the first 16 that no two calls share and no start sets back. The
    /// number holds the party and a part of did, for stores that read one source.
    fn fresh(&mut self) -> Result<(u64, Zeroizing<[u8; 64]>), No> {
        let (count, mut out) = (raise(&self.dir, "calls")?, Zeroizing::new((self.source)()));
        out[..8].copy_from_slice(&count.to_le_bytes());
        out[8..10].copy_from_slice(&(self.party as u16).to_le_bytes());
        out[10..16].copy_from_slice(&keygen::digest(&self.description)[..6]);
        Ok((count, out))
    }

    fn short(&mut self) -> Zeroizing<[u8; 32]> {
        let long = Zeroizing::new((self.source)());
        Zeroizing::new(core::array::from_fn(|i| long[i]))
    }

    fn heard(&self, link: u64) -> Result<(), No> {
        if link == self.limits.link { Ok(()) } else { Err(No::Duty("another link")) }
    }

    /// Round 1 of a new run, on the operator's word, with its handle. did is on disk before the message leaves.
    pub fn deal(&mut self) -> Result<(u64, Vec<u8>), No> {
        if self.named()?.is_some() {
            return Err(No::Duty("a key is named"));
        }
        let kept = lasting(&self.dir)?.ok_or(No::Disk)?;
        let seed = Zeroizing::new(*kept.first_chunk().ok_or(No::Disk)?);
        if raise(&self.dir, "runs")? > self.limits.runs {
            return Err(No::Duty("too many runs"));
        }
        let (handle, fresh) = self.fresh()?;
        // A seed that has served no run takes the description of its first run that passes.
        let marked = *kept.last_chunk().ok_or(No::Disk)?;
        let served = if marked == UNUSED { keygen::digest(&self.description) } else { marked };
        let (run, out) = KeyGen::start(&seed, &served, self.party, &self.description, &fresh)?;
        let file = File::options().write(true).open(self.dir.join("seed"))?;
        file.write_all_at(&served, 64)?;
        file.sync_all()?;
        self.runs.insert(handle, run);
        Ok((handle, out))
    }

    /// The next round of a run. The string is on disk before the signature leaves, in a new file under kid and party that
    /// ends in the digest of the build.
    pub fn reply(&mut self, link: u64, handle: u64, message: &[u8]) -> Result<Vec<u8>, No> {
        self.heard(link)?;
        let run = self.runs.remove(&handle).ok_or(No::Duty("no such run"))?;
        match run.reply(message)? {
            Next::Send(run, out) => {
                self.runs.insert(handle, *run);
                Ok(out)
            }
            Next::Certify(_, string, out) => {
                let (party, kid, _) = keygen::named(&self.description, &string)?;
                let marked = Zeroizing::new([&string[..], &self.limits.build].concat());
                put(&self.dir, &file("string", &kid, party), &marked, true)?;
                Ok(out)
            }
        }
    }

    /// Load on the own string for this kid, under the build of its run.
    fn load(&self, kid: &Digest, certificate: &[u8]) -> Result<Store, No> {
        let string = get(&self.dir, &file("string", kid, self.party))?.ok_or(No::Duty("no such string"))?;
        let string =
            string.strip_suffix(&self.limits.build).ok_or(No::Duty("another build made the string"))?;
        Ok(keygen::load(&self.description, (kid, self.party), string, certificate)?)
    }

    /// The last delivery, from anyone and at any time. It gives the word that the operator passes to the group.
    pub fn certify(&mut self, kid: &Digest, certificate: &[u8]) -> Result<(Digest, usize), No> {
        self.load(kid, certificate)?;
        put(&self.dir, &file("certificate", kid, self.party), certificate, false)?;
        Ok((*kid, self.party))
    }

    /// Record and certificate of a certified key, for anyone.
    pub fn hand_out(&self, kid: &Digest) -> Result<(Vec<u8>, Vec<u8>), No> {
        let none = || No::Duty("no certificate");
        let certificate = get(&self.dir, &file("certificate", kid, self.party))?.ok_or_else(none)?;
        let string = get(&self.dir, &file("string", kid, self.party))?.ok_or_else(none)?;
        Ok((keygen::named(&self.description, &string)?.2, certificate.to_vec()))
    }

    fn named(&self) -> Result<Option<Digest>, No> {
        get(&self.dir, "named")?.map(|x| Digest::try_from(&x[..]).map_err(|_| No::Disk)).transpose()
    }

    /// The group's word on the kid in use, from the operator and never from the coordinator. It is taken once, and only
    /// after the own Load has passed.
    pub fn name(&mut self, kid: &Digest) -> Result<(), No> {
        if self.named()?.is_some_and(|old| old != *kid) {
            return Err(No::Duty("the group has named another kid"));
        }
        let certificate = get(&self.dir, &file("certificate", kid, self.party))?;
        self.load(kid, &certificate.ok_or(No::Duty("no certificate"))?)?;
        put(&self.dir, "named", kid, false)?;
        self.take_up(kid)
    }

    /// Loads the named key, and then ends all runs, and wipes the lasting seed and the own strings of other runs.
    fn take_up(&mut self, kid: &Digest) -> Result<(), No> {
        let certificate = get(&self.dir, &file("certificate", kid, self.party))?;
        let store = self.load(kid, &certificate.ok_or(No::Duty("no certificate"))?)?;
        self.runs.clear();
        clear(&self.dir.join("part"))?;
        let keep = file("string", kid, self.party);
        for entry in fs::read_dir(&self.dir)? {
            let (name, path) = entry.map(|e| (e.file_name().to_string_lossy().into_owned(), e.path()))?;
            let other = name.starts_with("string-") && name != keep;
            if other || name == "seed" {
                wipe(&path)?;
            }
        }
        self.store.get_or_insert(store);
        Ok(())
    }

    fn store(&self) -> Result<&Store, No> {
        self.store.as_ref().ok_or(No::Duty("no key is loaded"))
    }

    /// The operator picks a signer set, and the named active signers where the key has them.
    pub fn serve(&mut self, set: &[usize], active: &[usize]) -> Result<(), No> {
        let key = self.store()?.key(set, active)?;
        self.keys.push(Arc::new(key));
        Ok(())
    }

    /// The application approves a message for one signer set, with did, kid, set and party from its own record.
    pub fn approve_for(&mut self, word: Approval) {
        self.inside.push(word);
    }

    /// The application approves a message from outside, for all signer sets that lack this party.
    pub fn approve_outside(&mut self, word: Outside) {
        self.outside.push(word);
    }

    /// Approve, on a word of the second kind alone.
    pub fn keys_for(&self, link: u64, request: &[u8], ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, No> {
        self.heard(link)?;
        let store = self.store()?;
        let named = |a: &Outside| a.kid == store.group().kid && a.party == self.party;
        let fits =
            |a: &&Outside| a.did == store.group().did && named(a) && a.ctx == ctx && a.message == message;
        let word = self.outside.iter().find(fits);
        Ok(store.approve(request, word.ok_or(No::Duty("no approval from outside"))?)?)
    }

    /// Name. The request picks among the sets that the operator serves.
    pub fn open(&mut self, link: u64, request: &[u8]) -> Result<(u64, Vec<u8>), No> {
        self.heard(link)?;
        if self.pools.len() >= self.limits.pools {
            return Err(No::Duty("too many pools"));
        }
        let (handle, fresh) = self.fresh()?;
        let name = |key: &Arc<Key>| {
            Some((key.clone(), Pool::name(key.clone(), request, self.limits.most, &fresh).ok()?))
        };
        let (key, (pool, out)) = self.keys.iter().find_map(name).ok_or(No::Step(Abort::Refused))?;
        self.pools.insert(handle, Open { pool, key, last: (0, 0, Vec::new(), Vec::new()) });
        Ok((handle, out))
    }

    /// A later step. The link numbers the messages of a pool from 1, since two replies of the engine can be equal. The
    /// last message gets again the bytes that were sent, and an older one gets nothing. A failed step of the pool drops
    /// the pool. The library uses a block up at a failure and at Answer.
    pub fn step(&mut self, from: (u64, u64), handle: u64, step: Step, request: &[u8]) -> Result<Vec<u8>, No> {
        let (link, number) = from;
        self.heard(link)?;
        let fresh = self.short();
        let open = self.pools.get_mut(&handle).ok_or(No::Duty("no such pool"))?;
        let kinds =
            [Step::Start, Step::Coins, Step::Toss, Step::Ready, Step::Commit, Step::Score, Step::Prove];
        let kind = 1 + kinds.iter().chain(&[Step::Answer]).position(|k| *k == step).unwrap_or(8) as u8;
        if (number, kind, request) == (open.last.0, open.last.1, &open.last.2[..]) {
            return Ok(open.last.3.clone());
        } else if number <= open.last.0 {
            return Err(No::Duty("an old message"));
        }
        let p = &mut open.pool;
        let out = match step {
            Step::Start => p.start(request),
            Step::Coins if p.roots_due() => p.roots(request, &fresh),
            Step::Coins => p.coins(request),
            Step::Toss => p.toss(request),
            Step::Ready => p.ready(request).map(|()| Vec::new()),
            Step::Commit => p.commit(request, &fresh),
            Step::Reveal(ctx, message) if approver(request, self.party) => {
                let named = |a: &Approval| {
                    (&a.kid, &a.set[..], a.party) == (&open.key.group().kid, open.key.set(), self.party)
                };
                let listed = |a: &Approval| a.did == open.key.group().did;
                let fits = |a: &&Approval| listed(a) && named(a) && a.ctx == ctx && a.message == message;
                p.approve(request, self.inside.iter().find(fits).ok_or(No::Duty("no approval for this set"))?)
            }
            Step::Reveal(..) => p.help(request),
            Step::Score => p.score(request, &fresh),
            Step::Prove => p.prove(request),
            Step::Answer => p.answer(request),
        };
        match &out {
            Ok(reply) => open.last = (number, kind, request.to_vec(), reply.clone()),
            Err(_) if kind <= 4 => drop(self.pools.remove(&handle)),
            Err(_) => open.last = (number, 0, Vec::new(), Vec::new()),
        }
        Ok(out?)
    }

    /// Closes a block that ended before Answer, or with no block drops a pool or a run, on the word of the link. It serves
    /// all three forms.
    pub fn close(&mut self, link: u64, handle: u64, block: Option<usize>) -> Result<(), No> {
        self.heard(link)?;
        self.expire(handle, block);
        Ok(())
    }

    /// The same at a timeout of the host's clock. It drops no string.
    pub fn expire(&mut self, handle: u64, block: Option<usize>) {
        self.expire_ahead(handle, block);
        self.expire_dealt(handle, block);
        if let Some(b) = block {
            self.pools.entry(handle).and_modify(|open| open.pool.close(b));
        } else {
            self.pools.remove(&handle);
            self.runs.remove(&handle);
        }
    }
}

/// Whether the set V in a request of Reveal holds the party.
fn approver(request: &[u8], party: usize) -> bool {
    request.len() >= 10 && (request[2 + party / 8] >> (party % 8)) & 1 == 1
}
