//! The state of the service: quota tables, the order of calls under a handle, and the cache of answers.

use super::store::{Lock, lock_file, write_private};
use super::limit::{Clock, system_ms};
use super::{Error, Result};
use std::collections::{HashMap, VecDeque};
use std::fs::{File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::{Arc, Condvar, Mutex};
use sylvanite_pw::gate::{Cache, Entry};
use sylvanite_pw::{fail, quota::Table};

pub use sylvanite_pw::quota::Rate;

/// About Pythia's limits.
const PER_ACCOUNT: [Rate; 2] = [
    Rate {
        burst: 10,
        every_ms: 360_000,
    },
    Rate {
        burst: 30,
        every_ms: 8_640_000,
    },
];

/// Three moves under P192T, where setting a password takes two requests.
const MOVES: [Rate; 2] = [Rate { burst: 6, every_ms: 2_592_000_000 }; 2];

type Id = [u8; 16];
/// A name, two times and a check. The first entry of a journal is `MARK`, the number of entries written with it, and zero.
const ENTRY: usize = 40;
const MARK: Id = *b"Sylvanite quota1";
/// Among so many entries at the end, one that begins or ends in zeros is taken for a write that a crash cut short,
/// before its answer was released, and is skipped.
const TORN: usize = 256;

/// Two token buckets per name. Each is stored as the time at which it is full again.
pub struct Quota {
    pub(super) rates: [Rate; 2],
    capacity: usize,
    state: Mutex<State>,
    /// The system reports a failed write-back to one caller only, so callers sync in turn.
    syncing: Mutex<()>,
    latest: AtomicU64,
    /// Read under the lock, so in the order of use.
    clock: Mutex<Clock>,
}

#[derive(Default)]
struct State {
    full_at: HashMap<Id, [u64; 2]>,
    swept: u64,
    /// The times of the calls in progress.
    running: Vec<u64>,
    journal: Option<Journal>,
}

struct Journal {
    path: PathBuf,
    lock: Lock,
    /// None after a failed write: the file may be misaligned or incomplete, and must be written again.
    file: Option<Arc<File>>,
    entries: usize,
}

impl State {
    /// Drops the entries that are full again for every call in progress.
    fn sweep(&mut self, now_ms: u64) {
        self.swept = now_ms;
        let first = self.running.iter().fold(now_ms, |a, &b| a.min(b));
        self.full_at.retain(|_, t| t.iter().any(|&t| t > first));
    }

    /// Records the charge of `id`. Returns the file if it still has to be synced.
    fn record(&mut self, id: &Id, now_ms: u64) -> io::Result<Option<Arc<File>>> {
        let live = self.full_at.len();
        let Some(j) = &mut self.journal else {
            return Ok(None);
        };
        j.lock.held()?;
        match j.file.take().filter(|_| j.entries < 2 * live + (1 << 20)) {
            Some(f) => {
                (&*f).write_all(&entry(id, &self.full_at[id]))?;
                (j.file, j.entries) = (Some(f.clone()), j.entries + 1);
                Ok(Some(f))
            }
            None => self.compact(now_ms).map(|()| None),
        }
    }

    fn compact(&mut self, now_ms: u64) -> io::Result<()> {
        self.sweep(now_ms);
        let j = self.journal.as_mut().expect("journal");
        let all = self.full_at.iter().flat_map(|(k, t)| entry(k, t));
        let head = entry(&MARK, &[self.full_at.len() as u64, 0]);
        write_private(&j.path, &head.into_iter().chain(all).collect::<Vec<_>>())?;
        j.file = Some(Arc::new(OpenOptions::new().append(true).open(&j.path)?));
        j.entries = self.full_at.len();
        Ok(())
    }
}

impl Quota {
    /// Counts in memory for up to `capacity` names. Beyond that, new names are refused until old ones recover.
    pub fn new(rates: [Rate; 2], capacity: usize) -> Self {
        Quota {
            rates,
            capacity,
            state: Mutex::default(),
            syncing: Mutex::default(),
            latest: AtomicU64::new(0),
            clock: Mutex::new(Box::new(system_ms)),
        }
    }

    /// For checks: a burst of 10 that refills at 10 an hour, within a burst of 30 that refills at 10 a day.
    pub fn accounts() -> Self {
        Self::new(PER_ACCOUNT, 1 << 22)
    }

    /// For the reserve: 6 units, and one more in 30 days.
    pub fn moves() -> Self {
        Self::new(MOVES, 1 << 22)
    }

    /// Another clock than the system's, in milliseconds. Set it before the journal.
    pub fn with_clock(self, clock: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        Quota { clock: Mutex::new(Box::new(clock)), ..self }
    }

    /// Makes an empty journal. Fails if the file is there.
    pub fn start_journal(path: &Path) -> io::Result<()> {
        File::create_new(path)?;
        write_private(path, &entry(&MARK, &[0, 0]))
    }

    /// Also writes every charge to a file before its answer is released, so that counts survive a restart.
    /// Fails if the file is missing or damaged, or another process uses it. Charges are forgiven without an error if
    /// they were cut off the end of the file or, among the last 256 appended, overwritten with zeros, and if the clock jumps
    /// forward, or back by more than an hour.
    pub fn with_journal(mut self, path: &Path) -> io::Result<Self> {
        let now_ms = self.clock.get_mut().expect("new")();
        let lock = lock_file(path)?;
        let state = self.state.get_mut().expect("new");
        let old = std::fs::read(path)?;
        let raw = old.as_chunks::<ENTRY>().0;
        let all: Vec<_> = raw.iter().map(parsed).collect();
        let Some((Some((MARK, [whole, 0])), all)) = all.split_first() else {
            return Err(io::ErrorKind::InvalidData.into());
        };
        let sound = all.len().saturating_sub(TORN).max(*whole as usize);
        // Sectors begin at multiples of eight bytes, and those that were not written read as zeros.
        let torn = |e: &[u8; ENTRY]| e[..8] == [0; 8] || e[ENTRY - 8..] == [0; 8];
        if all.get(..sound).is_none_or(|a| a.contains(&None)) || all.iter().zip(&raw[1..]).any(|(x, e)| x.is_none() && !torn(e)) {
            return Err(io::ErrorKind::InvalidData.into());
        }
        let mut latest = now_ms;
        for (id, t) in all.iter().flatten() {
            // An entry more than an hour beyond an empty bucket comes from a reading in the future.
            let most = self.rates.map(|r| empty(r, now_ms));
            let t = [0, 1].map(|i| if t[i] > most[i].saturating_add(3_600_000) { most[i] } else { t[i] });
            // The clock had reached the time at which this bucket was empty.
            latest = [0, 1].iter().fold(latest, |l, &i| l.max(t[i].saturating_sub(empty(self.rates[i], 0))));
            state.full_at.insert(*id, t);
        }
        self.latest = latest.into();
        state.journal = Some(Journal {
            path: path.into(),
            lock,
            file: None,
            entries: 0,
        });
        state.compact(now_ms)?;
        Ok(self)
    }

    /// The table for one call, which holds the turn of its handle. The time goes back only by more than an hour,
    /// to repair a reading in the future. Charges then count as an empty bucket at most, and the time that passes
    /// twice refills twice: a reading far in the past forgives all charges once the clock is right.
    pub(super) fn row(&self) -> Row<'_> {
        let clock = self.clock.lock().expect("lock");
        let now_ms = clock();
        let back = |t: u64| t > now_ms.saturating_add(3_600_000);
        let step = |t: u64| if back(t) { now_ms } else { now_ms.max(t) };
        let now_ms = step(self.latest.update(Relaxed, Relaxed, step));
        self.state.lock().expect("lock").running.push(now_ms);
        Row {
            quota: self,
            now_ms,
            entry: None,
            changed: None,
        }
    }
}

/// Calls that may wait for the turn of one handle.
const WAITING: u64 = 3;

/// Makes the calls under one handle run one after the other, in the order of arrival. For each handle in use: the
/// numbers of calls that have arrived and that have ended.
#[derive(Default)]
pub(super) struct Turns(Mutex<HashMap<Vec<u8>, (u64, u64)>>, Condvar);
pub(super) struct Turn<'a>(&'a Turns, &'a [u8]);

impl Turns {
    /// Refuses the call if too many wait, so that one handle cannot hold the threads that serve the others.
    pub(super) fn wait<'a>(&'a self, handle: &'a [u8]) -> Result<Turn<'a>> {
        let mut all = self.0.lock().expect("lock");
        let (arrived, ended) = all.entry(handle.to_vec()).or_default();
        if *arrived - *ended > WAITING {
            return Err(Error::Limited(1));
        }
        let before = *arrived;
        *arrived += 1;
        drop(self.1.wait_while(all, |all| all[handle].1 < before).expect("lock"));
        Ok(Turn(self, handle))
    }
}

impl Drop for Turn<'_> {
    fn drop(&mut self) {
        let mut all = self.0.0.lock().expect("lock");
        let (arrived, ended) = all.get_mut(self.1).expect("in use");
        *ended += 1;
        if arrived == ended {
            all.remove(self.1);
        }
        self.0.1.notify_all();
    }
}

/// The table during one call, which is about one name. The entry is read once, and `flush` stores the charge.
pub(super) struct Row<'a> {
    quota: &'a Quota,
    pub(super) now_ms: u64,
    /// The name's entry, and whether there was no room for it.
    entry: Option<([u64; 2], bool)>,
    changed: Option<Id>,
}

impl Drop for Row<'_> {
    fn drop(&mut self) {
        let running = &mut self.quota.state.lock().unwrap_or_else(|e| e.into_inner()).running;
        running.swap_remove(running.iter().position(|&t| t == self.now_ms).expect("listed"));
    }
}

impl Table for Row<'_> {
    fn read(&mut self, id: &[u8]) -> ([u64; 2], bool) {
        let (q, now_ms) = (self.quota, self.now_ms);
        *self.entry.get_or_insert_with(|| {
            let mut state = q.state.lock().expect("lock");
            // No charge lies beyond an empty bucket, unless the clock was ahead.
            let old = state.full_at.get_mut(id).map(|t| {
                let latest = q.latest.load(Relaxed).max(now_ms);
                *t = [0, 1].map(|i| t[i].min(empty(q.rates[i], latest)));
                *t
            });
            let full = |s: &State| old.is_none() && s.full_at.len() >= q.capacity;
            if full(&state) && now_ms.abs_diff(state.swept) >= 60_000 {
                state.sweep(now_ms);
            }
            (old.unwrap_or_default(), full(&state))
        })
    }

    fn write(&mut self, id: &[u8], new: [u64; 2], commit: bool) -> std::result::Result<(), fail::Error> {
        if commit {
            self.entry = Some((new, self.read(id).1));
            self.changed = Some(id.try_into().expect("length"));
        }
        Ok(())
    }
}

impl Row<'_> {
    /// Makes the charge durable. Nothing may be released before.
    pub(super) fn flush(&self) -> Result<()> {
        let (Some(id), Some((new, _))) = (self.changed, self.entry) else {
            return Ok(());
        };
        let mut state = self.quota.state.lock().expect("lock");
        state.full_at.insert(id, new);
        let file = state.record(&id, self.now_ms).map_err(|_| Error::Storage)?;
        drop(state);
        if let Some(f) = file {
            let _turn = self.quota.syncing.lock().expect("lock");
            let synced = f.sync_data().is_ok();
            let mut state = self.quota.state.lock().expect("lock");
            let current = &mut state.journal.as_mut().expect("journal").file;
            // A different file is a rewrite that already holds this charge.
            current.take_if(|c| !synced && Arc::ptr_eq(c, &f));
            if current.is_none() {
                return Err(Error::Storage);
            }
        }
        Ok(())
    }
}

/// The entry of a bucket that is empty now.
pub(super) fn empty(r: Rate, now_ms: u64) -> u64 {
    now_ms.saturating_add(r.burst.saturating_mul(r.every_ms))
}

fn entry(id: &Id, t: &[u64; 2]) -> Vec<u8> {
    let e = [&id[..], &t[0].to_be_bytes(), &t[1].to_be_bytes()].concat();
    // FNV-1a, against damage only.
    let check = e.iter().fold(0xcbf29ce484222325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100000001b3));
    [&e[..], &check.to_be_bytes()].concat()
}

fn parsed(e: &[u8; ENTRY]) -> Option<(Id, [u64; 2])> {
    let t = |i: usize| u64::from_be_bytes(e[i..i + 8].try_into().expect("length"));
    let (id, t) = (e[..16].try_into().expect("length"), [t(16), t(24)]);
    (entry(&id, &t) == e).then_some((id, t))
}

/// A map that forgets its oldest entries when it is full.
pub(super) struct Answers(usize, Mutex<(HashMap<Vec<u8>, Vec<u8>>, VecDeque<Vec<u8>>)>);

impl Cache for Answers {
    fn get(&self, id: &[u8]) -> Option<Vec<u8>> {
        self.1.lock().expect("lock").0.get(id).cloned()
    }
}

impl Answers {
    pub(super) fn new(capacity: usize) -> Self {
        Answers(capacity, Mutex::default())
    }

    fn insert(&self, id: Vec<u8>, response: Vec<u8>) {
        let (map, order) = &mut *self.1.lock().expect("lock");
        if map.insert(id.clone(), response).is_none() {
            order.push_back(id);
        }
        if map.len() > self.0 {
            map.remove(&order.pop_front().expect("not empty"));
        }
    }

    /// Stores the new entries, after the charge. A missing answer is an invalid request.
    pub(super) fn settle<T>(
        &self,
        charged: Result<()>,
        out: Option<T>,
        fresh: Vec<Entry>,
    ) -> std::result::Result<T, fail::Error> {
        charged.map_err(|_| fail::Error::Host)?;
        fresh.into_iter().for_each(|e| self.insert(e.id, e.response));
        out.ok_or(fail::Error::Oprf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A quota whose clock is set at each call.
    struct Timed(Quota, Arc<AtomicU64>);

    fn timed(rates: [Rate; 2], capacity: usize, journal: Option<(&Path, u64)>) -> io::Result<Timed> {
        let now = Arc::new(AtomicU64::new(journal.map_or(0, |j| j.1)));
        let clock = now.clone();
        let q = Quota::new(rates, capacity).with_clock(move || clock.load(Relaxed));
        Ok(Timed(if let Some(j) = journal { q.with_journal(j.0)? } else { q }, now))
    }

    impl Timed {
        fn take(&self, name: &[u8], n: u64, now: u64) -> Result<()> {
            self.1.store(now, Relaxed);
            let mut row = self.0.row();
            let now = row.now_ms;
            sylvanite_pw::quota::spend(&mut row, self.0.rates, name, now, n, true)?;
            row.flush()
        }
    }

    fn journal(name: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!("pw-{name}-{}", std::process::id()));
        assert!(timed(PER_ACCOUNT, 2, Some((&path, 0))).is_err(), "missing");
        Quota::start_journal(&path).unwrap();
        path
    }

    fn remove(path: &Path) {
        std::fs::remove_file(format!("{}.lock", path.display())).unwrap();
        std::fs::remove_file(path).unwrap();
    }

    #[test]
    fn limits_survive_restarts() {
        let path = journal("quota");
        assert!(Quota::start_journal(&path).is_err());
        let open = |now| timed(PER_ACCOUNT, 2, Some((&path, now)));
        let q = open(0).unwrap();
        (0..10).for_each(|_| q.take(b"a", 1, 0).unwrap());
        assert_eq!(q.take(b"a", 1, 0), Err(Error::Limited(360)));
        q.take(b"b", 1, 0).unwrap();
        assert!(q.take(b"c", 1, 0).is_err(), "full");
        assert!(open(0).is_err(), "in use");
        drop(q);
        assert_eq!(open(1000).unwrap().take(b"a", 1, 1000), Err(Error::Limited(359)));
        remove(&path);
        // At most 30 + 300 in 30 days.
        let q = timed(PER_ACCOUNT, 2, None).unwrap();
        let month = (0..30 * 1440).filter(|m| q.take(b"a", 1, m * 60_000).is_ok()).count();
        assert!((300..=330).contains(&month), "{month}");
        // A clock that goes back by less than an hour forgives nothing.
        let q = timed([Rate { burst: 1, every_ms: 1000 }; 2], 2, None).unwrap();
        q.take(b"a", 1, 0).unwrap();
        q.take(b"b", 1, 100_000).unwrap();
        q.take(b"a", 1, 1).unwrap();
        assert!(q.take(b"a", 1, 2000).is_err());
    }

    #[test]
    fn damaged_journals_are_refused() {
        let path = journal("journal");
        let open = || timed(PER_ACCOUNT, 1000, Some((&path, 0)));
        let q = open().unwrap();
        (0..300u32).for_each(|i| q.take(&i.to_be_bytes(), 10, 0).unwrap());
        drop(q);
        let appended = std::fs::read(&path).unwrap();
        drop(open().unwrap());
        let compact = std::fs::read(&path).unwrap();
        let (mut early, mut last, mut late) = (appended.clone(), appended.clone(), compact.clone());
        early[40..80].fill(0);
        *last.last_mut().unwrap() ^= 1;
        *late.last_mut().unwrap() ^= 1;
        let cut = compact[..compact.len() - 40].to_vec();
        for bad in [vec![], vec![0; compact.len()], compact[1..].to_vec(), early, last, late, cut] {
            std::fs::write(&path, bad).unwrap();
            assert!(open().is_err());
        }
        // A second process gets in after the lock file is removed; the first stops.
        std::fs::write(&path, &compact).unwrap();
        let first = open().unwrap();
        std::fs::remove_file(format!("{}.lock", path.display())).unwrap();
        let second = open().unwrap();
        assert_eq!((first.take(b"x", 1, 0), second.take(b"x", 1, 0)), (Err(Error::Storage), Ok(())));
        drop((first, second));
        // A restart on a clock that is behind lowers nothing.
        std::fs::write(&path, &compact).unwrap();
        open().unwrap().take(b"y", 10, 3_000_000).unwrap();
        let q = open().unwrap();
        assert!(q.take(b"y", 1, 0).is_err() && q.take(b"y", 1, 3_000_000).is_err());
        drop(q);
        // Writes that a crash cut short: the file ends early, or a sector near its end was not written.
        let mut hole = appended.clone();
        hole[22 * 512..23 * 512].fill(0);
        for torn in [&appended[..appended.len() - 7], &hole] {
            std::fs::write(&path, torn).unwrap();
            let q = open().unwrap();
            assert!(q.take(&0u32.to_be_bytes(), 1, 0).is_err() && q.take(&298u32.to_be_bytes(), 1, 0).is_err());
        }
        remove(&path);
    }

    #[test]
    fn a_reading_in_the_future_is_repaired() {
        let (path, year) = (journal("future"), 365 * 86_400_000);
        let q = timed(PER_ACCOUNT, 9, Some((&path, 0))).unwrap();
        q.take(b"drained", 10, 0).unwrap();
        q.take(b"b", 1, year).unwrap();
        q.take(b"a", 1, year).unwrap();
        assert_eq!(q.take(b"a", 1, 0), Err(Error::Limited(8640)));
        q.take(b"a", 1, 8_640_000).unwrap();
        q.take(b"drained", 10, 8_640_000).unwrap();
        drop(q);
        // A restart does not follow that reading.
        let q = timed(PER_ACCOUNT, 9, Some((&path, 8_640_000))).unwrap();
        assert_eq!(q.0.latest.load(Relaxed), 8_640_000);
        assert!(q.take(b"drained", 1, 8_640_000).is_err());
        assert_eq!(q.take(b"b", 1, 8_640_000), Err(Error::Limited(8640)));
        q.take(b"drained", 2, 9_360_000).unwrap();
        remove(&path);
    }

    #[test]
    fn a_sweep_keeps_what_a_running_call_counts() {
        let q = timed([Rate { burst: 1, every_ms: 1000 }; 2], 1, None).unwrap();
        q.take(b"a", 1, 0).unwrap();
        q.1.store(500, Relaxed);
        let mut early = q.0.row();
        assert_eq!(q.take(b"b", 1, 60_000), Err(Error::Limited(60)));
        assert!(sylvanite_pw::quota::spend(&mut early, q.0.rates, b"a", 500, 1, true).is_err());
        drop(early);
        q.take(b"b", 1, 120_000).unwrap();
    }

    #[test]
    fn handles_take_turns() {
        let (turns, inside) = (Turns::default(), AtomicU64::new(0));
        let arrived = || turns.0.lock().unwrap()[&b"a"[..]].0;
        let first = turns.wait(b"a").unwrap();
        std::thread::scope(|s| {
            for n in 1..=WAITING {
                let (turns, inside) = (&turns, &inside);
                s.spawn(move || {
                    let _turn = turns.wait(b"a").unwrap();
                    assert_eq!(inside.fetch_add(1, Relaxed), n, "in the order of arrival");
                });
                while arrived() <= n {
                    std::thread::yield_now();
                }
            }
            let extra = s.spawn(|| turns.wait(b"a").map(drop));
            while !extra.is_finished() && arrived() == WAITING + 1 {
                std::thread::yield_now();
            }
            drop(turns.wait(b"b").unwrap());
            assert_eq!(inside.fetch_add(1, Relaxed), 0, "none has entered");
            drop(first);
            assert_eq!(extra.join().unwrap(), Err(Error::Limited(1)));
        });
        assert!(turns.0.lock().unwrap().is_empty());
    }

    #[test]
    fn the_oldest_answers_leave() {
        let r = Answers::new(2);
        [0, 1, 1, 2].iter().for_each(|&i| r.insert(vec![i], vec![i]));
        assert_eq!([0, 1, 2].map(|i| r.get(&[i])), [None, Some(vec![1]), Some(vec![2])]);
    }

    #[test]
    fn the_stated_rates() {
        let rates = |q: Quota| (q.rates.map(|r| (r.burst, r.every_ms)), q.capacity);
        assert_eq!(rates(Quota::accounts()), ([(10, 3_600_000 / 10), (30, 86_400_000 / 10)], 1 << 22));
        assert_eq!(rates(Quota::moves()), ([(6, 30 * 86_400_000); 2], 1 << 22));
    }

    #[test]
    fn entries_have_a_fixed_form() {
        let e = entry(&MARK, &[1, 2]);
        assert_eq!(e[..32], *b"Sylvanite quota1\0\0\0\0\0\0\0\x01\0\0\0\0\0\0\0\x02");
        assert_eq!(e[32..], 0x525f3df5a6884b2eu64.to_be_bytes());
    }

    #[test]
    fn torn_entries_count_among_the_last_256_only() {
        let path = journal("torn");
        let all: Vec<_> = (0..300u128).map(|i| entry(&(!i).to_be_bytes(), &[1, 1])).collect();
        let opens = |head: [u64; 2], at: usize, zeros: std::ops::Range<usize>| {
            let mut all = all.clone();
            all[at][zeros].fill(0);
            std::fs::write(&path, [entry(&MARK, &head), all.concat()].concat()).unwrap();
            timed(PER_ACCOUNT, 1000, Some((&path, 0))).is_ok()
        };
        assert!(opens([0, 0], 44, 0..8) && opens([0, 0], 44, 32..40) && opens([299, 0], 299, 0..40) && opens([300, 0], 0, 0..0));
        assert!(!opens([0, 0], 43, 0..8) && !opens([0, 0], 299, 0..7) && !opens([0, 0], 299, 33..40) && !opens([0, 0], 299, 24..32));
        assert!(!opens([300, 0], 299, 0..40) && !opens([301, 0], 0, 0..0) && !opens([0, 1], 0, 0..0));
        remove(&path);
    }

    #[test]
    fn an_hour_is_the_bound() {
        let rates = [Rate { burst: 1, every_ms: 1000 }, Rate { burst: 2, every_ms: 1000 }];
        for (ahead, back) in [(3_600_000, false), (3_600_001, true)] {
            let q = timed(rates, 9, None).unwrap();
            q.take(b"a", 1, ahead).unwrap();
            q.1.store(0, Relaxed);
            assert_eq!(q.0.row().now_ms, if back { 0 } else { ahead });
            for i in 0..2 {
                let (path, mut t) = (journal("hour"), [5, 5]);
                t[i] = rates[i].burst * 1000 + ahead;
                std::fs::write(&path, [entry(&MARK, &[1, 0]), entry(&[1; 16], &t)].concat()).unwrap();
                let q = timed(rates, 9, Some((&path, 0))).unwrap().0;
                t[i] -= back as u64 * ahead;
                assert_eq!((q.state.lock().unwrap().full_at[&[1; 16]], q.latest.load(Relaxed)), (t, if back { 0 } else { ahead }));
                remove(&path);
            }
        }
    }

    #[test]
    fn a_full_table_is_swept_once_a_minute() {
        let q = timed([Rate { burst: 1, every_ms: 1000 }, Rate { burst: 9, every_ms: 1 }], 1, None).unwrap();
        q.take(b"a", 1, 0).unwrap();
        assert_eq!([q.take(b"b", 1, 59_999), q.take(b"b", 1, 60_000)], [Err(Error::Limited(60)), Ok(())]);
        assert_eq!([q.take(b"c", 1, 119_999), q.take(b"c", 1, 120_000)], [Err(Error::Limited(60)), Ok(())]);
        // An entry goes when both buckets are full again.
        let mut s = State { full_at: [([1; 16], [7, 0]), ([2; 16], [0, 7]), ([3; 16], [6, 6])].into(), ..State::default() };
        s.sweep(6);
        assert!(s.full_at.len() == 2 && !s.full_at.contains_key(&[3; 16]));
    }

    #[test]
    fn a_long_journal_is_written_again() {
        let path = journal("long");
        let q = timed(PER_ACCOUNT, 9, Some((&path, 0))).unwrap();
        let entries = || q.0.state.lock().unwrap().journal.as_ref().unwrap().entries;
        (0..3u8).for_each(|i| q.take(&[i], 1, 0).unwrap());
        assert_eq!(entries(), 3);
        q.0.state.lock().unwrap().journal.as_mut().unwrap().entries = 6 + (1 << 20) - 1;
        q.take(&[0], 1, 0).unwrap();
        assert_eq!((entries(), path.metadata().unwrap().len()), (6 + (1 << 20), 200));
        q.take(&[0], 1, 0).unwrap();
        assert_eq!((entries(), path.metadata().unwrap().len()), (3, 160));
        drop(q);
        drop(timed(PER_ACCOUNT, 9, Some((&path, 8_640_000))).unwrap());
        assert_eq!(path.metadata().unwrap().len(), 80, "only the name with three charges is left");
        remove(&path);
    }

    #[test]
    fn calls_that_have_ended_do_not_wait() {
        let turns = Turns::default();
        turns.0.lock().unwrap().insert(b"a".to_vec(), (5, 5));
        assert!(turns.wait(b"a").is_ok() && WAITING == 3);
    }

    #[test]
    fn an_earlier_call_lowers_no_later_charge() {
        let q = timed([Rate { burst: 1, every_ms: 1000 }; 2], 9, None).unwrap();
        let mut early = q.0.row();
        q.take(b"a", 1, 5000).unwrap();
        assert!(sylvanite_pw::quota::spend(&mut early, q.0.rates, b"a", 0, 1, false).is_err() && q.take(b"a", 1, 5000).is_err());
    }

    #[test]
    fn a_question_charges_nothing() {
        let q = timed([Rate { burst: 1, every_ms: 1000 }; 2], 9, None).unwrap();
        let mut row = q.0.row();
        sylvanite_pw::quota::spend(&mut row, q.0.rates, b"a", 0, 1, false).unwrap();
        row.flush().unwrap();
        assert!(q.0.state.lock().unwrap().full_at.is_empty());
    }
}
