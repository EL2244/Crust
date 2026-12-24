//! Signing keys for whole runs: on small groups, dealt or generated, or dealt for one listed set.
use super::base::{self, keys::Listed};
use glaze::centred::{FILE_BYTES, Passed};
use glaze_centred::{Alone, Basis};
use glaze_groups::deal::Deal;
use glaze_groups::store::Store;
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key};
use glaze_lasting_levers::member::Member;
use harness::meter::{Meter, Phase, Tally};
use harness::seed::Seeds;
use harness::{Row, Setting};
use std::path::PathBuf;
use std::sync::Arc;

#[allow(clippy::duplicate_mod)]
#[path = "../../../keygen/tests/common/groups.rs"]
mod generate;

enum Held {
    Groups(Vec<Store>),
    Listed(Listed),
}

/// A key with its group and its listed sets, which hold all parties if the key lies on groups.
pub struct Signing {
    held: Held,
    pub group: Arc<Group>,
    pub sets: Vec<Vec<usize>>,
    seeds: Seeds,
    /// Seconds on one thread to make the file and to test it, unless the run is quick.
    pub filed: Option<[f64; 2]>,
    /// The counts of key generation with all its tries, if it ran.
    pub generated: Option<Tally>,
    /// The bytes of description, certificate and stored string, which a party keeps of a generated key.
    certified: Option<usize>,
}

/// How the key and its file are made.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Source {
    /// A deal under the matrix of the vectors' file, with no test of the file.
    Quick,
    /// A deal, and then a file that passes its test.
    Dealt,
    /// Key generation among all parties, and then such a file. It serves rows on groups alone.
    Generated,
}

impl Signing {
    pub fn new(row: u8, kind: Kind, source: Source, seeds: Seeds) -> Signing {
        Signing::at(row, kind, source, seeds, seeds.get::<1>("deal", 0, 0)[0])
    }

    /// The same, where a listed key is dealt from this byte.
    fn at(row: u8, kind: Kind, source: Source, seeds: Seeds, byte: u8) -> Signing {
        let listed = glaze_joined::rows::row(row).expect("a row");
        let (size, n) = (listed.core.signers, listed.core.n);
        if listed.groups[0] == 0 {
            assert!(source != Source::Generated, "key generation serves rows on groups alone");
            let mut key = Listed::passing_in(kind, &[row], byte, 8);
            let (group, filed) = if source == Source::Quick {
                key = key.under_reduced();
                (key.group(row, base::REDUCED, key.assumed(row, base::REDUCED)).expect("a group"), None)
            } else {
                filed(&key.public(), seeds, |file| key.group(row, file, None).ok())
            };
            let (held, group, sets) = (Held::Listed(key), Arc::new(group), vec![(0..size).collect()]);
            return Signing { held, group, sets, seeds, filed, generated: None, certified: None };
        }
        let mut sets: Vec<Vec<usize>> = vec![(0..size).collect(), (0..1).chain(n + 1 - size..n).collect()];
        sets.dedup();
        let class =
            base::class_in(kind, &[row], &sets.iter().map(|s| glaze::list::mask(s)).collect::<Vec<_>>());
        let deal = |s| {
            let deal = Deal::new(&class, &[5; 64], &seeds.get("deal", 0, s))?;
            let each = |i| base::check(&class, &deal.table(i).ok()?, i, 1, 1, 8);
            let passes = (0..n).map(each).collect::<Option<Vec<_>>>()?;
            deal.finish(&passes.concat())
        };
        let (mut meter, mut certified) = (Meter::new(n), None);
        let stores = match source {
            Source::Quick => base::dealt(&class, seeds),
            Source::Dealt => (0..4).find_map(deal).expect("a key passes its check"),
            Source::Generated => {
                let one = |run| {
                    meter.begin(Phase::Keygen);
                    generate::generate(&mut meter, &class, seeds, run, &glaze_keygen::Alone).ok()
                };
                let made = (0..4).find_map(one).expect("a key passes its check");
                certified = Some(made.description.len() + made.strings[1].len() + made.disk.len());
                made.stores
            }
        };
        let record = stores[0].record();
        let (group, filed) = if source == Source::Quick {
            (base::group(record, row), None)
        } else {
            filed(&record.public(), seeds, |file| Some(record.group(row, file, None).ok()?.0))
        };
        let generated = (source == Source::Generated).then(|| meter.of(Phase::Keygen).clone());
        let (held, group) = (Held::Groups(stores), Arc::new(group));
        Signing { held, group, sets, seeds, filed, generated, certified }
    }

    /// One key for each of these seeds, each another one. Deals run side by side.
    pub fn several(row: u8, kind: Kind, source: Source, seeds: &[Seeds]) -> Vec<Signing> {
        let byte = seeds[0].get::<1>("deal", 0, 0)[0];
        let one = move |k: usize| Signing::at(row, kind, source, seeds[k], byte.wrapping_add(k as u8));
        if source != Source::Dealt {
            return (0..seeds.len()).map(one).collect();
        }
        std::thread::scope(|scope| {
            let thread = || std::thread::Builder::new().stack_size(1 << 24);
            let start = |k| thread().spawn_scoped(scope, move || one(k));
            let running = Vec::from_iter((0..seeds.len()).map(|k| start(k).expect("a thread")));
            running.into_iter().map(|t| t.join().expect("a key")).collect()
        })
    }

    /// The bytes that a party keeps of the key: its store with the record, or its entry with the public part, and
    /// the file with the pass of its test. A generated key counts as key generation leaves it.
    pub fn stored(&self) -> usize {
        let key = match &self.held {
            Held::Groups(stores) => {
                Store::size(stores[0].record().class()) + stores[0].record().bytes().len()
            }
            Held::Listed(key) => {
                let (row, centre) = (self.group.row.core, key.centre().map_or(0, |u| u.len()));
                // Share and rest at 8 bytes a value, kappa, the keys, the digest, and number, row, set and scale.
                let entry = 2 * 8 * 256 * (row.format.k() + row.format.l()) + 512 + 32 * row.n + 64 + 10;
                // The key, t0 at 13 bits a value, a list of one row and one set, and the centre at 8 bytes a value.
                entry + self.group.public.pk.len() + 416 * row.format.k() + 12 + 8 * 256 * centre
            }
        };
        self.certified.unwrap_or(key) + FILE_BYTES + size_of::<Passed>()
    }

    /// The keys of listed set s, and on groups the seconds in which the slowest member forms its own. A row with no
    /// groups lists its sets, so no key is formed for a new one.
    pub fn formed(&self, s: usize) -> (Vec<Key>, Option<f64>) {
        let Held::Groups(stores) = &self.held else { return (self.keys(s), None) };
        let (row, set, mut meter) = (self.group.row.core.number, &self.sets[s], Meter::new(stores.len()));
        let one = |i: usize, _: &mut ()| stores[i].drawn().expect("a table").key(row, set).expect("a key");
        let keys = meter.local(set, &mut vec![(); stores.len()], one);
        (keys, Some(meter.of(Phase::Keygen).wall))
    }

    /// The keys of listed set s.
    pub fn keys(&self, s: usize) -> Vec<Key> {
        let row = self.group.row.core.number;
        match &self.held {
            Held::Groups(stores) => base::keys(&stores[..], row, &self.sets[s]),
            Held::Listed(key) => key.keys(row),
        }
    }

    /// All N members. A party in no listed set takes its keys from the others and from the seeds.
    pub fn members(&self) -> Vec<Member> {
        let (row, all) =
            (self.group.row.core, Vec::from_iter((0..self.sets.len()).flat_map(|s| self.keys(s))));
        let pair = |i: usize, j: usize| match all.iter().find(|k| k.id == j) {
            Some(key) => key.pairs[i],
            None => self.seeds.get("pair", i.min(j), i.max(j) as u64),
        };
        let member = |i| match all.iter().find(|k| k.id == i) {
            Some(key) => Member::of(&self.group, key),
            None => {
                Member::made(self.group.digest, i, row.t, &Vec::from_iter((0..row.n).map(|j| pair(i, j))))
            }
        };
        (0..row.n).map(|i| member(i).expect("a member")).collect()
    }
}

/// The group under the first file that passes its test, with the times of the making and of this test.
fn filed(
    public: &glaze::fips::Public,
    seeds: Seeds,
    group: impl Fn(&[u8]) -> Option<Group>,
) -> (Group, Option<[f64; 2]>) {
    let time = |m: &Meter| m.of(Phase::Keygen).wall;
    let (mut all, mut tests, mut last, mut found) = (Meter::new(0), Meter::new(0), 0.0, None);
    all.coordinator(|| {
        let mut basis = Basis::make(public, &Alone).expect("a basis");
        let file = basis.file(&ct::open(seeds.get("file", 0, 0)), &Alone, |bytes| {
            let before = time(&tests);
            found = tests.coordinator(|| group(bytes));
            last = time(&tests) - before;
            found.is_some()
        });
        file.expect("a file passes its test");
    });
    (found.expect("a group"), Some([time(&all) - time(&tests), last]))
}

/// The folders of the parties of one key, where the command names a disk. They lie in a folder of this process and key,
/// which goes with this value.
pub struct Folders(Option<PathBuf>);

impl Folders {
    pub fn of(key: usize) -> Folders {
        let disk = std::env::args().find_map(|word| Some(PathBuf::from(word.strip_prefix("disk=")?)));
        Folders::under(disk, key)
    }

    pub fn under(disk: Option<PathBuf>, key: usize) -> Folders {
        Folders(disk.map(|path| path.join(format!("{}-{key}", std::process::id()))))
    }

    pub fn at(&self, party: usize) -> Option<PathBuf> {
        Some(self.0.as_ref()?.join(party.to_string()))
    }
}

impl Drop for Folders {
    fn drop(&mut self) {
        self.0.iter().for_each(|path| drop(std::fs::remove_dir_all(path)));
    }
}

/// Rows on a step that runs once for a key, from one tally for each key. A tally holds all tries of the step. Rows on
/// key generation are means over the tries, and the others hold their sum.
pub fn report(design: &str, setting: &Setting, name: &str, all: &[Tally]) {
    let over = |x: &Tally| if name == "keygen" { x.begun } else { 1 };
    let each = |f: &dyn Fn(&Tally) -> f64| Vec::from_iter(all.iter().map(|x| (f(x), over(x))));
    let mean = |what: &str, unit, f: &dyn Fn(&Tally) -> f64| {
        Row::mean(design, setting, &format!("{what}-{name}"), unit, &each(f)).print()
    };
    let median = |what: &str, f: &dyn Fn(&Tally) -> f64| {
        Row::median(design, setting, &format!("{what}-{name}"), &each(f)).print()
    };
    let (most, sum) =
        (|v: &[u64]| v.iter().max().map_or(0.0, |&x| x as f64), |v: &[u64]| v.iter().sum::<u64>() as f64);
    mean("bytes", "B", &|x| most(&x.sent));
    mean("in-bytes", "B", &|x| most(&x.received));
    mean("mean-bytes", "B", &|x| sum(&x.sent) / x.sent.len() as f64);
    mean("mean-in-bytes", "B", &|x| sum(&x.received) / x.sent.len() as f64);
    mean("coordinator-bytes", "B", &|x| sum(&x.received));
    median("cpu-party", &|x| x.cpu.iter().copied().fold(0.0, f64::max));
    median("cpu-coordinator", &|x| x.coordinator_cpu);
    median("wall", &|x| x.wall);
    mean("rounds", "count", &|x| x.rounds as f64);
}

/// Rows on these keys: the file, and key generation where it ran.
pub fn report_keys(design: &str, setting: &Setting, keys: &[Signing]) {
    Row::exact(design, setting, "file-bytes", FILE_BYTES, "B").print();
    if let Some(filed) = keys.iter().map(|k| k.filed).collect::<Option<Vec<_>>>() {
        for (x, what) in ["wall-make", "wall-install"].into_iter().enumerate() {
            Row::median(design, setting, what, &Vec::from_iter(filed.iter().map(|f| (f[x], 1)))).print();
        }
    }
    if let Some(generated) = keys.iter().map(|k| k.generated.clone()).collect::<Option<Vec<_>>>() {
        report(design, setting, "keygen", &generated);
    }
}
