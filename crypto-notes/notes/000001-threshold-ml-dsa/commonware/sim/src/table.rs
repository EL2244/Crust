//! The table of unit costs: how it is measured, written and read.
use crate::{
    charged::Costs,
    cpu::{self, Charge, Units},
    forms::{self, Ed25519Lists, Form, Visit},
    lattice::Library,
    run::{Outcome, Scenario, simulated},
};
use commonware_cryptography::{ChaCha20Poly1305, Cipher, Crc32, Hasher, Sha256};
use commonware_math::algebra::Random;
use commonware_utils::sync::Mutex;
use harness::{Row, Setting};
use rand::{SeedableRng, rngs::StdRng};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
    hint::black_box,
    sync::atomic::{AtomicUsize, Ordering::SeqCst},
    thread,
    time::Duration,
};

/// The costs of one machine, in nanoseconds.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Table {
    units: Units,
    /// For each implementation of ML-DSA, one verification and the shares of signing times.
    libraries: BTreeMap<String, (f64, [f64; 16])>,
    /// For each form and size of committee, the cost of hashing a byte and the costs of the scheme.
    forms: BTreeMap<(String, usize), (f64, Costs)>,
}

/// The median cost of a byte in a call on 64 KiB.
fn each_byte(mut call: impl FnMut(&mut [u8])) -> f64 {
    each_byte_after(|_| (), |data, ()| call(data))
}

/// The same, where a step that is not timed prepares the call.
fn each_byte_after<T>(mut before: impl FnMut(&mut [u8]) -> T, mut call: impl FnMut(&mut [u8], T)) -> f64 {
    let mut data = vec![0x5a; 1 << 16];
    let mut samples: Vec<u64> = (0..101)
        .map(|_| {
            let input = before(&mut data);
            let start = cpu::thread_time();
            call(&mut data, input);
            cpu::thread_time() - start
        })
        .collect();
    samples.sort();
    samples[50] as f64 / data.len() as f64
}

struct Measure(usize);

impl Visit for Measure {
    type Output = (f64, Costs);

    fn visit<F: Form>(self) -> (f64, Costs) {
        let schemes: Vec<_> =
            F::committee(self.0 as u32, 0).into_iter().map(|member| member.scheme).collect();
        let hash = each_byte(|data| drop(black_box(F::Hasher::hash(&[data]).to_vec())));
        (hash, Costs::measure::<F::Hasher, _>(&schemes))
    }
}

impl Table {
    /// Measures the costs outside the schemes on this machine.
    ///
    /// The cost of a poll covers all work that has no line of its own. It is what remains when a run that
    /// is charged by the other lines is set beside the same run with each poll timed.
    pub fn measure() -> Self {
        let copy = each_byte(|data| drop(black_box(data.to_vec())));
        let cipher = || Some(ChaCha20Poly1305::random(StdRng::seed_from_u64(0)));
        let (mut alone, mut ours, mut theirs) = (cipher(), cipher(), cipher());
        let seal =
            each_byte(|data| alone = alone.take().and_then(|c| c.seal(&[], data)).map(|sealed| sealed.0));
        let sealed = |data: &mut [u8]| {
            let (next, tag) = theirs.take().and_then(|c| c.seal(&[], data)).expect("a record is sealed");
            theirs = Some(next);
            tag
        };
        let open =
            each_byte_after(sealed, |data, tag| ours = ours.take().and_then(|c| c.open(&[], data, &tag)));
        assert!(ours.is_some(), "each record opens");
        let sum = each_byte(|data| drop(black_box(Crc32::hash(&[data]).to_vec())));
        let relay = each_byte(|data| drop(black_box(Sha256::hash(&[data]).to_vec())));
        let mut table = Self::default();
        table.units.byte = [seal + copy, open + copy, copy, sum + 2.0 * copy, relay, 0.0];
        table.libraries = Library::ALL.map(|library| (library.name().into(), library.measure())).into();
        let mut scenario = Scenario::new(10, 1000);
        scenario.window = Duration::from_secs(20);
        table.fill(&[(Ed25519Lists::NAME, scenario.n)], 1);
        let (units, costs) = table.get::<Ed25519Lists>(&scenario);
        let timed = simulated::<Ed25519Lists>(&scenario, Charge::Measured, Default::default());
        let charged = simulated::<Ed25519Lists>(&scenario, Charge::Table(units), costs);
        let block = |outcome: &Outcome| outcome.cpu * 1e6 / outcome.rate;
        table.units.poll = (block(&timed) - block(&charged)).max(0.0) / (timed.polls / timed.rate);
        table
    }

    /// The unit costs of a run, and the costs of its scheme.
    pub fn get<F: Form>(&self, scenario: &Scenario) -> (Units, Costs) {
        let (hash, costs) = &self.forms[&(F::NAME.to_string(), scenario.n)];
        let mut units = self.units;
        units.byte[cpu::HASH] = *hash;
        (units.verify, units.sign) = self.libraries[scenario.library.name()];
        (units, costs.clone())
    }

    /// Whether the table holds the costs outside the schemes.
    pub fn has_units(&self) -> bool {
        let known = |of: &Library| self.libraries.contains_key(of.name());
        self.units.byte[0] > 0.0 && Library::ALL.iter().all(known)
    }

    /// Whether the table holds these forms at these sizes.
    pub fn holds(&self, wanted: &[(&str, usize)]) -> bool {
        wanted.iter().all(|&(form, n)| self.forms.contains_key(&(form.to_string(), n)))
    }

    /// Measures the lines that the table lacks, on up to four threads.
    pub fn fill(&mut self, wanted: &[(&str, usize)], threads: usize) {
        let (next, known, found) = (AtomicUsize::new(0), &*self, Mutex::new(Vec::new()));
        let missing = |line: &(String, usize)| !known.forms.contains_key(line);
        let lines: BTreeSet<_> =
            wanted.iter().map(|&(form, n)| (form.to_string(), n)).filter(missing).collect();
        let lines: Vec<_> = lines.into_iter().collect();
        let work = || {
            while let Some(line) = lines.get(next.fetch_add(1, SeqCst)) {
                let costs = forms::visit(&line.0, line.1, Measure(line.1));
                found.lock().push((line.clone(), costs));
            }
        };
        thread::scope(|scope| (0..threads.min(4)).for_each(|_| drop(scope.spawn(work))));
        self.forms.extend(found.into_inner());
    }

    /// The table as rows, in ms for a call or for a million bytes.
    pub fn rows(&self) -> Vec<Row> {
        let row = |design: &str, setting: &Setting, what: &str, value: f64| {
            Row::median(design, setting, &format!("cost-{what}"), &[(value / 1e9, 1)])
        };
        let none = Setting::default();
        let bytes = ["seal", "open", "decode", "store", "relay"].iter().zip(self.units.byte);
        let mut rows: Vec<Row> =
            bytes.map(|(what, cost)| row("commonware", &none, what, cost * 1e6)).collect();
        rows.push(row("commonware", &none, "poll", self.units.poll));
        for (name, (verify, sign)) in &self.libraries {
            let setting = Setting::default().with_text("library", name);
            rows.push(row("mldsa", &setting, "verify", *verify));
            rows.extend((0..16).map(|i| row("mldsa", &setting.clone().with("share", i), "sign", sign[i])));
        }
        for ((name, n), (hash, Costs { sign, single, votes, form, assemble, certificate })) in &self.forms {
            let setting = Setting::new(n - (n - 1) / 3, *n, (n - 1) / 3);
            let names = "hash sign single votes vote form form-vote later-form later-form-vote assemble check later-check";
            let values =
                [&[hash * 1e6, *sign, *single][..], votes, form.as_flattened(), &[*assemble], certificate]
                    .concat();
            rows.extend(names.split(' ').zip(values).map(|(what, value)| row(name, &setting, what, value)));
        }
        rows
    }

    /// The table as text.
    pub fn write(&self) -> String {
        let list = |values: &[f64]| values.iter().map(|v| format!("{v:.0}")).collect::<Vec<_>>().join(" ");
        let [seal, open, decode, store, relay, _] = self.units.byte;
        let mut text = format!("units poll {:.0} ", self.units.poll);
        writeln!(text, "seal {seal:.3} open {open:.3} decode {decode:.3} store {store:.3} relay {relay:.3}")
            .unwrap();
        for (name, (verify, sign)) in &self.libraries {
            writeln!(text, "library {name} verify {verify:.0} sign {}", list(sign)).unwrap();
        }
        for ((name, n), (hash, Costs { sign, single, votes, form, assemble, certificate })) in &self.forms {
            write!(
                text,
                "{name} {n} hash {hash:.3} sign {sign:.0} single {single:.0} votes {} ",
                list(votes)
            )
            .unwrap();
            write!(text, "form {} assemble {assemble:.0} ", list(form.as_flattened())).unwrap();
            writeln!(text, "certificate {}", list(certificate)).unwrap();
        }
        text
    }

    /// Reads a table. Lines that begin with # are comments.
    pub fn read(text: &str) -> Self {
        let mut table = Self::default();
        for line in text.lines().filter(|line| !line.starts_with('#') && !line.is_empty()) {
            let words: Vec<&str> = line.split(' ').collect();
            let v: Vec<f64> = words.iter().filter_map(|word| word.parse().ok()).collect();
            match words[0] {
                "units" => {
                    assert_eq!(v.len(), 6, "the line of units holds six values");
                    table.units.poll = v[0];
                    table.units.byte = [v[1], v[2], v[3], v[4], v[5], 0.0];
                }
                "library" => {
                    table.libraries.insert(words[1].into(), (v[0], std::array::from_fn(|i| v[1 + i])));
                }
                name => {
                    let (votes, form) = ([v[4], v[5]], [[v[6], v[7]], [v[8], v[9]]]);
                    let (sign, single, assemble, certificate) = (v[2], v[3], v[10], [v[11], v[12]]);
                    let costs = Costs { sign, single, votes, form, assemble, certificate };
                    table.forms.insert((name.into(), v[0] as usize), (v[1], costs));
                }
            }
        }
        table
    }
}
