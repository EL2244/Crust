//! Cells of the benchmark, and their rows.
use crate::{
    cpu::Charge,
    forms::{self, About, BlsSeed, Form, Visit},
    lattice::Library,
    node::CHANNEL_NAMES,
    run::{Fault, Outcome, Scenario, real, simulated},
    table::Table,
    wire::{Control, Links},
};
use chain_relay::Settings;
use harness::{Row, Setting};
use std::{
    collections::HashMap,
    fs,
    io::ErrorKind,
    num::NonZeroU64,
    sync::{
        Mutex,
        atomic::{AtomicUsize, Ordering::SeqCst},
    },
    thread,
    time::Duration,
};

/// The clock of a run.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Clock {
    /// Simulated time, with work charged by a table. A seed repeats the run.
    Table,
    /// Simulated time, with each poll timed.
    Timed,
    /// Real time.
    Real,
}

impl Clock {
    /// All clocks.
    pub const ALL: [Self; 3] = [Self::Table, Self::Timed, Self::Real];

    /// The name in rows.
    pub fn name(self) -> &'static str {
        ["table", "timed", "real"][self as usize]
    }
}

/// One form in one setting.
#[derive(Clone, Debug)]
pub struct Cell {
    /// The name of the form.
    pub form: &'static str,
    /// The setting. Repeats take the seeds that follow its seed.
    pub scenario: Scenario,
    /// The clock.
    pub clock: Clock,
}

struct Play<'a>(&'a Cell, &'a Table);

impl Visit for Play<'_> {
    type Output = Outcome;

    fn visit<F: Form>(self) -> Outcome {
        let Play(Cell { scenario, clock, .. }, table) = self;
        let outcome = match clock {
            Clock::Real => real::<F>(scenario),
            Clock::Timed => simulated::<F>(scenario, Charge::Measured, Default::default()),
            Clock::Table => {
                let (units, costs) = table.get::<F>(scenario);
                simulated::<F>(scenario, Charge::Table(units), costs)
            }
        };
        assert!(outcome.view < F::VIEWS, "the run passed the views that were prepared");
        outcome
    }
}

impl Cell {
    /// Runs the cell once. It panics if two validators part, if one blocks another, if the span lacks work of
    /// a root, if a wait beside mute leaders met its limit, or if a late validator did not catch up.
    pub fn run(&self, table: &Table) -> Outcome {
        let outcome = forms::visit(self.form, self.scenario.n, Play(self, table));
        assert!(outcome.one_chain && outcome.blocked == 0, "{self:?} gave {outcome:?}");
        assert!(!self.lacks_root(&outcome), "the root had not signed when the span ended in {self:?}");
        assert!(!outcome.cut, "a wait beside mute leaders met its limit in {self:?}");
        let joined = outcome.joined.is_some() || self.scenario.fault != Fault::Late;
        assert!(joined, "the late validator had not caught up when the span ended in {self:?}");
        outcome
    }

    /// Whether a root signed no card in the span or, in a calm run, left one waiting.
    pub fn lacks_root(&self, outcome: &Outcome) -> bool {
        let waits = self.scenario.fault == Fault::Calm && outcome.unrooted > 0;
        self.form == "rooted-side-signer" && outcome.blocks > 0 && (outcome.rooted == 0 || waits)
    }

    fn setting(&self) -> Setting {
        let Scenario { n, payload, links, cores, fault, slow, sync, warm, window, relay, library, .. } =
            &self.scenario;
        let setting = Setting::new(n - (n - 1) / 3, *n, (n - 1) / 3)
            .with("block", *payload)
            .with("regions", links.delays.len())
            .with("delay-ms", links.mean().as_millis() as usize)
            .with("mbit", (links.rate / 1_000_000) as usize)
            .with("cores", *cores)
            .with_text("relay", if relay.is_some() { "on" } else { "off" })
            .with_text("fault", fault.name())
            .with_text("clock", self.clock.name());
        let lattice = forms::ALL.iter().any(|form| form.name == self.form && form.lattice);
        let setting = if lattice { setting.with_text("library", library.name()) } else { setting };
        let open = links.window == Control::Open;
        let mut setting = if open { setting } else { setting.with_text("window", links.window.name()) };
        if links.loss > 0 {
            setting = setting.with("loss-ppm", links.loss as usize);
        }
        if self.form.ends_with("-liars") {
            setting = setting.with_text("liars", "on");
        }
        if self.form.ends_with("-spread") {
            setting = setting.with_text("spread", "on");
        }
        // Times appear where they differ from their defaults.
        let (usual, times, own) = (Scenario::new(0, 0), Settings::default(), relay.unwrap_or_default());
        for (name, time, usual) in [
            ("slow-ms", *slow, usual.slow),
            ("idle-from-ms", links.idle_from, usual.links.idle_from),
            ("sync-ms", *sync, usual.sync),
            ("warm-ms", *warm, usual.warm),
            ("span-ms", *window, usual.window),
            ("grace-ms", own.grace, times.grace),
            ("hold-ms", own.hold, times.hold),
            ("ask-ms", own.timeout, times.timeout),
        ] {
            setting = if time == usual { setting } else { setting.with(name, time.as_millis() as usize) };
        }
        setting
    }

    /// Whether the other cell is threshold BLS with its seed in the same setting.
    fn has_yardstick(&self, other: &Cell) -> bool {
        let place = |Cell { scenario: s, clock, .. }: &Cell| {
            (s.n, s.payload, s.links.clone(), s.cores, s.fault, *clock)
        };
        let plain = |cell: &Cell| cell.form == BlsSeed::NAME && cell.scenario.slow.is_zero();
        plain(other) && !plain(self) && place(self) == place(other)
    }

    /// The rows of the cell: medians over the repeats, with their quartiles. Ratios set each repeat beside
    /// the yardstick's repeat on the same seed. Rows that end in -p90 give a percentile, with median and
    /// maximum, and counts of unserved blocks a mean, with the least and the greatest.
    pub fn rows(&self, repeats: &[Outcome], yardstick: Option<&[Outcome]>) -> Vec<Row> {
        let (setting, blocks) = (self.setting(), repeats.iter().map(|outcome| outcome.blocks).sum());
        let design = self.form.trim_end_matches("-spread").trim_end_matches("-liars");
        let row = |what: &str, unit, values: Vec<f64>| {
            let values: Vec<(f64, u64)> = values.iter().map(|value| (value / 1e3, 1)).collect();
            Row { unit, runs: blocks, ..Row::median(design, &setting, what, &values) }
        };
        type Value = fn(&Outcome) -> f64;
        let of = |value: Value| repeats.iter().map(value).collect::<Vec<f64>>();
        let (rate, latency): (Value, Value) = (|o| o.rate, |o| o.latency[0]);
        let (bytes, cpu): (Value, Value) = (|o| o.sent.iter().sum::<f64>() / o.rate, |o| o.cpu / o.rate);
        let mut rows = vec![row("block-rate", "count", of(rate))];
        if self.scenario.fault != Fault::Calm || repeats.iter().any(|outcome| outcome.gap >= 1000.0) {
            rows.push(row("longest-gap", "ms", of(|o| o.gap)));
            rows.push(row("empty-views", "count", of(|o| o.empty as f64)));
        }
        if self.form == "rooted-side-signer" {
            rows.push(row("span", "ms", of(|o| o.span)));
            rows.push(row("rooted-cards", "count", of(|o| o.rooted as f64)));
        }
        if let Some(joined) = repeats.iter().map(|outcome| outcome.joined).collect::<Option<Vec<_>>>() {
            let costs = [
                ("join-time", "ms"),
                ("join-blocks", "count"),
                ("join-bytes", "B"),
                ("join-bytes-backfill", "B"),
            ];
            for (place, (what, unit)) in costs.into_iter().enumerate() {
                rows.push(row(what, unit, joined.iter().map(|figures| figures[place]).collect()));
            }
            // The counts of bytes sent leave out what goes to the late validator.
            return rows;
        }
        if repeats.iter().any(|outcome| outcome.dropped > 0) {
            rows.push(row("dropped-sends", "count", of(|o| o.dropped as f64)));
        }
        if repeats.iter().any(|outcome| outcome.blocks == 0) {
            return rows;
        }
        rows.push(row("finality", "ms", of(latency)));
        rows.push(row("finality-p99", "ms", of(|o| o.latency[1])));
        // Off Linux the real clock counts no processor time.
        let counted = cfg!(target_os = "linux") || self.clock != Clock::Real;
        if counted {
            rows.push(row("chain-cpu-block", "ms", of(cpu)));
        }
        rows.push(row("chain-bytes-block", "B", of(bytes)));
        rows.push(row("chain-wire-block", "B", of(|o| o.wire / o.rate)));
        for (channel, name) in CHANNEL_NAMES.iter().enumerate() {
            let values: Vec<f64> = repeats.iter().map(|o| o.sent[channel] / o.rate).collect();
            if values.iter().any(|value| *value > 0.0) {
                rows.push(row(&format!("chain-bytes-block-{name}"), "B", values));
            }
        }
        if repeats.iter().all(|outcome| !outcome.lag[0].is_empty()) {
            // The lags of all repeats are pooled.
            for (what, place) in [("service-lag", 0), ("service-lag-median-validator", 1)] {
                let mut lags: Vec<f64> =
                    repeats.iter().flat_map(|outcome| outcome.lag[place].clone()).collect();
                lags.sort_by(f64::total_cmp);
                let (value, high) = (lags[lags.len() * 9 / 10], lags[lags.len() - 1]);
                let median = row(what, "ms", lags);
                let (what, low) = (format!("{what}-p90"), median.value);
                rows.push(Row { what, value, stat: "p90", low, high, ..median.clone() });
                rows.push(median);
            }
            rows.push(row("service-share", "count", of(|o| o.served)));
            // A median would hide cuts in few of the repeats, which the pooled lags hold.
            for (what, place) in [("service-unserved", 0), ("service-unserved-median-validator", 1)] {
                let counts: Vec<_> = repeats.iter().map(|o| (o.unserved[place] as f64, 1)).collect();
                rows.push(Row { runs: blocks, ..Row::mean(design, &setting, what, "count", &counts) });
            }
        }
        if self.clock == Clock::Real {
            rows.push(row("link-lateness", "ms", of(|o| o.late)));
            rows.push(row("pinned", "count", of(|o| f64::from(o.pinned))));
        }
        if let Some(yardstick) = yardstick.filter(|all| all.iter().all(|outcome| outcome.blocks > 0)) {
            for (what, value) in [("rate", rate), ("latency", latency), ("bytes", bytes), ("cpu", cpu)] {
                if what == "cpu" && !counted {
                    continue;
                }
                let ratios = repeats.iter().zip(yardstick).map(|(ours, theirs)| value(ours) / value(theirs));
                rows.push(row(&format!("chain-{what}"), "count", ratios.collect()));
            }
        }
        rows
    }
}

/// Runs each cell this many times and gives the rows. Runs on the simulated clock share the given number
/// of threads. Runs in real time go one after another, with the repeats of a cell spread over the time.
pub fn play(cells: &[Cell], repeats: usize, threads: usize, table: &Table) -> Vec<Row> {
    let (next, done) =
        (AtomicUsize::new(0), Mutex::new(vec![vec![Outcome::default(); repeats]; cells.len()]));
    let threads = if cells.iter().any(|cell| cell.clock == Clock::Real) { 1 } else { threads };
    let work = || {
        loop {
            let job = next.fetch_add(1, SeqCst);
            let (place, repeat) = (job % cells.len(), job / cells.len());
            if repeat >= repeats {
                break;
            }
            let mut cell = cells[place].clone();
            cell.scenario.seed += repeat as u64;
            let outcome = cell.run(table);
            done.lock().expect("no panic under the lock")[place][repeat] = outcome;
        }
    };
    thread::scope(|scope| (0..threads).for_each(|_| drop(scope.spawn(work))));
    let done = done.into_inner().expect("no panic under the lock");
    let yardstick =
        |cell: &Cell| cells.iter().position(|other| cell.has_yardstick(other)).map(|place| &done[place][..]);
    cells.iter().zip(&done).flat_map(|(cell, outcomes)| cell.rows(outcomes, yardstick(cell))).collect()
}

/// Runs the cells that these words name, as README.md describes them.
pub fn command(words: &[String]) -> Vec<Row> {
    let given: HashMap<&str, &str> = words.iter().filter_map(|word| word.split_once('=')).collect();
    let known = "form n block regions delay mbit window idle loss fault cores slow clock library grace hold ask sync \
                 warm seconds seed repeats threads costs";
    for word in words {
        let name = word.split('=').next().expect("a word");
        assert!(
            given.contains_key(name) && known.split(' ').any(|known| known == name),
            "unknown word {word}"
        );
    }
    let list = |name: &str, default: &'static str| given.get(name).copied().unwrap_or(default).split(',');
    let numbers = |name, default| list(name, default).map(|word| word.parse::<u64>().expect("a number"));
    let number = |name, default| numbers(name, default).next().expect("a number");
    fn named<T: Copy>(all: &[T], name: fn(T) -> &'static str, word: &str) -> T {
        *all.iter().find(|item| name(**item) == word).unwrap_or_else(|| panic!("nothing is named {word}"))
    }

    let mut base = Scenario::new(0, 0);
    base.sync = Duration::from_millis(number("sync", "0"));
    base.warm = Duration::from_secs(number("warm", "3"));
    base.window = Duration::from_secs(number("seconds", "10"));
    base.seed = number("seed", "1");
    let mut cells = vec![Cell { form: "", scenario: base, clock: Clock::Table }];
    let mut vary = |name, default, set: &dyn Fn(&mut Cell, &str)| {
        let with = |cell: &Cell, word| {
            let mut cell = cell.clone();
            set(&mut cell, word);
            cell
        };
        cells = cells.iter().flat_map(|cell| list(name, default).map(move |word| with(cell, word))).collect();
    };
    let delay = Duration::from_millis(number("delay", "50"));
    vary("n", "4", &|cell, word| cell.scenario.n = word.parse().expect("a number"));
    vary("block", "100000", &|cell, word| cell.scenario.payload = word.parse().expect("a number"));
    vary("regions", "1", &|cell, word| {
        let five = named(&[false, true], |five| ["1", "5"][usize::from(five)], word);
        cell.scenario.links = if five { Links::five_regions(0) } else { Links::new(delay, 0) }
    });
    vary("mbit", "1000", &|cell, word| {
        cell.scenario.links.rate = 1_000_000 * word.parse::<u64>().expect("a number")
    });
    vary("window", "open", &|cell, word| {
        cell.scenario.links.window = named(&Control::ALL, Control::name, word)
    });
    vary("idle", "0", &|cell, word| {
        cell.scenario.links.idle_from = Duration::from_secs(word.parse().expect("a number"))
    });
    vary("loss", "0", &|cell, word| cell.scenario.links.loss = word.parse().expect("a number"));
    vary("fault", "calm", &|cell, word| cell.scenario.fault = named(&Fault::ALL, Fault::name, word));
    vary("cores", "2", &|cell, word| cell.scenario.cores = word.parse().expect("a number"));
    vary("slow", "0", &|cell, word| {
        cell.scenario.slow = Duration::from_millis(word.parse().expect("a number"))
    });
    vary("clock", "table", &|cell, word| cell.clock = named(&Clock::ALL, Clock::name, word));
    vary("library", "plain", &|cell, word| cell.scenario.library = named(&Library::ALL, Library::name, word));
    let ms = |name, default: Duration| {
        given.get(name).map_or(default, |_| Duration::from_millis(number(name, "")))
    };
    let relay = Settings::default();
    let (grace, hold, timeout) = (ms("grace", relay.grace), ms("hold", relay.hold), ms("ask", relay.timeout));
    let relay = Settings { grace, hold, timeout, ..relay };
    // A form named with a plus runs on the relay, which paces its answers at half the rate of the uplink.
    let all = forms::ALL
        .iter()
        .flat_map(|form| [(form, false), (form, true)])
        .filter(|(form, on)| form.lists || !on);
    let name = |(form, on): &(&About, bool)| format!("{}{}", form.name, if *on { "+" } else { "" });
    let wanted = |form: &(&About, bool)| list("form", "all").any(|word| word == "all" || word == name(form));
    let forms: Vec<_> = all.filter(wanted).collect();
    let missing =
        list("form", "all").find(|word| *word != "all" && !forms.iter().any(|form| name(form) == *word));
    assert!(missing.is_none(), "no form is named {missing:?}");
    let first = list("library", "plain").next();
    let each = |cell: &Cell| -> Vec<Cell> {
        let fits = |(form, _): &&(&About, bool)| {
            (form.tabled || cell.clock != Clock::Table)
                && (form.lattice || Some(cell.scenario.library.name()) == first)
        };
        let relay = Settings { rate: NonZeroU64::new(cell.scenario.links.rate / 16), ..relay };
        let with = |on: bool| Scenario { relay: on.then_some(relay), ..cell.scenario.clone() };
        forms
            .iter()
            .filter(fits)
            .map(|(form, on)| Cell { form: form.name, scenario: with(*on), ..*cell })
            .collect()
    };
    let cells: Vec<Cell> = cells.iter().flat_map(each).collect();
    assert!(!cells.is_empty(), "these forms do not run on this clock");

    let processors = thread::available_parallelism().map_or(1, |count| count.get() as u64);
    let threads = given.get("threads").map_or(processors, |_| number("threads", "1")) as usize;

    assert!(threads > 0, "at least one thread");

    // A table with a header comes from another machine and stays as it is. Any other is filled and kept. A line of units with other than six values panics in read.
    let mut table = Table::default();
    let tabled = cells.iter().any(|cell| cell.clock == Clock::Table);
    assert!(tabled || number("repeats", "1") > 0, "the table of costs belongs to clock=table");
    if tabled {
        let file = given.get("costs").copied().unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/costs.txt"));
        let text = match fs::read_to_string(file) {
            Err(error) if error.kind() == ErrorKind::NotFound => String::new(),
            text => text.expect("the file of costs can be read"),
        };
        table = Table::read(&text);
        let tabled = cells.iter().filter(|cell| cell.clock == Clock::Table);
        let wanted: Vec<_> = tabled.map(|cell| (cell.form, cell.scenario.n)).collect();
        if !table.holds(&wanted) || !table.has_units() {
            let foreign = text.starts_with('#');
            assert!(!foreign, "{file} lacks a line: name a new file with costs=, to measure this machine");
            if !table.has_units() {
                table = Table::measure();
            }
            table.fill(&wanted, threads);
            fs::write(file, table.write()).expect("the table is written");
            table = Table::read(&table.write());
        }
    }
    match number("repeats", "1") {
        0 => table.rows(),
        repeats => play(&cells, repeats as usize, threads, &table),
    }
}
