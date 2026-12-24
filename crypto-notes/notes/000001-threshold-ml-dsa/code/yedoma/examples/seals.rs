//! What the sealed form adds to a later signature on slots, counted on the built programs (Table 3 of
//! proofs/resets-seeds.md). The coordinator orders batches and runs as in the benchmark, one attempt at a time, and
//! the last f + 1 parties approve. Each order and each run is laid out in the plain form (with its round of approval),
//! under all seals and under lean seals, so the three forms are counted on the same work. Signing is real. A trusted
//! party runs the batches of the count. It voids no attempt, where real batches void under one in a thousand (the
//! benchmark's row void-used). Each step is weighted by how often a signature sends it. The tests on the low bits and
//! on z pass by the constants of the standard. The share of passes with over 55 hints, and the share at which the
//! band opens, come from calc/variants/exact_seeds_costs.py. As a check, each form then runs real batches, whose
//! messages must have the lengths of its own layout and not those of the other two.
//! cargo run --release -p yedoma --features lab --example seals [-- BATCHES]
#[cfg(all(feature = "sealed", feature = "lab"))]
#[path = "../tests/common/mod.rs"]
mod common;

#[cfg(all(feature = "sealed", feature = "lab"))]
mod count {
    use crate::common::World;
    use harness::{Meter, seed::Seeds};
    use seed_engine::keys::Long;
    use seed_engine::name::Request;
    use seed_engine::program::Plan;
    use std::collections::HashMap;
    use yedoma::Approval;
    use yedoma::coordinator::Turn;
    use yedoma::items::{New, Order};
    use yedoma::key::Group;
    use yedoma::layout::Layout;
    use yedoma::profile::{Kind, Profile};
    use yedoma::rule::Limits;
    use yedoma::sealed::Seals;
    use yedoma::sign::{Flow, Script, Stage};

    const FORMS: [Seals; 3] = [Seals::None, Seals::All, Seals::Lean];
    const STEPS: [&str; 11] = [
        "approval",
        "Top",
        "Shift on w",
        "Mark on w",
        "Shift on z, Fetch on w",
        "Mark on z",
        "Low, Fetch on z",
        "check 2",
        "Band",
        "check 3",
        "Release",
    ];

    /// Bytes by form and party.
    type Sent = [Vec<u64>; 3];

    struct Count {
        w: World,
        own: usize,
        forms: [Profile; 3],
        parts: HashMap<([u8; 64], usize), New>,
        batches: Sent,
        sealed: [Vec<usize>; 3],
        steps: Vec<(u64, Sent)>,
        /// Rounds in which some real message has another length than in the layout of each form.
        differ: [u64; 3],
        rounds: u64,
        signed: u64,
    }

    fn step(stage: Stage) -> usize {
        match stage {
            Stage::Top => 1,
            Stage::Shift(side) => 2 + 2 * side,
            Stage::Mark(side) => 3 + 2 * side,
            Stage::Low => 6,
            Stage::Check(2) => 7,
            Stage::Band => 8,
            Stage::Check(3) => 9,
            Stage::Release => 10,
            other => panic!("no round of its own on slots: {other:?}"),
        }
    }

    impl Count {
        fn new(plain: Profile, own: usize, real: bool) -> Count {
            let forms = FORMS.map(|s| if s == Seals::None { plain } else { plain.under(s) });
            let mut w = World::dealt(&forms[own], Long::Aes, Seeds::Run(own as u64));
            w.ideal = (!real).then(Default::default);
            let zero: Sent = core::array::from_fn(|_| vec![0; plain.n]);
            let (batches, steps) = (zero.clone(), vec![(0, zero); STEPS.len()]);
            let (parts, sealed) = (HashMap::new(), Default::default());
            Count { w, own, forms, parts, batches, sealed, steps, differ: [0; 3], rounds: 0, signed: 0 }
        }

        /// Compares the real messages of a round with the lengths in each form.
        fn compare(&mut self, sent: &[Vec<u8>], lengths: &[Vec<usize>; 3]) {
            self.rounds += 1;
            for i in 0..3 {
                self.differ[i] += sent.iter().zip(&lengths[i]).any(|(m, &l)| m.len() != l) as u64;
            }
        }

        fn plans(&self, order: &Order) -> [Plan; 3] {
            let carried: Vec<_> =
                order.carried().iter().map(|x| self.parts[&(x.0.batch, x.0.index)]).collect();
            let all = (1 << self.forms[0].n) - 1;
            self.forms.map(|p| Layout::new(&p, &self.w.terms, all, order, &carried, 0).unwrap().1)
        }

        /// The messages of a real batch, from Join to Verdict.
        fn run(&mut self, request: &[u8]) -> Vec<Vec<Vec<u8>>> {
            let mut all =
                vec![self.w.parties.iter_mut().map(|p| p.join(request).unwrap()).collect::<Vec<_>>()];
            loop {
                let (replies, last) = self.w.coordinator.batch(all.last().unwrap()).unwrap();
                let both = self.w.parties.iter_mut().zip(&replies);
                if last {
                    both.for_each(|(p, b)| p.verdict(b).unwrap());
                    return all;
                }
                all.push(both.map(|(p, b)| p.step(b).unwrap()).collect());
            }
        }

        fn batch(&mut self, size: usize, counts: bool) {
            let n = self.forms[0].n;
            let salts = self.w.salts(&mut Meter::new(n)).unwrap();
            let (order, digest, real) = if let Some(twist) = self.w.ideal.clone() {
                let (request, order) = self.w.coordinator.request_ideal(size, &salts).unwrap();
                let seen = self.w.run_ideal(&request, &order, &twist).unwrap();
                let digest = seen.digest;
                self.w.coordinator.pass_ideal(seen);
                self.w.clear = Default::default();
                (order, digest, None)
            } else {
                let request = self.w.coordinator.request(size, &salts).unwrap();
                let body = Request::decode(&request).unwrap().body;
                let order = Order::decode(&self.forms[self.own], (1 << n) - 1, &body).unwrap();
                let sent = self.run(&request);
                (order, self.w.coordinator.ready().0[0].batch, Some(sent))
            };
            let plans = self.plans(&order);
            for (kind, list) in [(Kind::Kept, &order.kept), (Kind::Fresh, &order.fresh)] {
                self.parts.extend(list.iter().enumerate().map(|(i, x)| ((digest, order.index(kind, i)), *x)));
            }
            let rounds = plans[0].rounds();
            assert!(plans.iter().all(|x| x.rounds() == rounds), "no form adds a round");
            for r in 0..rounds + 2 {
                let length = |x: &Plan, j| match r {
                    0 => 32 * (n - 1),
                    r if r > rounds => x.rings().iter().map(|r| r.bytes(1)).sum::<usize>() * (n - 1),
                    r => x.sent(r, j),
                };
                let lengths = [0, 1, 2].map(|i| (0..n).map(|j| length(&plans[i], j)).collect::<Vec<_>>());
                if let Some(sent) = &real {
                    self.compare(&sent[r], &lengths);
                }
                for (i, j) in (0..3 * n).map(|k| (k / n, k % n)).filter(|_| counts) {
                    self.batches[i][j] += (lengths[i][j] + (r == 0) as usize * salts[j].len()) as u64;
                }
            }
            for i in (0..3).filter(|_| counts) {
                self.sealed[i].push((1..=rounds).filter(|&r| plans[i].sealers(r).0 != 0).count());
            }
        }

        /// Signs until this many further batches have filled the pool again.
        fn sign(&mut self, size: usize, batches: u64) {
            let (n, group) = (self.forms[0].n, self.w.parties[0].group().clone());
            let groups = self.forms.map(|profile| Group { profile, ..group.clone() });
            let (last, approvers) = (self.w.batches + batches, self.w.coordinator.sets().1);
            let (mut run, mut round, mut scripts, mut fresh) = (0, 0, Vec::<(Script, Plan)>::new(), true);
            let mut turn = self.w.coordinator.begin(b"", &self.signed.to_le_bytes()).unwrap();
            loop {
                let approval = Approval::new(&group, b"", &self.signed.to_le_bytes()).unwrap();
                let mut answer = |to: &[Vec<u8>]| -> Vec<Vec<u8>> {
                    let both = self.w.parties.iter_mut().zip(to).enumerate();
                    let gives = |j: usize| (approvers >> j & 1 == 1).then_some(&approval);
                    both.map(|(j, (p, b))| p.sign(gives(j), b).unwrap()).collect()
                };
                let sent = match turn {
                    Turn::Send(to) => answer(&to),
                    Turn::Signed(sig) => {
                        let message = self.signed.to_le_bytes();
                        Meter::new(n).signed_stock(&self.w.pk(), b"", &message, &sig);
                        (self.signed, fresh) = (self.signed + 1, true);
                        turn = self.w.coordinator.begin(b"", &self.signed.to_le_bytes()).unwrap();
                        continue;
                    }
                    Turn::Empty(close) => {
                        answer(&close);
                        self.batch(size, true);
                        if self.w.batches == last {
                            return;
                        }
                        turn = self.w.coordinator.resume().unwrap();
                        continue;
                    }
                };
                let runs = self.w.coordinator.counts.runs;
                let (request, live, _) = self.w.coordinator.live().unwrap();
                if run != runs {
                    let facts = [live.tries[0].facts];
                    let new = |g| Script::new(g, &self.w.terms, request, &facts, Limits::ALL).unwrap();
                    (scripts, run, round) = (groups.iter().map(new).collect(), runs, 1);
                }
                // The plain form asks for approval once for a message, in a round of its own.
                if fresh {
                    let macs: Vec<_> = (0..n).map(|j| (approvers >> j & 1) as usize * 32 * (n - 1)).collect();
                    self.steps[0].0 += 1;
                    (0..n).for_each(|j| self.steps[0].1[0][j] += macs[j] as u64);
                    fresh = false;
                    if self.own == 0 {
                        self.compare(&sent, &[macs, vec![0; n], vec![0; n]]);
                        turn = self.w.coordinator.round(&sent).unwrap();
                        continue;
                    }
                }
                assert!(scripts.iter().all(|x| x.0.stage == live.stage), "one path in all forms");
                let (at, length) = (step(live.stage), |i: usize, j| scripts[i].1.sent(round, j));
                let lengths = [0, 1, 2].map(|i| (0..n).map(|j| length(i, j)).collect::<Vec<_>>());
                self.compare(&sent, &lengths);
                self.steps[at].0 += 1;
                for (i, j) in (0..3 * n).map(|k| (k / n, k % n)) {
                    self.steps[at].1[i][j] += lengths[i][j] as u64;
                }
                turn = self.w.coordinator.round(&sent).unwrap();
                let goes_on = self.w.coordinator.live().filter(|_| self.w.coordinator.counts.runs == run);
                if let (Some((_, _, relay)), Turn::Send(_)) = (goes_on, &turn) {
                    for (x, g) in scripts.iter_mut().zip(&groups) {
                        if let Flow::Send(Some(longer)) = x.0.next(g, relay).unwrap() {
                            x.1 = *longer;
                        }
                    }
                    round += 1;
                }
            }
        }
    }

    /// How often a signature sends each step.
    fn rates(band: f64, seen: &[(u64, Sent)]) -> [f64; 11] {
        let low = (16.0 * 523383.0 / 8380417.0f64).powi(1536);
        let (z, miss) = ((1048183.0 / 1048576.0f64).powi(1280), 0.0038);
        let (tries, tests, counts) =
            (1.0 / (low * z * (1.0 - miss)), 1.0 / (z * (1.0 - miss)), 1.0 / (1.0 - miss));
        // A check may take several rounds. Check 2 follows each count that goes on, and check 3 each band that does.
        let each = |rounds: usize, of: u64| seen[rounds].0 as f64 / of.max(1) as f64;
        let (two, three) = (each(7, seen[6].0) * counts, each(9, seen[8].0) * counts * band);
        [1.0, tries, tries, tries, tests, tests, counts, two, counts * band, three, 1.0]
    }

    /// The count for one setting, and whether its checks hold.
    fn setting(f: usize, size: usize, band: f64, batches: u64) -> (String, bool) {
        let (plain, mut out) = (Profile::packed(f), String::new());
        let mut c = Count::new(plain, 0, false);
        c.batch(size, false);
        c.sign(size, batches);
        let (used, approvers) = (c.w.coordinator.counts, c.w.coordinator.sets().1);
        let (rate, n) = (rates(band, &c.steps), plain.n);
        let mut say = |line: String| out += &(line + "\n");
        let (started, void, signed) = (used.started, used.void, c.signed);
        say(format!(
            "{n} parties, f = {f}, batches of {size}: {batches} batches, {started} attempts, {void} void, {signed} signatures"
        ));
        say("  step | sends a signature: counted, seen | bytes of party 0 and of the last party, which approves: plain; added under all seals; under lean seals".into());
        let mut line = |name: &str, rate: f64, of: u64, x: &Sent| {
            let mean = |j: usize| [0, 1, 2].map(|i| x[i][j] as f64 / of.max(1) as f64);
            let (a, b, seen) = (mean(0), mean(n - 1), of as f64 / signed as f64);
            let more = |i: usize| format!("{:.0}, {:.0}", a[i] - a[0], b[i] - b[0]);
            say(format!(
                "  {name} | {rate:.3}, {seen:.3} | {:.0}, {:.0}; {}; {}",
                a[0],
                b[0],
                more(1),
                more(2)
            ));
        };
        line("batch", rate[1] * batches as f64 / started as f64, batches, &c.batches);
        (0..STEPS.len()).for_each(|s| line(STEPS[s], rate[s], c.steps[s].0, &c.steps[s].1));
        let span = |x: &[usize]| format!("{} to {}", x.iter().min().unwrap(), x.iter().max().unwrap());
        say(format!(
            "  sealed rounds of a batch: {} under all seals, {} under lean seals",
            span(&c.sealed[1]),
            span(&c.sealed[2])
        ));
        let total = |i: usize, j: usize| {
            let each = |s: usize| rate[s] * c.steps[s].1[i][j] as f64 / c.steps[s].0.max(1) as f64;
            (c.batches[i][j] as f64 / started as f64 * rate[1] + (0..STEPS.len()).map(each).sum::<f64>())
                / 1e3
        };
        for (who, bit) in [("a party that does not approve", 0), ("an approver", 1)] {
            let added = |i: usize| {
                let all = (0..n).filter(|j| approvers >> j & 1 == bit).map(|j| total(i, j) - total(0, j));
                let (low, high) = all.fold((f64::MAX, 0.0f64), |s, x| (s.0.min(x), s.1.max(x)));
                format!("{low:.2} to {high:.2}")
            };
            say(format!("  kB added at {who}: {} under all seals, {} under lean seals", added(1), added(2)));
        }
        let most = [0, 1, 2].map(|i| (0..n).max_by(|&a, &b| total(i, a).total_cmp(&total(i, b))).unwrap());
        let kb = |i: usize| format!("{:.2} (party {})", total(i, most[i]), most[i]);
        say(format!(
            "  kB that the busiest party sends: plain {}, all seals {}, lean seals {}",
            kb(0),
            kb(1),
            kb(2)
        ));
        let added = |i: usize| total(i, most[i]) - total(0, most[0]);
        say(format!(
            "  kB added from busiest to busiest: {:.2} under all seals, {:.2} under lean seals",
            added(1),
            added(2)
        ));
        let mut good = c.differ[0] == 0;
        for own in 0..3 {
            let mut c = Count::new(plain, own, true);
            c.batch(size, false);
            c.sign(size, 1);
            let holds = c.differ[own] == 0 && (0..3).all(|i| i == own || c.differ[i] > 0);
            let (word, seals, [a, b, l]) = (if holds { "ok  " } else { "FAIL" }, FORMS[own], c.differ);
            say(format!(
                "  {word} real batches, seals {seals:?}: {} signatures; of {} rounds {a}, {b} and {l} differ from the three layouts",
                c.signed, c.rounds
            ));
            good &= holds;
        }
        (out, good)
    }

    pub fn main() {
        let batches = std::env::args().find_map(|a| a.parse().ok()).unwrap_or(100);
        let all = [(1, 32, 0.014), (2, 33, 0.027), (4, 35, 0.073)];
        let runs = all.map(|(f, size, band)| std::thread::spawn(move || setting(f, size, band, batches)));
        let ends = runs.map(|x| x.join().unwrap());
        ends.iter().for_each(|x| print!("{}", x.0));
        assert!(ends.iter().all(|x| x.1));
    }
}

fn main() {
    #[cfg(all(feature = "sealed", feature = "lab"))]
    count::main();
    #[cfg(not(all(feature = "sealed", feature = "lab")))]
    println!("this example needs the features sealed and lab");
}
