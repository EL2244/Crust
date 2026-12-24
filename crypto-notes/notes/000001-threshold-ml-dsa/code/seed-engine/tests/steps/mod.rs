//! A reader for the files vectors/steps*.txt, which hold their own inputs. The head of steps.txt tells their form.
//! With STEPS_BYTES set, it prints each message and reply in full.
mod calls;

use calls::{Script, by_lanes, of_f, of_k};
use harness::{Vectors, hex, vectors};
use mldsa::keccak::Xof;
use seed_engine::family::Family;
use seed_engine::hash::Digest;
use seed_engine::keys::{self, Keys, Long, Origin, Report, Terms};
use seed_engine::name::{self, Request, Salt};
use seed_engine::pieces::Pieces;
use seed_engine::program::{Parties, Program, Ring, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
#[cfg(feature = "sealed")]
use seed_engine::sealed::{self, Process};
use seed_engine::setup::{self, Setup};
use seed_engine::{Abort, Set, draw};
use std::collections::HashMap;

/// The batches so far, with the state of each target and the name.
type Done = HashMap<String, (Script, Vec<(usize, Run)>, Digest)>;

struct Words<'a>(Vec<&'a str>);

impl<'a> Words<'a> {
    fn of(text: &'a str) -> Words<'a> {
        Words(text.split(' ').collect())
    }

    fn has(&self, key: &str) -> bool {
        self.0.contains(&key)
    }

    /// The word that stands some places after a key.
    fn past(&self, key: &str, by: usize) -> &'a str {
        self.0[self.0.iter().position(|x| *x == key).unwrap_or_else(|| panic!("no word {key}")) + by]
    }

    fn get(&self, key: &str) -> &'a str {
        self.past(key, 1)
    }

    fn find(&self, key: &str) -> Option<&'a str> {
        self.has(key).then(|| self.get(key))
    }

    fn number(&self, key: &str) -> usize {
        self.get(key).parse().unwrap()
    }

    fn number_or(&self, key: &str, none: usize) -> usize {
        self.find(key).map_or(none, |x| x.parse().unwrap())
    }

    /// The bytes of the text after a key.
    fn bytes<const N: usize>(&self, key: &str) -> [u8; N] {
        bytes(self.get(key), N).try_into().unwrap()
    }

    /// The same at holder j.
    fn own<const N: usize>(&self, key: &str, j: usize) -> [u8; N] {
        bytes(&format!("{}/{j}", self.get(key)), N).try_into().unwrap()
    }

    /// The letters of the word after a key.
    fn letters(&self, key: &str) -> &'a [u8] {
        if self.get(key) == "-" { b"" } else { self.get(key).as_bytes() }
    }

    /// Pairs a/b.
    fn pairs(&self, key: &str) -> Vec<(&'a str, usize)> {
        let pair = |x: &'a str| x.split_once('/').map(|(a, b)| (a, b.parse().unwrap())).unwrap();
        self.get(key).split(',').map(pair).collect()
    }

    fn terms(&self, holders: Digest) -> Terms {
        let long = match self.get("form") {
            "AES" => Long::Aes,
            "Keccak" => Long::Keccak,
            #[cfg(feature = "whitened")]
            "whitened" => Long::Whitened,
            other => panic!("no form is named {other}"),
        };
        Terms { n: self.number("N"), f: self.number("f"), holders, long, slots: self.number("slots") }
    }

    /// An empty program of a batch or a run.
    fn script(&self, terms: &Terms) -> Script {
        let (of, folds) = (|key| set(self.get(key), terms.n), self.get("folds") == "yes");
        if self.has("online") {
            let online = of("online");
            let parties = Parties { preparers: online, outsiders: 0, wide: online, narrow: online, folds };
            return Script::new(
                Program::run(terms, online, self.get("fixed") == "yes", folds),
                terms,
                parties,
                true,
            );
        }
        let (preparers, outsiders) = (of("prepare"), of("outside"));
        let parties = Parties { preparers, outsiders, wide: of("wide"), narrow: of("narrow"), folds };
        Script::new(Program::new(terms, parties), terms, parties, false)
    }

    fn family(&self) -> Option<Family> {
        let (n, f, d) = (self.number("N"), self.number("f"), self.number("d"));
        match self.find("members") {
            Some(list) => {
                Family::covering(n, f, d, &list.split(',').map(|x| x.parse().unwrap()).collect::<Vec<_>>())
            }
            None => Family::for_signers(n, f, d, set(self.get("signers"), n)),
        }
    }

    fn origin(&self) -> Origin {
        self.find("dealer").map_or(Origin::Run, |key| Origin::of(key.as_bytes()))
    }
}

fn bytes(text: &str, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    Xof::shake256().with(text.as_bytes()).finish().squeeze(&mut out);
    out
}

fn set(word: &str, n: usize) -> Set {
    match word {
        "all" => (1 << n) - 1,
        "-" => 0,
        _ => word.split(',').map(|j| 1 << j.parse::<u32>().unwrap()).sum(),
    }
}

fn short(b: &[u8]) -> String {
    hex(&vectors::digest(b)[..4])
}

fn listed(x: &[u64]) -> Vec<u8> {
    x.iter().flat_map(|x| x.to_le_bytes()).collect()
}

fn sized<T: AsRef<[u8]>>(list: &[T]) -> String {
    let one = |b: &[u8]| if b.is_empty() { "0".into() } else { format!("{}:{}", b.len(), short(b)) };
    list.iter().map(|b| one(b.as_ref())).collect::<Vec<_>>().join(" ")
}

fn round(sent: &[Vec<u8>], replies: &[Vec<u8>]) -> String {
    if std::env::var("STEPS_BYTES").is_ok() {
        sent.iter().for_each(|x| println!("sent {}", hex(x)));
        replies.iter().for_each(|x| println!("reply {}", hex(x)));
    }
    format!("sent {} replies {}", sized(sent), sized(&[replies.concat()]))
}

fn numbers<T: ToString>(x: impl IntoIterator<Item = T>) -> String {
    x.into_iter().map(|x| x.to_string()).collect::<Vec<_>>().join(",")
}

#[derive(Default)]
struct State {
    keys: HashMap<String, Vec<Keys>>,
    families: HashMap<String, Family>,
    done: Done,
    #[cfg(feature = "sealed")]
    processes: HashMap<String, Vec<Process>>,
}

/// One case: its label, the words of its first line and its calls.
struct Case<'a> {
    v: &'a mut Vectors,
    label: &'a str,
    w: Words<'a>,
    calls: &'a [(String, String)],
}

impl Case<'_> {
    fn put(&mut self, name: &str, value: &str) {
        self.v.text(&format!("{} {name}", self.label), value);
    }

    fn family(&mut self) -> Family {
        let (n, d, family) = (self.w.number("N"), self.w.number("d"), self.w.family().unwrap());
        if family.signers() != 0 {
            let terms = Terms { n, f: d, holders: [1; 64], long: Long::Aes, slots: 1 };
            let keys = keys::deal_on(&terms, &family, &[1; 64], &[1; 64]).unwrap();
            let signed = |u: &Set| {
                let j = u.trailing_ones();
                keys[j as usize].signed()[family.sets().iter().filter(|x| *x < u && *x >> j & 1 == 0).count()]
            };
            self.put("members", &numbers(family.sets()));
            self.put("signed", &numbers(family.sets().iter().map(signed)));
        }
        self.put("digest", &hex(&family.digest()[..16]));
        family
    }

    /// What all set-ups show.
    fn stored(&mut self, keys: &[Keys], on: Option<&Family>) {
        let terms = keys[0].terms;
        self.put("terms", &hex(&terms.encode()[..19]));
        if terms.slots > 1 && on.is_none_or(|x| x.signers() == 0) {
            self.put("covers", &numbers(terms.covers_beside(keys[0].cheaters())));
        }
        self.put("name", &hex(&keys[0].name[..16]));
        self.put("stored", &sized(&keys.iter().map(|k| k.encode()).collect::<Vec<_>>()));
    }

    fn deal(&mut self, s: &State) -> Vec<Keys> {
        let (terms, on) =
            (self.w.terms(self.w.bytes("holders")), self.w.find("family").map(|x| &s.families[x]));
        let (Origin::Dealt(dealer), seed) = (self.w.origin(), self.w.bytes("seed")) else {
            panic!("no dealer")
        };
        let keys = match on {
            Some(family) => keys::deal_on(&terms, family, &dealer, &seed).unwrap(),
            None => keys::deal(&terms, &dealer, &seed).unwrap(),
        };
        let strings: Vec<_> = keys.iter().map(|k| k.sent().unwrap()).collect();
        for (j, string) in strings.iter().enumerate() {
            let taken = match on {
                Some(family) => keys::take_on((&terms, family), j, &dealer, &[], string),
                None => keys::take(&terms, j, &dealer, &[], string),
            };
            assert!(taken.unwrap().encode() == keys[j].encode());
        }
        self.put("origin", &hex(&keys[0].origin().encode()[..17]));
        self.put("strings", &sized(&strings));
        self.put("receipts", &short(&keys.iter().flat_map(|k| *k.receipt().unwrap()).collect::<Vec<_>>()));
        self.stored(&keys, on);
        keys
    }

    fn set_up(&mut self, s: &mut State) -> Vec<Keys> {
        let (w, on) = (&self.w, self.w.find("family").map(|x| &s.families[x]));
        let (terms, mut rounds, mut next): (_, _, Vec<_>);
        if let Some(first) = w.find("beside").map(|x| &s.keys[x]) {
            (terms, rounds) = (first[0].terms, vec![1, 3, 4]);
            next = first.iter().map(|k| Setup::beside(k, on.unwrap(), &w.own("fresh", k.me))).collect();
        } else {
            let kems: Vec<_> = (0..w.number("N")).map(|j| setup::kem_key(&w.own("kem", j))).collect();
            (terms, rounds) = (w.terms(setup::holders(&kems).unwrap()), vec![1, 2, 3, 4]);
            let start = |j| match on {
                Some(family) => Setup::on((&terms, family), j, &kems, &w.own("kem", j), &w.own("fresh", j)),
                #[cfg(feature = "sealed")]
                None if w.has("lasting") => {
                    let hedge = (&w.own("lasting", j), process(&mut s.processes, w, j));
                    Setup::sealed(&terms, j, &kems, &w.own("kem", j), hedge, &w.own("fresh", j))
                }
                None => Setup::new(&terms, j, &kems, &w.own("kem", j), &w.own("fresh", j)),
            };
            next = (0..terms.n).map(start).collect();
        }
        loop {
            let (r, (states, sent)): (_, (Vec<_>, Vec<_>)) =
                (rounds.remove(0), next.into_iter().map(Result::unwrap).unzip());
            let replies = match on {
                Some(family) => setup::relay_on((&terms, family), r, &sent).unwrap(),
                None => setup::relay(&terms, r, &sent).unwrap(),
            };
            self.put(&format!("message {r}"), &round(&sent, &replies));
            let pairs = states.into_iter().zip(&replies);
            if rounds.is_empty() {
                let keys: Vec<_> = pairs.map(|(state, reply)| state.finish(reply).unwrap()).collect();
                self.stored(&keys, on);
                #[cfg(feature = "sealed")]
                if keys[0].sealed() {
                    let load = |k: &Keys| sealed::load(&k.encode(), process(&mut s.processes, &self.w, k.me));
                    return keys.iter().map(load).map(Result::unwrap).collect();
                }
                return keys;
            }
            next = pairs.map(|(state, reply)| state.step(reply)).collect();
        }
    }

    #[cfg(feature = "sealed")]
    fn seal(&mut self, s: &mut State) -> Vec<Keys> {
        let copy = |k: &Keys| Keys::decode(&k.encode()).unwrap();
        let seal = |k: &Keys| {
            sealed::attach(copy(k), &self.w.own("lasting", k.me), process(&mut s.processes, &self.w, k.me))
                .unwrap()
        };
        let keys: Vec<_> = s.keys[self.w.get("of")].iter().map(seal).collect();
        self.stored(&keys, None);
        keys
    }

    /// What one holder gives its signing layer.
    fn holder(&mut self, s: &State) {
        let (w, mut out) = (&self.w, [0; 40]);
        let keys = &s.keys[w.get("on")][w.number("holder")];
        let report = Report::of(keys, &w.bytes("kid"), &w.bytes("tr"), w.letters("profile"), w.origin());
        keys.pair(w.number("other"), w.get("label"), &[w.letters("input")], &mut out);
        let (report, pair) = (sized(&[report.encode()]), hex(&out[..16]));
        self.put("report", &report);
        self.put("pair", &pair);
        #[cfg(feature = "sealed")]
        if keys.sealed() {
            keys.private(&self.w.bytes("rid"), self.w.letters("place"), &mut out).unwrap();
            let own = hex(&keys.own(&self.w.bytes("share")).unwrap()[..16]);
            self.put("own", &own);
            self.put("private", &hex(&out[..16]));
        }
    }

    fn pieces(&mut self, s: &State) {
        let (w, mut blocks, mut spares, mut under) = (&self.w, Vec::new(), Vec::new(), Vec::new());
        let keys = &s.keys[w.get("on")][w.number("holder")];
        #[allow(unused_mut)]
        let mut pieces = Pieces::new(keys, &w.bytes("name"));
        #[cfg(feature = "whitened")]
        if w.has("hashed") {
            pieces = Pieces::hashed(keys, &w.bytes("name"));
        }
        let runs: Vec<(usize, _)> = w.pairs("blocks").iter().map(|x| (x.0.parse().unwrap(), x.1)).collect();
        for at in 0..pieces.sets().len() {
            let mut words = vec![0; runs.iter().map(|x| 2 * x.1).sum()];
            pieces.read(at, &runs, &mut words);
            blocks.push(listed(&words));
            spares.extend(w.get("spares").split(',').map(|x| pieces.spare(at, x.parse().unwrap())));
            let modulo = |(m, x): (u64, _)| pieces.spare_under(at, x, u64::MAX / m * m) % m;
            under.extend(w.pairs("modulo").iter().map(|x| modulo((x.0.parse().unwrap(), x.1))));
        }
        self.put("blocks", &sized(&blocks));
        self.put("spares", &numbers(spares));
        self.put("modulo", &numbers(under));
    }

    fn draw(&mut self, s: &State) {
        let keys = &s.keys[self.w.get("on")];
        let (terms, all) = (keys[0].terms, set("all", keys.len()));
        let parties = Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: true };
        let mut script = Script::new(Program::new(&terms, parties), &terms, parties, false);
        self.calls.iter().for_each(|(names, text)| script.call(names, text));
        let (plan, mut out) = (script.plan(Program::outside).unwrap(), [Vec::new(), Vec::new()]);
        let drawn: Vec<_> = keys.iter().map(|k| draw::outside(k, &plan, &self.w.bytes("name"))).collect();
        for (name, h) in script.order.iter().map(|x| (x, script.wire(x))) {
            let read = |d: &draw::Outside| match h.ring {
                Ring::K => [of_k(d.k(h.wire)), of_k(d.known_k(h.wire))],
                Ring::F => [of_f(d.f(h.wire)), of_f(d.known_f(h.wire))],
                Ring::Z(n) => [by_lanes(d.p(h.wire), terms.small().m, n), Vec::new()],
                _ => [d.p(h.wire).to_vec(), d.known_p(h.wire).to_vec()],
            };
            for kind in 0..2 {
                let x: Vec<_> = drawn.iter().flat_map(|d| read(d)[kind].clone()).collect();
                out[kind].extend((!x.is_empty()).then(|| format!("{name}:{}", short(&listed(&x)))));
            }
        }
        self.put("drawn", &format!("points {} known {}", out[0].join(" "), out[1].join(" ")));
    }

    /// The callers' acts after a reply, and the line on what stands.
    fn after(&mut self, script: &Script, runs: &mut [(usize, Run)], seen: &mut Vec<String>, done: &Done) {
        runs.iter_mut().for_each(|(j, run)| script.before(run, *j, done));
        let (r, line) = (runs[0].1.done(), script.stands(runs, seen));
        if !line.is_empty() {
            self.put(&format!("after {r}"), &line);
        }
    }

    fn batch(&mut self, s: &mut State) {
        let (keys, w) = (s.keys.get_mut(self.w.get("on")).unwrap(), &self.w);
        let mut script = w.script(&keys[0].terms);
        self.calls.iter().for_each(|(names, text)| script.call(names, text));
        let (plan, kid, held) = (script.plan(Program::finish).unwrap(), w.bytes("kid"), w.letters("held"));
        let Parties { preparers, outsiders, .. } = plan.parties();
        let salt = |j: usize| {
            #[cfg(feature = "sealed")]
            if keys[j].sealed() {
                return Salt::sealed(&mut keys[j], &kid, &w.own("share", j), &w.own("salts", j)).unwrap();
            }
            Salt::draw(&keys[j], &kid, &w.own("salts", j))
        };
        let salts: Vec<_> = plan.targets().into_iter().map(salt).collect();
        let (setup, body, listed) = (keys[0].name, w.letters("body").to_vec(), salts.iter().map(Salt::bytes));
        let request = Request { kid, setup, preparers, outsiders, body, salts: listed.collect() };
        let (rid, mut seen) = (request.name(held), Vec::new());
        let names = format!("{} rid {}", sized(&[request.encode()]), hex(&rid[..16]));
        let start = |(j, salt): (usize, _)| Run::start(&keys[j], salt, &request, held, plan.clone()).unwrap();
        let (runs, mut sent): (Vec<_>, Vec<_>) = plan.targets().into_iter().zip(salts).map(start).unzip();
        let mut runs: Vec<_> = plan.targets().into_iter().zip(runs).collect();
        let mut relay = Relay::new(plan.clone(), &rid);
        let mut replies = relay.round(&sent).unwrap();
        self.put("request", &names);
        self.put("join", &round(&sent, &replies));
        for r in 1..plan.rounds() + 2 {
            runs.iter_mut().zip(&replies).for_each(|((j, run), b)| run.take(&keys[*j], b).unwrap());
            self.after(&script, &mut runs, &mut seen, &s.done);
            sent = runs.iter_mut().map(|(j, run)| run.send(&keys[*j]).unwrap()).collect();
            replies = relay.round(&sent).unwrap();
            if r <= plan.rounds() {
                let line = format!("g {} {}", hex(&relay.digest()[..8]), round(&sent, &replies));
                self.put(&format!("round {r}"), &line);
            }
        }
        let end = |((_, run), b): (&mut (usize, Run), &Vec<u8>)| match run.finish(b) {
            Ok(g) if g == relay.digest() => "pass".into(),
            other => format!("{:?}", other.unwrap_err()),
        };
        let ends: Vec<String> = runs.iter_mut().zip(&replies).map(end).collect();
        self.put("verdict", &format!("{} ends {}", round(&sent, &replies), ends.join(" ")));
        let key = name::key_name(&relay.digest());
        self.put("last", &format!("{} key {}", hex(&relay.digest()[..16]), hex(&key[..8])));
        s.done.insert(self.label.into(), (script, runs, rid));
    }

    /// Whether the first target starts on a program, and follows it as it grows.
    fn starts(&self, keys: &mut [Keys], text: &str) -> Result<(), Abort> {
        let (mut script, mut relay, mut sent) = (self.w.script(&keys[0].terms), None, 0);
        for call in text.split(" ; ").chain(self.w.has("online").then_some("grow after 0")) {
            let (names, call) = call.split_once(" = ").unwrap_or(("", call));
            let Some(until) = call.strip_prefix("grow after ") else {
                script.call(&format!("call {names}"), call);
                continue;
            };
            let (plan, names) = (script.program.grow()?, [[1; 64], [2; 64]]);
            Run::open(&keys[plan.targets()[0]], &[3; 64], &names, plan.clone())?;
            let relay = relay.get_or_insert_with(|| Relay::open(plan.clone(), &[3; 64]));
            relay.grow(plan.clone())?;
            while sent < until.parse().unwrap() {
                sent += 1;
                relay.round(
                    &plan.targets().iter().map(|&j| vec![0; plan.sent(sent, j)]).collect::<Vec<_>>(),
                )?;
            }
        }
        if relay.is_some() {
            return Ok(());
        }
        let plan = script.plan(Program::finish)?;
        let (own, Parties { preparers, outsiders, .. }) = (&mut keys[plan.targets()[0]], plan.parties());
        #[allow(unused_mut)]
        let mut salt = Salt::draw(own, &[1; 64], &[2; 64]);
        #[cfg(feature = "sealed")]
        if own.sealed() {
            salt = Salt::sealed(own, &[1; 64], &[1; 64], &[2; 64])?;
        }
        let salts = vec![salt.bytes(); plan.targets().len()];
        let request =
            Request { kid: [1; 64], setup: own.name, preparers, outsiders, body: Vec::new(), salts };
        Run::start(own, salt, &request, b"", plan).map(drop)
    }

    fn programs(&mut self, s: &mut State) {
        let keys = s.keys.get_mut(self.w.get("on")).unwrap();
        let end = |x: Result<(), Abort>| x.map_or_else(|why| format!("{why:?}"), |_| "starts".into());
        let ends: Vec<_> = self.calls.iter().map(|x| end(self.starts(keys, &x.1))).collect();
        self.put("ends", &ends.join(" "));
    }

    fn terms(&mut self, s: &State) {
        let serves = |w: Words| match (w.has("d"), w.find("family")) {
            (true, _) => w.family().is_some(),
            (_, Some(family)) => s.families[family].fits(&w.terms([1; 64])),
            _ => w.terms([1; 64]).valid(),
        };
        let end = |x: &(String, String)| if serves(Words::of(&x.1)) { "serves" } else { "Order" };
        self.put("ends", &self.calls.iter().map(end).collect::<Vec<_>>().join(" "));
    }

    fn run(&mut self, s: &State) {
        let (keys, w, calls) = (&s.keys[self.w.get("on")], &self.w, self.calls);
        let (mut script, g) = (w.script(&keys[0].terms), name::run(w.letters("request")));
        let online = set(w.get("online"), keys.len());
        let names: Vec<_> =
            w.pairs("attempts").iter().map(|x| name::item(&s.done[x.0].2, x.1 as u16)).collect();
        let mut stages = calls.split_inclusive(|x| x.1.starts_with("grow")).peekable();
        let mut grow = |script: &mut Script| {
            let (stage, mut next) = (stages.next().unwrap(), usize::MAX);
            for (names, text) in stage {
                match text.strip_prefix("grow after ") {
                    Some(r) => next = r.parse().unwrap(),
                    None => script.call(names, text),
                }
            }
            (script.program.grow().expect("a plan"), next)
        };
        let (mut plan, mut next) = grow(&mut script);
        let open = |j: usize| (j, Run::open(&keys[j], &g, &names, plan.clone()).unwrap());
        let (mut runs, mut seen): (Vec<_>, _) = (members(online).into_iter().map(open).collect(), Vec::new());
        let mut relay = Relay::open(plan.clone(), &g);
        let items: Vec<_> = names.iter().map(|x| hex(&x[..8])).collect();
        self.put("names", &format!("{} items {}", hex(&g[..16]), items.join(" ")));
        for r in 1.. {
            if next == r - 1 {
                (plan, next) = grow(&mut script);
                relay.grow(plan.clone()).unwrap();
                runs.iter_mut().for_each(|(j, run)| run.grow(&keys[*j], plan.clone()).unwrap());
            }
            self.after(&script, &mut runs, &mut seen, &s.done);
            if r > plan.rounds() {
                break;
            }
            let sent: Vec<_> = runs.iter_mut().map(|(j, run)| run.send(&keys[*j]).unwrap()).collect();
            let replies = relay.round(&sent).unwrap();
            self.put(
                &format!("round {r}"),
                &format!("g {} {}", hex(&relay.digest()[..8]), round(&sent, &replies)),
            );
            runs.iter_mut().zip(&replies).for_each(|((j, run), b)| run.take(&keys[*j], b).unwrap());
        }
        self.put("last", &format!("{} verdicts {}", hex(&relay.digest()[..16]), numbers(&script.verdicts)));
    }
}

/// The process of holder j under a build.
#[cfg(feature = "sealed")]
fn process<'a>(all: &'a mut HashMap<String, Vec<Process>>, w: &Words, j: usize) -> &'a mut Process {
    let new = || (0..keys::MOST).map(|_| Process::new(&w.bytes("build"))).collect();
    &mut all.entry(w.get("build").into()).or_insert_with(new)[j]
}

/// Runs all cases of a file, and holds their outputs against it.
pub fn judge(path: &str) {
    let text = std::fs::read_to_string(path).unwrap();
    let head: Vec<_> = text.lines().filter_map(|x| x.strip_prefix("# ")).collect();
    let (mut v, mut s) = (Vectors::open(path, &head.join("\n")), State::default());
    let mut lines = vectors::read(path);
    lines.retain(|x| x.0.starts_with(char::is_lowercase));
    for lines in lines.chunk_by(|_, next| next.0.split(' ').next() == Some("call")) {
        lines.iter().for_each(|(name, text)| v.text(name, text));
        let (kind, label) = lines[0].0.split_once(' ').unwrap();
        println!("{kind} {label}");
        let mut case = Case { v: &mut v, label, w: Words::of(&lines[0].1), calls: &lines[1..] };
        let keys = match kind {
            "deal" => case.deal(&s),
            "set-up" => case.set_up(&mut s),
            #[cfg(feature = "sealed")]
            "seal" => case.seal(&mut s),
            _ => Vec::new(),
        };
        match kind {
            "family" => drop(s.families.insert(label.into(), case.family())),
            "holder" => case.holder(&s),
            "pieces" => case.pieces(&s),
            "draw" => case.draw(&s),
            "batch" => case.batch(&mut s),
            "run" => case.run(&s),
            "programs" => case.programs(&mut s),
            "terms" => case.terms(&s),
            "about" => {}
            _ => assert!(!keys.is_empty() && s.keys.insert(label.into(), keys).is_none(), "{kind} {label}"),
        }
    }
    v.finish();
}
