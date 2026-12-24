//! A reader for the files vectors/steps*.txt, which hold their own inputs. The head of steps.txt tells their form.
mod calls;

use calls::{Done, Script};
use harness::{Vectors, hex, vectors};
use large_engine::base::Data;
use large_engine::keys::{Keys, Request, Salt};
use large_engine::list::{self, Part};
use large_engine::points::{IN, OUT, Terms};
use large_engine::program::Plan;
use large_engine::relay::Relay;
use large_engine::run::Run;
use large_engine::{Abort, groups, setup};
use mldsa::keccak::{Stream, Xof};
use std::collections::HashMap;

fn stream(word: &str) -> Stream {
    Xof::shake256().with(word.as_bytes()).finish()
}

fn short(b: &[u8]) -> String {
    hex(&vectors::digest(b)[..4])
}

fn sized<T: AsRef<[u8]>>(list: &[T]) -> String {
    let one = |b: &[u8]| if b.is_empty() { "0".into() } else { format!("{}:{}", b.len(), short(b)) };
    list.iter().map(|b| one(b.as_ref())).collect::<Vec<_>>().join(" ")
}

fn points(x: &[&Data]) -> Vec<u8> {
    let mut out = Vec::new();
    x.iter().for_each(|x| list::put(x, &mut out));
    out
}

fn ends<T>(all: &[Result<T, Abort>]) -> String {
    let one = |x: &Result<T, Abort>| x.as_ref().err().map_or("pass".into(), |e| format!("{e:?}"));
    all.iter().map(one).collect::<Vec<String>>().join(" ")
}

/// One case: its label, the words of its first line and its calls.
struct Case<'a> {
    v: &'a mut Vectors,
    label: &'a str,
    w: Vec<&'a str>,
    calls: &'a [(String, String)],
}

impl<'a> Case<'a> {
    fn put(&mut self, name: &str, value: &str) {
        self.v.text(&format!("{} {name}", self.label), value);
    }

    fn find(&self, key: &str) -> Option<&'a str> {
        self.w.iter().position(|x| *x == key).map(|i| self.w[i + 1])
    }

    fn get(&self, key: &str) -> &'a str {
        self.find(key).unwrap_or_else(|| panic!("no word {key}"))
    }

    fn numbers(&self, key: &str) -> Vec<usize> {
        self.find(key).map_or(vec![], |x| x.split([',', '/']).map(|x| x.parse().unwrap()).collect())
    }

    /// The bytes of the word after a key, at the holder with this number if one is named.
    fn bytes<const N: usize>(&self, key: &str, j: Option<usize>) -> [u8; N] {
        let (word, mut out) = (self.get(key), [0; N]);
        if word != "zeros" {
            stream(&j.map_or(word.into(), |j| format!("{word}/{j}"))).squeeze(&mut out);
        }
        out
    }

    fn terms(&self) -> Terms {
        let [n, f, slots] = self.numbers("terms")[..] else { panic!("no terms") };
        let whole = Terms::new(n, f, slots);
        self.find("members")
            .map_or(whole, |_| whole.among(&self.numbers("members"), self.numbers("slots")[0]))
    }

    /// Changes one byte of a message or reply of round r, or appends one.
    fn bend(&self, key: &str, r: usize, all: &mut [Vec<u8>]) {
        if let [at, j, i, by] = self.numbers(key)[..]
            && at == r
        {
            if i < all[j].len() { all[j][i] ^= by as u8 } else { all[j].push(by as u8) }
        }
    }

    /// Shows a round. False if the coordinator refused.
    fn round(&mut self, r: usize, g: &str, sent: &[Vec<u8>], replies: &Result<Vec<Vec<u8>>, Abort>) -> bool {
        if std::env::var_os("STEPS_BYTES").is_some() {
            let show = |what, (j, x): (usize, &Vec<u8>)| println!("{} {r} {what} {j} {}", self.label, hex(x));
            sent.iter().enumerate().for_each(|x| show("sent", x));
            replies.iter().flatten().enumerate().for_each(|x| show("reply", x));
        }
        let back = replies.as_ref().map_or_else(|e| format!("{e:?}"), |x| sized(&[x.concat()]));
        self.put(&format!("round {r}"), &format!("{g}sent {} replies {back}", sized(&[sent.concat()])));
        replies.is_ok()
    }

    /// The values, or the ends of all holders if one refused.
    fn all<T>(&mut self, r: usize, x: Vec<Result<T, Abort>>) -> Option<Vec<T>> {
        if x.iter().any(Result::is_err) {
            self.put(&format!("ends {r}"), &ends(&x));
        }
        x.into_iter().collect::<Result<_, _>>().ok()
    }

    /// The three rounds of a set-up.
    fn set_up<S>(
        &mut self,
        first: Vec<Result<(S, Vec<u8>), Abort>>,
        relay: impl Fn(usize, &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort>,
        step: impl Fn(S, &[u8]) -> Result<(S, Vec<u8>), Abort>,
        finish: impl Fn(S, &[u8]) -> Result<Keys, Abort>,
    ) -> Option<Vec<Keys>> {
        let mut next = first;
        for r in 1.. {
            let (states, mut sent): (Vec<_>, Vec<_>) = self.all(r - 1, next)?.into_iter().unzip();
            self.bend("alter", r, &mut sent);
            let replies = relay(r, &sent);
            self.round(r, "", &sent, &replies).then_some(())?;
            let mut replies = replies.unwrap();
            self.bend("bend", r, &mut replies);
            if r == 3 {
                let keys =
                    self.all(r, states.into_iter().zip(&replies).map(|(s, b)| finish(s, b)).collect())?;
                let stored: Vec<_> = keys.iter().map(Keys::encode).collect();
                assert!(stored.iter().all(|b| Keys::decode(b).unwrap().encode() == *b));
                self.put("name", &hex(&keys[0].name()[..16]));
                self.put("stored", &sized(&stored));
                return Some(keys);
            }
            next = states.into_iter().zip(&replies).map(|(s, b)| step(s, b)).collect();
        }
        None
    }

    fn pairs(&mut self) -> Option<Vec<Keys>> {
        let t = self.terms();
        let seed = |j| self.bytes("kem", Some(if self.numbers("twin") == [j] { 0 } else { j }));
        let (seeds, spoiled): (Vec<_>, _) = ((0..t.n).map(seed).collect(), self.numbers("spoil"));
        let mut kems: Vec<_> = seeds.iter().map(setup::kem_key).collect();
        spoiled.iter().for_each(|j| kems[*j][..2].fill(255));
        self.put("holders", &hex(&setup::holders(&kems).unwrap()[..16]));
        let new = |j| setup::Setup::new(&t, j, &kems, &seeds[j], &self.bytes("fresh", Some(j)));
        let first = (0..t.n).map(new).collect();
        self.set_up(first, |r, m| setup::relay(&t, r, m), setup::Setup::step, setup::Setup::finish)
    }

    fn groups(&mut self, on: &[Keys]) -> Option<Vec<Keys>> {
        let (t, new) = (on[0].terms(), |k: &Keys| groups::Setup::new(k, &self.bytes("fresh", Some(k.me()))));
        let first = on.iter().map(new).collect();
        self.set_up(first, |r, m| groups::relay(&t, r, m), groups::Setup::step, groups::Setup::finish)
    }

    fn part(&mut self, on: &[Keys]) -> Option<Vec<Keys>> {
        let t = on[0].terms().among(&self.numbers("members"), self.numbers("slots")[0]);
        let keys: Vec<_> = on.iter().map(|k| k.among(&t).ok_or(Abort::Order)).collect();
        self.put("takes", &ends(&keys));
        t.valid().then(|| self.put("terms", &hex(&t.encode())))?;
        Some(keys.into_iter().flatten().collect())
    }

    fn table(&self) {
        let table = if self.label == "in" { IN } else { OUT };
        assert!(self.w.iter().map(|x| u64::from_str_radix(x, 16).unwrap()).eq(table.concat()));
    }

    fn layer(&mut self, on: &[Keys]) {
        let keys: Vec<_> = on.iter().map(|k| k.layer(&self.bytes("kid", None)).concat()).collect();
        self.put("keys", &sized(&keys));
    }

    fn list(&mut self, on: &[Keys]) -> Option<()> {
        let (t, name) = (on[0].terms(), self.bytes("name", None));
        let part = |x: &str| match x.split('/').collect::<Vec<_>>()[..] {
            [ring, count, degree] => Part {
                ring: calls::ring(ring),
                count: count.parse().unwrap(),
                degree: degree.parse().unwrap(),
            },
            _ => panic!("no part"),
        };
        let parts: Vec<_> = self.get("parts").split(',').map(part).collect();
        let mut own = vec![Vec::new(); t.n];
        for (i, p) in parts.iter().enumerate() {
            let (word, more) = (format!("{}/{i}", self.get("points")), self.numbers("above").len());
            let all = calls::listed(&t, p.ring, &word, p.count, p.degree + more);
            own.iter_mut().zip(all).for_each(|(x, y)| x.push(y));
        }
        let mut sent: Vec<_> = on.iter().map(|k| list::send(k, &name, &own[k.me()], 0)).collect();
        self.bend("alter", 1, &mut sent);
        let out = list::relay(&t, &parts, &sent);
        self.round(1, "", &sent, &out.as_ref().map(|x| x.0.clone()).map_err(|e| *e)).then_some(())?;
        let (mut replies, slots) = out.unwrap();
        self.put("slots", &sized(&slots.iter().map(|x| points(&[x])).collect::<Vec<_>>()));
        self.bend("bend", 1, &mut replies);
        let take = |k: &Keys| list::take(k, &name, (&parts, &own[k.me()]), &replies[k.me()], 0);
        self.put("ends 1", &ends(&on.iter().map(take).collect::<Vec<_>>()));
        Some(())
    }

    /// The plan, with names and inputs.
    fn plan(&mut self, t: &Terms, done: Option<&Done>) -> Option<(Plan, Script)> {
        let mut script = Script::new(t);
        if self.w.contains(&"on-groups") {
            script.program.on_groups();
        }
        if self.w.contains(&"by-values") {
            script.program.by_values();
        }
        for (name, text) in self.calls {
            if !script.refused {
                script.call(name.strip_prefix("call ").unwrap(), text, done);
            }
        }
        let program = std::mem::replace(&mut script.program, large_engine::program::Program::new(t));
        let plan = program.finish().ok().filter(|_| !script.refused);
        let shown = |p: &Plan| format!("{} rounds {}", hex(&p.digest()[..16]), p.rounds());
        self.put("plan", &plan.as_ref().map_or("Order".into(), shown));
        Some((plan?, script))
    }

    fn batch(&mut self, on: &[Keys], done: &mut Done) -> Option<()> {
        let t = on[0].terms();
        let (plan, mut script) = self.plan(&t, Some(done))?;
        let (kid, number) = (self.bytes("kid", None), |k: &Keys| Some(t.number(k.me())));
        let salts: Vec<_> = on.iter().map(|k| Salt::draw(k, &kid, &self.bytes("salts", number(k)))).collect();
        let (body, all) = (self.get("body").as_bytes().to_vec(), salts.iter().map(Salt::bytes).collect());
        let request = Request { kid, setup: on[0].name(), body, salts: all };
        self.put(
            "request",
            &format!("{} rid {}", sized(&[request.encode()]), hex(&request.name(&plan)[..16])),
        );
        let mut asked = vec![request.encode(); t.n];
        self.bend("bend", 0, &mut asked);
        let start = |((k, salt), x): ((&Keys, Salt), _)| {
            let request = Request::decode(&asked[k.me()], t.n)?;
            Run::start(k, plan.clone(), &request, salt, x, &self.bytes("own", number(k)))
        };
        let started = on.iter().zip(salts).zip(script.inputs.drain(..)).map(start).collect();
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = self.all(0, started)?.into_iter().unzip();
        let mut relay = Relay::new(plan.clone(), &request).unwrap();
        for r in 1..=plan.rounds() {
            self.bend("alter", r, &mut sent);
            let replies = relay.round(&sent);
            let g = replies.as_ref().map_or(String::new(), |_| format!("g {} ", hex(&relay.digest()[..4])));
            self.round(r, &g, &sent, &replies).then_some(())?;
            let mut replies = replies.unwrap();
            self.bend("bend", r, &mut replies);
            let step = |(k, run): (&Keys, &mut Run)| {
                let with = &on[k.me() + (self.numbers("swap") == [r, k.me()]) as usize];
                run.step(with, &replies[k.me()], &self.bytes("notes", number(k)))
            };
            let next = on.iter().zip(&mut runs).map(step).collect();
            sent = self.all(r, next)?.into_iter().flatten().collect();
        }
        self.put("last", &hex(&runs[0].digest().unwrap()[..16]));
        if self.w.contains(&"numbers") {
            let read = (0..script.foreign.len()).filter(|i| runs[0].output(script.foreign[*i]).is_ok());
            self.put("numbers", &read.map(|i| i.to_string()).collect::<Vec<_>>().join(","));
        }
        let mut shown = Vec::new();
        for (name, w) in &script.wires {
            let all = points(&runs.iter().map(|run| run.output(*w).unwrap()).collect::<Vec<_>>());
            if std::env::var_os("STEPS_BYTES").is_some() {
                println!("{} points {name} {}", self.label, hex(&all));
            }
            shown.push(format!("{name}:{}", short(&all)));
        }
        self.put("points", &shown.join(" "));
        let runs = runs.into_iter().enumerate().map(|(j, run)| (t.number(j), run)).collect();
        done.insert(self.label.into(), (script.wires, runs));
        Some(())
    }
}

/// Runs all cases of a file, and holds their outputs against it.
pub fn judge(path: &str) {
    let text = std::fs::read_to_string(path).unwrap();
    let head: Vec<_> = text.lines().filter_map(|x| x.strip_prefix("# ")).collect();
    let (mut v, mut keys, mut done) =
        (Vectors::open(path, &head.join("\n")), HashMap::<&str, Vec<Keys>>::new(), Done::new());
    let mut lines = vectors::read(path);
    lines.retain(|x| x.0.starts_with(char::is_lowercase));
    for lines in lines.chunk_by(|_, next| next.0.split(' ').next() == Some("call")) {
        lines.iter().for_each(|(name, text)| v.text(name, text));
        let (kind, label) = lines[0].0.split_once(' ').unwrap();
        println!("{kind} {label}");
        let mut case = Case { v: &mut v, label, w: lines[0].1.split(' ').collect(), calls: &lines[1..] };
        let on = case.find("on").filter(|_| kind != "about").map_or(&[][..], |x| &keys[x]);
        let made = match kind {
            "set-up" => case.pairs(),
            "groups" => case.groups(on),
            "part" => case.part(on),
            "table" => (case.table(), None).1,
            "layer" => (case.layer(on), None).1,
            "list" => (case.list(on), None).1,
            "program" => (case.plan(&case.terms(), None), None).1,
            "batch" => (case.batch(on, &mut done), None).1,
            _ => None,
        };
        keys.extend(made.map(|x| (label, x)));
    }
    v.finish();
}
