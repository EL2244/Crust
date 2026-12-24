//! The calls of a program, and what the parties enter, give and hand in.
use super::{Done, Words, bytes, listed, short};
use mldsa::{Q, ring};
use seed_engine::fq::{self, F};
use seed_engine::k::{self, K};
use seed_engine::keys::Terms;
use seed_engine::program::{
    Cut, Dot, Early, Factors, Family, Form, Parties, Picks, Place, Plan, Program, Public, Ring, SUMS, Tie,
    View, Wire,
};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp, gr, large, lifts, prime, roots};
use std::collections::HashMap;

/// What a name of the program stands for.
#[derive(Clone, Copy)]
pub enum Named {
    Wire(Held),
    Public(Public, Ring, usize),
    Tie(Tie),
    Factors(Factors),
    Dot(Dot),
    Picks(Picks),
    Early(Early),
}

/// A wire, with its ring, lanes and slot.
#[derive(Clone, Copy)]
pub struct Held {
    pub wire: Wire,
    pub ring: Ring,
    pub count: usize,
    slot: usize,
    kept: bool,
    small: bool,
    pub source: bool,
    loose: Option<Place>,
}

/// What a party does after the reply of a round.
enum Act {
    Give(Held, Set),
    Public(Public, usize),
    Picks(Picks, usize),
    Enter(Held, Set),
    Hand(Place, usize, Set, Option<Held>, Option<[usize; 3]>),
    Note(Place, usize, usize),
    Loose(Place, Held, Set),
    Factors(Factors, usize),
}

pub struct Script {
    pub program: Program,
    terms: Terms,
    parties: Parties,
    slot: usize,
    follows: bool,
    parts: bool,
    pub order: Vec<String>,
    names: HashMap<String, Named>,
    acts: Vec<(usize, Act, String)>,
    pub verdicts: Vec<usize>,
}

fn ring_of(word: &str) -> Ring {
    match word {
        "bits" => Ring::Bit,
        "q" => Ring::Residue,
        "K" => Ring::K,
        "F" => Ring::F,
        "PS" => Ring::P,
        "PF" => Ring::Large,
        "p" => Ring::Short,
        "p^26" => Ring::P26,
        _ => Ring::Z(word.strip_prefix("2^").unwrap().parse().unwrap()),
    }
}

/// The modulus of the coordinates of a point, or 0 where they add as bits or wrap.
fn modulus(ring: Ring) -> u64 {
    match ring {
        Ring::Residue | Ring::F => Q as u64,
        Ring::Short | Ring::P26 => fp::MOD as u64,
        Ring::P => prime::P,
        Ring::Large => large::P,
        _ => 0,
    }
}

fn lanes(words: &[u64], count: usize) -> Vec<u64> {
    (0..if words.is_empty() { 0 } else { count }).map(|i| words[i / 64] >> (i % 64) & 1).collect()
}

fn words(values: &[u64], bit: usize) -> Vec<u64> {
    let mut out = vec![0; values.len().div_ceil(64)];
    (0..values.len()).for_each(|i| out[i / 64] |= (values[i] >> bit & 1) << (i % 64));
    out
}

fn wider(x: &[u32]) -> Vec<u64> {
    x.iter().map(|&x| x as u64).collect()
}

fn narrower(x: &[u64]) -> Vec<u32> {
    x.iter().map(|&x| x as u32).collect()
}

/// From m planes to lanes of m coordinates, cut to some bits.
pub fn by_lanes(planes: &[u64], m: usize, bits: usize) -> Vec<u64> {
    let count = planes.len() / m;
    (0..planes.len()).map(|i| planes[i % m * count + i / m] & gr::mask(bits)).collect()
}

pub fn of_k(x: &[K]) -> Vec<u64> {
    x.iter().flat_map(|x| x.0).collect()
}

pub fn of_f(x: &[F]) -> Vec<u64> {
    x.iter().flat_map(|x| wider(&x.0)).collect()
}

/// The points of a wire, lane by lane.
pub fn points(run: &Run, h: Held) -> Vec<u64> {
    let m = run.plan().terms().small().m;
    match h.ring {
        Ring::Bit => {
            let planes: Vec<_> =
                run.bits(h.wire).chunks(h.count.div_ceil(64)).map(|p| lanes(p, h.count)).collect();
            (0..h.count).map(|i| (0..m).map(|c| planes[c][i] << c).sum()).collect()
        }
        Ring::Residue | Ring::Short => wider(run.residues(h.wire)),
        Ring::K => of_k(run.k(h.wire)),
        Ring::F => of_f(run.f(h.wire)),
        Ring::P26 => run.p(h.wire).iter().flat_map(|x| wider(&x.0)).collect(),
        Ring::Z(n) => by_lanes(run.wide(h.wire), m, if h.small { n } else { run.plan().held(n) }),
        _ => run.wide(h.wire).to_vec(),
    }
}

/// The values of a wire that this party knows, or nothing.
fn known(run: &Run, h: Held) -> Vec<u64> {
    match h.ring {
        Ring::Bit => lanes(run.known_bits(h.wire), h.count),
        Ring::Residue | Ring::Short => wider(run.known_residues(h.wire)),
        Ring::K => of_k(run.known_k(h.wire)),
        Ring::F => of_f(run.known_f(h.wire)),
        _ => Vec::new(),
    }
}

fn shown(run: &Run, p: Public, ring: Ring, count: usize) -> Vec<u64> {
    match ring {
        Ring::Bit => lanes(run.public_bits(p), count),
        Ring::Residue | Ring::Short => wider(run.public_residues(p)),
        _ => run.public_wide(p).to_vec(),
    }
}

/// The words between the brackets of name(...).
fn inside<'a>(atom: &'a str, name: &str) -> Option<Vec<&'a str>> {
    Some(atom.strip_prefix(name)?.strip_prefix('(')?.strip_suffix(')')?.split(',').collect())
}

impl Script {
    pub fn new(program: Program, terms: &Terms, parties: Parties, run: bool) -> Script {
        let (order, names, acts, verdicts) = Default::default();
        let (terms, slot, follows, parts) = (*terms, 0, run, false);
        Script { program, terms, parties, slot, follows, parts, order, names, acts, verdicts }
    }

    pub fn wire(&self, name: &str) -> Held {
        if let Some(Named::Wire(h)) = self.names.get(name) { *h } else { panic!("no wire is named {name}") }
    }

    fn public(&self, name: &str) -> Public {
        if let Some(Named::Public(p, ..)) = self.names.get(name) {
            *p
        } else {
            panic!("{name} is not public")
        }
    }

    fn dot(&self, name: &str) -> Dot {
        if let Some(Named::Dot(d)) = self.names.get(name) { *d } else { panic!("no dot is named {name}") }
    }

    fn wires(&self, list: &str) -> Vec<Wire> {
        list.split(',').map(|name| self.wire(name).wire).collect()
    }

    fn set(&self, word: &str) -> Set {
        match word {
            "preparers" => self.parties.preparers,
            "wide" => self.parties.wide,
            "narrow" => self.parties.narrow,
            _ => super::set(word, self.terms.n),
        }
    }

    /// A new wire. The slot serves the weights in what a sender hands in.
    fn held(&self, wire: Wire, ring: Ring) -> Held {
        let first = matches!(ring, Ring::Residue | Ring::F) && !self.follows;
        let (count, slot) = (self.program.count(wire), if first { 0 } else { self.slot });
        Held { wire, ring, count, slot, kept: false, small: false, source: false, loose: None }
    }

    fn form(&self, text: &str) -> (Form, Held) {
        let (mut form, mut first) = (Form::default(), None);
        for term in text.split('+') {
            if let Some(star) = inside(term, "star") {
                form.star = Some((self.wire(star[0]).wire, self.wire(star[1]).wire));
            } else if let Some((a, b)) = term.split_once('*') {
                form.products.push((self.wire(a).wire, self.wire(b).wire));
                first = Some(self.wire(a));
            } else {
                assert!(form.linear.replace(self.wire(term).wire).is_none());
                first = Some(self.wire(term));
            }
        }
        (form, first.unwrap())
    }

    fn side(&self, w: &Words, key: &str) -> View {
        let [start, row, step] = [2, 3, 4].map(|i| w.past(key, i).parse().unwrap());
        View { wire: self.wire(w.get(key)).wire, start, row, step }
    }

    /// A sum of bits, by the call of the engine that fits its terms.
    fn add(&mut self, text: &str) -> Wire {
        let (mut parts, mut flips, mut one) = (Vec::new(), Vec::new(), false);
        for term in text.split('+') {
            match (term.split_once('*'), self.names.get(term)) {
                (Some((u, a)), _) => parts.push(self.program.and(self.wire(a).wire, self.public(u))),
                (_, Some(Named::Wire(h))) => parts.push(h.wire),
                (_, Some(_)) => flips.push(self.public(term)),
                _ => one = term == "1",
            }
        }
        let sum = match (parts.len(), one) {
            (1, false) => parts[0],
            (1, true) => self.program.not(parts[0]),
            (2, false) => self.program.xor(parts[0], parts[1]),
            _ => self.program.sum_of(&parts, one),
        };
        flips.into_iter().fold(sum, |sum, u| self.program.flip(sum, u))
    }

    /// Makes one call, and names what it gives.
    pub fn call(&mut self, names: &str, text: &str) {
        let (head, rule) = text.split_once(" : ").unwrap_or((text, ""));
        let w = Words::of(head);
        let (after, round) = (w.number_or("after", 0), w.number_or("round", 0));
        let by = w.find("by").filter(|_| !matches!(w.0[0], "pick" | "numbers")).map_or(0, |x| self.set(x));
        let count = || w.0.iter().skip(1).find_map(|x| x.parse::<usize>().ok()).unwrap();
        let (mut out, mut act) = (Vec::new(), None);
        let wire = |s: &Script, w: Wire, ring: Ring| Named::Wire(s.held(w, ring));
        match (w.0[0], w.0.get(1).copied().unwrap_or("")) {
            ("source", ring) if w.has("second") => {
                let (up, rings) = (ring != "PS", [Ring::Z(17), Ring::P, Ring::Z(41)]);
                let (a, b) =
                    if up { self.program.source_up(count()) } else { self.program.source_down(count()) };
                out = vec![wire(self, a, rings[!up as usize]), wire(self, b, rings[1 + !up as usize])];
            }
            ("source", ring) => {
                let family = match w.0[3] {
                    "all" => Family::All,
                    "known" => Family::Known(w.number("known"), self.set(w.find("within").unwrap_or("-"))),
                    _ => Family::One(self.set(w.get("one"))),
                };
                let a = self.program.source(family, ring_of(ring), count());
                out.push(Named::Wire(Held { source: true, ..self.held(a, ring_of(ring)) }));
            }
            ("paired", _) => {
                let (a, b) = self.program.paired(count());
                let (a, b) = (self.held(a, Ring::Residue), self.held(b, Ring::Residue));
                out = vec![Named::Wire(Held { slot: 0, ..a }), Named::Wire(Held { slot: self.slot, ..b })];
            }
            ("in", "all") => {
                let all = self.program.source_in_all_slots(count()).into_iter().enumerate();
                out = all.map(|(slot, a)| Named::Wire(Held { slot, ..self.held(a, Ring::K) })).collect();
            }
            ("small", _) => {
                let (a, b, all) = self.program.source_small(count());
                out = vec![wire(self, a, Ring::P), wire(self, b, Ring::Residue)];
                out.extend(
                    all.into_iter().map(|c| Named::Wire(Held { small: true, ..self.held(c, Ring::Z(17)) })),
                );
            }
            ("given", "public") => {
                let p = self.program.given_public(count(), after);
                act = Some((after, Act::Public(p, count())));
                out.push(Named::Public(p, Ring::Bit, count()));
            }
            ("given", ring) => {
                let knows = self.set(w.find("known").unwrap_or("-"));
                let a = self.program.given(ring_of(ring), count(), after, knows);
                act = Some((after, Act::Give(self.held(a, ring_of(ring)), knows)));
                out.push(wire(self, a, ring_of(ring)));
            }
            ("of", set) => {
                let (set, all) = (self.set(set), self.set("all"));
                let a = self.program.of_set(set, w.0[2].parse().unwrap(), after);
                act = Some((after, Act::Enter(self.held(a, Ring::Bit), all & !set)));
                out.push(wire(self, a, Ring::Bit));
            }
            ("add", text) => {
                let a = self.add(text);
                out.push(wire(self, a, Ring::Bit));
            }
            ("join", text) => {
                let part =
                    |x: Vec<&str>| (self.wire(x[0]).wire, x[1].parse().unwrap(), x[2].parse().unwrap());
                let parts: Vec<_> = text.split(',').map(|x| part(x.split('/').collect())).collect();
                let a = self.program.concat(&parts);
                out.push(wire(self, a, Ring::Bit));
            }
            ("input", ring) => {
                let a = self.program.input(w.number("from"), ring_of(ring), count(), round);
                act = Some((round - 1, Act::Enter(self.held(a, ring_of(ring)), 1 << w.number("from"))));
                out.push(wire(self, a, ring_of(ring)));
            }
            ("note", _) => {
                let (place, p) = self.program.note(w.number("from"), count(), round);
                act = Some((round - 1, Act::Note(place, count(), w.number("from"))));
                out.push(Named::Public(p, Ring::Residue, count()));
            }
            ("keep", "dot") => {
                let (dot, p) = (self.dot(w.get("dot")), &mut self.program);
                let (a, ring) = (p.keep_dot(dot, by, after), self.ring(dot));
                out.push(Named::Wire(Held { kept: true, ..self.held(a, ring) }));
            }
            ("keep", form) => {
                let (form, first) = self.form(form);
                if let Some(drawn) = w.find("under") {
                    let (a, e) = self.program.keep_under(form, by, after, self.wire(drawn).wire);
                    out = vec![wire(self, a, Ring::Bit), Named::Public(e, Ring::Bit, first.count)];
                } else {
                    let also = self.set(w.find("also").unwrap_or("-"));
                    let slots = [self.slot].into_iter().chain(seed_engine::program::members(also));
                    for (a, slot) in self.program.keep_in(form, by, after, also).into_iter().zip(slots) {
                        let h = Held { kept: true, ..self.held(a, first.ring) };
                        out.push(Named::Wire(if out.is_empty() { h } else { Held { slot, ..h } }));
                    }
                }
            }
            ("open", "dot") => {
                let (dot, plus) = (self.dot(w.get("dot")), w.find("plus").map(|x| self.wire(x).wire));
                let p = self.program.open_dot(dot, plus, by, after);
                out.push(Named::Public(p, self.ring(dot), dot.rows * dot.cols * dot.outer));
            }
            ("open", "parts") => {
                let first = self.wire(w.get("parts").split(',').next().unwrap());
                let p = self.program.open_parts(&self.wires(w.get("parts")), by, after);
                out.push(Named::Public(p, first.ring, first.count));
            }
            ("open", form) => {
                let (form, first) = self.form(form);
                out.push(Named::Public(self.program.open(form, by, after), first.ring, first.count));
            }
            ("claim", form) => self.program.claim(self.form(form).0),
            ("loose", ring) => {
                let (place, mask) = self.program.loose(ring_of(ring), count(), w.number("to"), by, round);
                let h = Held { loose: Some(place), ..self.held(mask, ring_of(ring)) };
                act = Some((round - 1, Act::Loose(place, h, by)));
                out.push(Named::Wire(h));
            }
            ("sum" | "cut", _) => {
                let (count, point) = (count(), w.find("point").map(|x| self.wire(x)));
                let but = w.find("but").map(|_| [1, 2, 3].map(|i| w.past("but", i).parse().unwrap()));
                let place = if w.0[0] == "sum" {
                    let (place, p) = self.program.sum(by, count, round);
                    out.push(Named::Public(p, Ring::Residue, count));
                    place
                } else {
                    let (group, offset) = (w.number("group"), w.number("offset") as u32);
                    let cut = Cut { group, bits: w.number("cell"), kept: w.number("reply"), offset };
                    let (place, p, voids) = self.program.cut(by, count, cut, round);
                    let groups = count / group * by.count_ones() as usize;
                    out =
                        vec![Named::Public(p, Ring::Residue, count), Named::Public(voids, Ring::Bit, groups)];
                    place
                };
                act = Some((round - 1, Act::Hand(place, count, by, point, but)));
            }
            ("tie", "parts") => out.push(Named::Tie(self.program.tie_parts(&self.wires(w.get("parts"))))),
            ("tie", side) => out.push(Named::Tie(self.program.tie(self.wire(side).wire))),
            ("factors", _) => {
                let factors = self.program.factors(count(), after);
                act = Some((usize::MAX, Act::Factors(factors, count())));
                out.push(Named::Factors(factors));
            }
            ("numbers", list) => {
                let bit = |(a, weight): (&str, &str)| (self.wire(a).wire, weight.parse().unwrap());
                let bits: Vec<_> = list.split(',').map(|x| bit(x.split_once('/').unwrap())).collect();
                let factors = match self.names[w.find("by").unwrap_or_else(|| w.get("in"))] {
                    Named::Tie(tie) => Factors::Direct(tie, w.number("times") as u32),
                    Named::Factors(given) => given,
                    _ => panic!("no factors"),
                };
                self.program.numbers(w.number("from"), &bits, factors);
            }
            ("turn", _) => {
                self.slot = count();
                self.program.turn_to(self.slot);
            }
            ("follow", _) => {
                self.follows = true;
                self.program.follow();
            }
            ("pack", on) => self.program.pack(on == "on"),
            ("low", a) => {
                let a = self.program.low(self.wire(a).wire);
                out.push(wire(self, a, Ring::Bit));
            }
            ("check", "ring") => self.program.check_ring(count()),
            ("check", _) => {
                let check = self.program.check(after);
                self.verdicts.push(self.program.verdict(check));
            }
            ("zeros", _) => {
                let a = self.program.zeros(count());
                out.push(wire(self, a, Ring::Bit));
            }
            ("picks", _) => {
                let picks = self.program.picks(count(), after);
                act = Some((after, Act::Picks(picks, count())));
                out.push(Named::Picks(picks));
            }
            ("pick", from) => {
                let Named::Picks(picks) = self.names[w.get("by")] else { panic!("no picks") };
                let a = self.program.pick(&self.wires(from), picks);
                out.push(wire(self, a, Ring::Bit));
            }
            ("dot", _) => {
                let [outer, rows, cols, inner] = [1, 2, 3, 4].map(|i| w.past("sizes", i).parse().unwrap());
                let (left, right) = (self.side(&w, "left"), self.side(&w, "right"));
                out.push(Named::Dot(Dot { left, right, outer, rows, cols, inner }));
            }
            ("early", _) => {
                let (left, dot, plus) =
                    (self.side(&w, "left"), self.dot(w.get("dot")), self.wire(w.get("plus")));
                let (early, p) = self.program.early(left, dot, plus.wire, round);
                out = vec![Named::Early(early), Named::Public(p, Ring::Short, dot.cols)];
            }
            ("late", early) => {
                let Named::Early(early) = self.names[early] else { panic!("no early place") };
                let a = self.program.late(early, after);
                out.push(wire(self, a, Ring::Short));
            }
            ("named", _) => self.program.named(count(), w.0[2].parse().unwrap()),
            ("on", _) => self.program.on_covering(),
            ("in", "parts") => {
                self.parts = true;
                self.program.in_parts();
            }
            ("output", list) => self.wires(list).into_iter().for_each(|a| self.program.output(a)),
            #[cfg(feature = "sealed")]
            ("guards", set) => self.program.guard(self.set(set), w.has("lean")),
            #[cfg(feature = "sealed")]
            ("seal", on) => self.program.seal(on == "on"),
            _ => panic!("no call reads {text}"),
        }
        let names: Vec<_> = names.split_whitespace().skip(1).collect();
        assert_eq!(names.len(), out.len(), "the names of {text}");
        for (name, named) in names.into_iter().zip(out) {
            assert!(self.names.insert(name.into(), named).is_none(), "{name} stands twice");
            self.order.push(name.into());
        }
        self.acts.extend(act.map(|(when, act)| (when, act, rule.into())));
    }

    fn ring(&self, dot: Dot) -> Ring {
        let all = self.names.values().filter_map(|x| if let Named::Wire(h) = x { Some(h) } else { None });
        all.into_iter().find(|h| h.wire == dot.left.wire).unwrap().ring
    }

    /// Ends a program: all wires are outputs, but for kept ones in parts.
    pub fn plan(&mut self, end: fn(Program) -> Result<Plan, Abort>) -> Result<Plan, Abort> {
        for named in self.names.values() {
            if let (Named::Wire(h), parts) = (named, self.parts)
                && !(parts && h.kept)
            {
                self.program.output(h.wire);
            }
        }
        let empty = Program::new(&self.terms, self.parties);
        end(std::mem::replace(&mut self.program, empty))
    }

    /// The numbers of a rule at party j, where a tie gives its weights in sum number t.
    fn values(&self, run: &Run, rule: &str, count: usize, tail: &str, t: usize) -> Vec<u128> {
        let one = |name: &str| match self.names[name] {
            Named::Wire(h) => known(run, h),
            Named::Public(p, ring, count) => shown(run, p, ring, count),
            Named::Tie(tie) => wider(&run.weights(tie)[t]),
            _ => panic!("{name} has no values"),
        };
        let atom = |word: &str| -> Vec<u128> {
            if let Ok(x) = word.parse() {
                vec![x; count]
            } else if let Some(text) = word.strip_prefix('#') {
                let b = bytes(&format!("{text}{tail}"), 8 * count);
                b.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x) as u128).collect()
            } else {
                word.split(',').flat_map(one).take(count).map(u128::from).collect()
            }
        };
        let words: Vec<_> = rule.split(' ').collect();
        let mut x = atom(words[0]);
        assert_eq!(x.len(), count, "{rule}");
        for pair in words[1..].chunks(2) {
            let y = atom(pair[1]);
            let lane = |i: usize| match pair[0] {
                "+" => x[i] + y[i],
                "*" => x[i] * y[i],
                "%" => x[i] % y[i],
                ">>" => x[i] >> y[i],
                "turn" => x[(i + y[i] as usize) % count],
                other => panic!("no step reads {other}"),
            };
            x = (0..count).map(lane).collect();
        }
        x
    }

    fn modulo(&self, run: &Run, rule: &str, count: usize, tail: &str, m: u64) -> Vec<u64> {
        self.values(run, rule, count, tail, 0).iter().map(|x| (x % m as u128) as u64).collect()
    }

    /// The points of one term of a given wire, or its values, before the coefficient.
    fn atom(&self, (run, j): (&Run, usize), atom: &str, h: Held, values: bool, done: &Done) -> Vec<u64> {
        let (e, wide) = (self.terms.small(), h.ring == Ring::P);
        let width = match h.ring {
            Ring::K => 4,
            Ring::F => fq::DEGREE,
            Ring::P26 => fp::DEGREE,
            Ring::Z(_) => e.m,
            _ => 1,
        };
        let residues = |x| run.residues(self.wire(x).wire);
        let mut out = if let Some(x) = inside(atom, "lift") {
            let (rho, kept) =
                (run.wide(self.wire(x[0]).wire), x.get(2).map(|e| run.public_bits(self.public(e))));
            let mut planes = vec![0; rho.len()];
            lifts::add(&mut planes, rho, run.public_wide(self.public(x[1])), kept, 1).unwrap();
            by_lanes(&planes, e.m, 63)
        } else if let (Some(x), true) = (inside(atom, "bits"), wide) {
            let (a, squares) = (run.wide(self.wire(x[0]).wire), run.public_wide(self.public(x[1])));
            roots::wide::bits(a, squares, h.count).unwrap().to_vec()
        } else if let Some(x) = inside(atom, "bits") {
            wider(&roots::bits(residues(x[0]), run.public_residues(self.public(x[1])), h.count).unwrap())
        } else if let (Some(x), true) = (inside(atom, "trits"), wide) {
            let [a, b] = [x[0], x[1]].map(|x| run.wide(self.wire(x).wire));
            roots::wide::trits(a, b, run.public_wide(self.public(x[2])), h.count).unwrap().to_vec()
        } else if let Some(x) = inside(atom, "trits") {
            let cubes = run.public_residues(self.public(x[2]));
            wider(&roots::trits(residues(x[0]), residues(x[1]), cubes, h.count).unwrap())
        } else if let Some(x) = inside(atom, "pack") {
            let a = self.wire(x[0]);
            let pack = |i| k::pack(&K::powers(e), e.m, run.bits(a.wire), a.count.div_ceil(64), 4 * i).0;
            if h.ring == Ring::K { (0..h.count).flat_map(pack).collect() } else { points(run, a) }
        } else if let Some((batch, name)) = atom.split_once('.') {
            let (script, runs, _) = &done[batch];
            points(&runs.iter().find(|x| x.0 == j).unwrap().1, script.wire(name))
        } else if let Some(Named::Wire(a)) = self.names.get(atom) {
            if values { known(run, *a) } else { points(run, *a) }
        } else {
            let first = |x: &u128| (0..width).map(|c| if c == 0 { *x as u64 } else { 0 }).collect::<Vec<_>>();
            self.values(run, atom, h.count, "", 0).iter().flat_map(first).collect()
        };
        out.truncate(width * h.count);
        assert_eq!(out.len(), width * h.count, "{atom}");
        out
    }

    /// The points of a given wire, or its values.
    fn linear(&self, at: (&Run, usize), rule: &str, h: Held, values: bool, done: &Done) -> Vec<u64> {
        let (mut sum, m) = (Vec::new(), modulus(h.ring) as i128);
        for term in rule.split('+') {
            let (factor, atom) = term.split_once('*').unwrap_or(("1", term));
            let factor = match factor.parse::<i128>() {
                Ok(x) => vec![x; h.count],
                _ => self.values(at.0, factor, h.count, "", 0).iter().map(|&x| x as i128).collect(),
            };
            let x = self.atom(at, atom, h, values, done);
            sum.resize(x.len(), 0u64);
            for i in 0..x.len() {
                let c = factor[i * h.count / x.len()];
                sum[i] = match h.ring {
                    Ring::Bit | Ring::K => sum[i] ^ (x[i] * (c & 1) as u64),
                    Ring::Z(_) => sum[i].wrapping_add(x[i].wrapping_mul(c as u64)),
                    _ => (sum[i] as i128 + c.rem_euclid(m) * x[i] as i128).rem_euclid(m) as u64,
                };
            }
        }
        sum
    }

    fn give(&self, run: &mut Run, h: Held, x: Vec<u64>) {
        let m = self.terms.small().m;
        match h.ring {
            Ring::Bit => run.give_bits(h.wire, (0..m).flat_map(|c| words(&x, c)).collect()),
            Ring::Residue | Ring::Short => run.give_residues(h.wire, narrower(&x)),
            Ring::K => run.give_k(h.wire, x.as_chunks().0.iter().map(|x| K(*x)).collect()),
            Ring::F => run.give_f(h.wire, narrower(&x).as_chunks().0.iter().map(|x| F(*x)).collect()),
            Ring::P26 => run.give_p(h.wire, fp::elements(&narrower(&x))),
            Ring::Z(_) => {
                run.give_wide(h.wire, (0..x.len()).map(|i| x[i % h.count * m + i / h.count]).collect())
            }
            Ring::P => run.give_primes(h.wire, x),
            _ => run.give_large(h.wire, x),
        }
    }

    /// The points of the form of a loose place.
    fn loose(&self, run: &mut Run, place: Place, h: Held, rule: &str) {
        let (mut over_k, mut over_f) = (vec![K::ZERO; h.count], vec![F::ZERO; h.count]);
        for term in rule.split('+') {
            let list: Vec<_> = term.split('*').map(|x| self.wire(x)).collect();
            for i in 0..h.count {
                if h.ring == Ring::K {
                    let first = run.slot_factor(place, list[0].slot);
                    over_k[i] = over_k[i].plus(&list.iter().fold(first, |x, a| x.times(&run.k(a.wire)[i])));
                } else {
                    over_f[i] =
                        over_f[i].plus(&list.iter().fold(F::embed(1), |x, a| x.times(&run.f(a.wire)[i])));
                }
            }
        }
        if h.ring == Ring::K { run.hand_k(place, over_k) } else { run.hand_f(place, over_f) }
    }

    /// All that party j owes after its last reply, from act number from on.
    pub fn before(&self, run: &mut Run, j: usize, done: &Done) {
        let q = Q as u64;
        for (when, act, rule) in &self.acts {
            let when = if *when == usize::MAX { run.plan().weights_ready().unwrap() } else { *when };
            if when != run.done() {
                continue;
            }
            run.settle().unwrap();
            match *act {
                Act::Give(h, knows) => {
                    if knows >> j & 1 == 1 {
                        run.enter_bits(h.wire, words(&self.linear((run, j), rule, h, true, done), 0));
                    }
                    let x = self.linear((run, j), rule, h, false, done);
                    self.give(run, h, x);
                }
                Act::Public(p, count) => run.give_public(p, words(&self.modulo(run, rule, count, "", 2), 0)),
                Act::Picks(p, count) => {
                    run.give_picks(p, narrower(&self.modulo(run, rule, count, "", 1 << 32)))
                }
                Act::Enter(h, who) if who >> j & 1 == 1 && h.ring == Ring::Bit => {
                    run.enter_bits(h.wire, words(&self.modulo(run, rule, h.count, "", 2), 0));
                }
                Act::Enter(h, who) if who >> j & 1 == 1 => {
                    run.enter_residues(h.wire, narrower(&self.modulo(run, rule, h.count, "", q)));
                }
                Act::Note(place, count, p) if p == j => {
                    run.hand_residues(place, narrower(&self.modulo(run, rule, count, "", q)));
                }
                Act::Hand(place, count, senders, point, but) if senders >> j & 1 == 1 => {
                    let mut x = narrower(&self.modulo(run, rule, count, &format!("/{j}"), q));
                    if let Some(h) = point {
                        let (weight, points) = (fq::lagrange_at(senders, j, h.slot), run.residues(h.wire));
                        (0..count).for_each(|i| x[i] = ring::add(x[i], ring::mul(weight, points[i])));
                    }
                    but.iter().filter(|b| b[0] == j).for_each(|b| x[b[1]] = b[2] as u32);
                    run.hand_residues(place, x);
                }
                Act::Loose(place, h, panel) if panel >> j & 1 == 1 => self.loose(run, place, h, rule),
                Act::Factors(factors, count) => {
                    let sum = |t| {
                        self.values(run, rule, count, "", t).iter().map(|x| (x % q as u128) as u32).collect()
                    };
                    run.give_factors(factors, (0..SUMS).map(sum).collect());
                }
                _ => {}
            }
        }
        run.settle().unwrap();
    }

    /// What has come to stand since the last call: points, known values of sources, opened values and private replies.
    pub fn stands(&self, runs: &[(usize, Run)], seen: &mut Vec<String>) -> String {
        let (first, mut out) =
            (&runs[0].1, [("points", vec![]), ("known", vec![]), ("opened", vec![]), ("private", vec![])]);
        let all = |read: &dyn Fn(&Run) -> Vec<u64>| runs.iter().flat_map(|x| read(&x.1)).collect::<Vec<_>>();
        for name in &self.order {
            let mut put = |kind: usize, read: &dyn Fn() -> Vec<u64>| {
                let key = format!("{kind} {name}");
                let x = if seen.contains(&key) { Vec::new() } else { read() };
                if !x.is_empty() {
                    out[kind].1.push(format!("{name}:{}", short(&listed(&x))));
                    seen.push(key);
                }
            };
            match self.names[name] {
                Named::Wire(h) if first.plan().ready(h.wire) <= first.done() => {
                    put(0, &|| all(&|run| points(run, h)));
                    put(1, &|| if h.source { all(&|run| known(run, h)) } else { Vec::new() });
                    let private = |p| all(&|run| [of_k(run.private_k(p)), of_f(run.private_f(p))].concat());
                    put(3, &|| h.loose.map_or(Vec::new(), private));
                }
                Named::Public(p, ring, count) if first.plan().ready_public(p) <= first.done() => {
                    put(2, &|| shown(first, p, ring, count));
                }
                _ => {}
            }
        }
        let some = out.iter().filter(|x| !x.1.is_empty());
        some.map(|x| format!("{} {}", x.0, x.1.join(" "))).collect::<Vec<_>>().join(" ")
    }
}
