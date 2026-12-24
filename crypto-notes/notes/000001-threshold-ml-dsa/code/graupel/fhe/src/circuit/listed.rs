//! A replay of the model's list of the circuit's calls. Each line of the list names one call of the BGV context,
//! its inputs and its constants. The replay runs the list through the plain calls of Context, with no fused
//! call and no constant of the circuit, and must give the circuit's outputs word for word, with their bounds.
//!
//! The list comes from the Lean model (vectors/circuit.txt). Its digests guard it: a test checks them before it
//! runs the list, and plants go on the parsed list after that check.
use super::*;
use crate::plaintext::PART;
use num_bigint::BigUint;
use std::collections::HashMap;

mod steps;

/// A constant of a linear combination.
#[derive(Clone, Debug, PartialEq)]
pub enum Constant {
    /// A small integer.
    Integer(i64),
    /// A scalar k modulo 769^4, taken modulo pi^n.
    Scalar { n: u32, k: u64 },
    /// A plaintext modulo pi^e with 1 on these slots and 0 elsewhere.
    Spots { e: u32, slots: Vec<usize> },
    /// A plaintext modulo pi^e with values[a] at index a of each listed row, 0 past the list, and other at all
    /// indices of the other rows.
    Rows { e: u32, rows: Vec<usize>, values: Vec<u64>, other: u64 },
    /// A plaintext modulo pi^e with scale times the sum of the marks on each slot.
    Marks { e: u32, marks: Vec<(usize, u64)>, scale: u64 },
    /// The diagonal of the map from slots to coefficients for giant step g and baby step b.
    Diagonal { g: usize, b: usize },
    /// The public factor of output i, step g and derived seed row b.
    Seed { i: usize, g: usize, b: usize },
    /// The element delta.
    Delta,
}

/// One call.
#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    /// A derived seed row.
    Seed(usize),
    /// A row of the conjugate key as the table stores it, before its rescale.
    Sbar(usize),
    /// The sum of k_j in_j, plus k0.
    Lin {
        inputs: Vec<usize>,
        k: Vec<Constant>,
        k0: Constant,
    },
    /// The image under a key's map.
    Apply {
        input: usize,
        key: usize,
    },
    /// The sum of products a_j b_j, plus rest, relinearized under a key, which then drops primes.
    MulSum {
        pairs: Vec<(usize, usize)>,
        rest: Option<usize>,
        key: usize,
        drop: usize,
    },
    Rescale {
        input: usize,
        drop: usize,
    },
    Widen(usize),
    Raise(usize),
    /// The input on the extended modulus (no key), or its image under a key with no step down.
    Shift {
        input: usize,
        key: Option<usize>,
    },
    /// A signed sum of shifts, stepped down over the special primes.
    MixSum {
        inputs: Vec<usize>,
        k: Vec<Constant>,
    },
    /// The bound of the seed rows joins output i's inner product.
    Absorb {
        input: usize,
        output: usize,
    },
}

/// A line of calls: the wire of the result, its level, the special primes of its switch, its exponent, and the
/// call.
#[derive(Clone, Debug, PartialEq)]
pub struct Call {
    pub id: usize,
    pub level: usize,
    pub special: usize,
    pub e: u32,
    pub op: Op,
}

/// A key line: its map (e, a, b, c) or none, and its shape.
#[derive(Clone, Debug, PartialEq)]
pub struct KeyLine {
    pub name: String,
    /// 0 for relinearization, 1 for the switch to the opening key, 2 for a map.
    pub kind: usize,
    pub map: Option<[usize; 4]>,
    pub level: usize,
    pub special: usize,
    pub starts: Vec<usize>,
}

/// The whole list.
#[derive(Clone, Debug, PartialEq)]
pub struct Listed {
    pub primes: Vec<u64>,
    pub keys: Vec<KeyLine>,
    /// Each derived key: its place, its source's place, the steps and the working level.
    pub derives: Vec<[usize; 4]>,
    pub eps: Vec<usize>,
    pub giant: Vec<usize>,
    pub along: Vec<Vec<usize>>,
    pub calls: Vec<Call>,
    pub outputs: Vec<usize>,
}

fn number(s: &str) -> u64 {
    s.parse().unwrap_or_else(|_| panic!("a number: {s}"))
}

fn list(s: &str) -> Vec<&str> {
    if s == "-" { vec![] } else { s.split('/').collect() }
}

fn constant(s: &str) -> Constant {
    if let Some(rest) = s.strip_prefix('s')
        && let Some((n, k)) = rest.split_once(':')
    {
        return Constant::Scalar { n: number(n) as u32, k: number(k) };
    }
    if let Some(rest) = s.strip_prefix('p') {
        let mut parts = rest.split(':');
        let e = number(parts.next().expect("an exponent")) as u32;
        let kind = parts.next().expect("a kind");
        let fields: Vec<&str> = parts.collect();
        return match kind {
            "spots" => {
                Constant::Spots { e, slots: list(fields[0]).iter().map(|x| number(x) as usize).collect() }
            }
            "rows" => Constant::Rows {
                e,
                rows: list(fields[0]).iter().map(|x| number(x) as usize).collect(),
                values: list(fields[1]).iter().map(|x| number(x)).collect(),
                other: number(fields[2]),
            },
            "marks" => Constant::Marks {
                e,
                marks: list(fields[0])
                    .iter()
                    .map(|m| {
                        let (v, s) = m.split_once('@').expect("value@slot");
                        (number(s) as usize, number(v))
                    })
                    .collect(),
                scale: number(fields[1]),
            },
            _ => panic!("a plaintext of kind {kind}"),
        };
    }
    if let Some(rest) = s.strip_prefix('d')
        && s != "delta"
    {
        let (g, b) = rest.split_once('.').expect("d<g>.<b>");
        return Constant::Diagonal { g: number(g) as usize, b: number(b) as usize };
    }
    if let Some(rest) = s.strip_prefix('a') {
        let v: Vec<usize> = rest.split('.').map(|x| number(x) as usize).collect();
        return Constant::Seed { i: v[0], g: v[1], b: v[2] };
    }
    if s == "delta" {
        return Constant::Delta;
    }
    Constant::Integer(s.parse().unwrap_or_else(|_| panic!("a constant: {s}")))
}

fn constants(s: &str) -> Vec<Constant> {
    s.split(',').map(constant).collect()
}

fn ids(s: &str) -> Vec<usize> {
    if s == "-" || s.is_empty() { vec![] } else { s.split(',').map(|x| number(x) as usize).collect() }
}

impl Listed {
    /// Reads the text of the list. Lines that start with # are comments.
    pub fn parse(text: &str) -> Self {
        let mut out = Listed {
            primes: vec![],
            keys: vec![],
            derives: vec![],
            eps: vec![],
            giant: vec![],
            along: vec![],
            calls: vec![],
            outputs: vec![],
        };
        let lines = text.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#'));
        for line in lines {
            let words: Vec<&str> = line.split_whitespace().collect();
            let numbers = |from: usize| words[from..].iter().map(|x| number(x)).collect::<Vec<u64>>();
            match words[0] {
                "primes" => out.primes = numbers(1),
                "key" => {
                    let kind =
                        ["square", "switch", "map"].iter().position(|k| *k == words[2]).expect("a kind");
                    let rest = numbers(3);
                    let (map, rest) = if kind == 2 {
                        (Some([0, 1, 2, 3].map(|i| rest[i] as usize)), &rest[4..])
                    } else {
                        (None, &rest[..])
                    };
                    out.keys.push(KeyLine {
                        name: words[1].to_string(),
                        kind,
                        map,
                        level: rest[0] as usize,
                        special: rest[1] as usize,
                        starts: rest[2..].iter().map(|&x| x as usize).collect(),
                    });
                }
                "derive" => {
                    let place = |name: &str| out.keys.iter().position(|k| k.name == name).expect("a key");
                    out.derives.push([
                        place(words[1]),
                        place(words[2]),
                        number(words[3]) as usize,
                        number(words[4]) as usize,
                    ]);
                }
                "eps" => out.eps = numbers(1).iter().map(|&x| x as usize).collect(),
                "giant" => out.giant = numbers(1).iter().map(|&x| x as usize).collect(),
                "along" => out.along.push(numbers(1).iter().map(|&x| x as usize).collect()),
                "outputs" => out.outputs = numbers(1).iter().map(|&x| x as usize).collect(),
                _ => {
                    let call = out.call(&words);
                    out.calls.push(call);
                }
            }
        }
        out
    }

    fn key(&self, name: &str) -> usize {
        self.keys.iter().position(|k| k.name == name).unwrap_or_else(|| panic!("a key named {name}"))
    }

    fn call(&self, words: &[&str]) -> Call {
        let id = number(words[0]) as usize;
        let fields: HashMap<&str, &str> = words[2..].iter().filter_map(|w| w.split_once('=')).collect();
        let get = |name: &str| *fields.get(name).unwrap_or_else(|| panic!("line {id} lacks {name}"));
        let one = |name: &str| number(get(name)) as usize;
        let op = match words[1] {
            "seed" => Op::Seed(one("b")),
            "sbar" => Op::Sbar(one("i")),
            "lin" => Op::Lin { inputs: ids(get("in")), k: constants(get("k")), k0: constant(get("k0")) },
            "apply" => Op::Apply { input: one("in"), key: self.key(get("key")) },
            "mulsum" => Op::MulSum {
                pairs: get("in")
                    .split(',')
                    .map(|p| {
                        let (a, b) = p.split_once('*').expect("a*b");
                        (number(a) as usize, number(b) as usize)
                    })
                    .collect(),
                rest: ids(get("rest")).first().copied(),
                key: self.key(get("key")),
                drop: one("drop"),
            },
            "rescale" => Op::Rescale { input: one("in"), drop: one("drop") },
            "widen" => Op::Widen(one("in")),
            "raise" => Op::Raise(one("in")),
            "shift" => Op::Shift { input: one("in"), key: fields.get("key").map(|k| self.key(k)) },
            "mixsum" => Op::MixSum { inputs: ids(get("in")), k: constants(get("k")) },
            "absorb" => Op::Absorb { input: one("in"), output: one("i") },
            op => panic!("an op named {op}"),
        };
        Call { id, level: one("lvl"), special: one("sp"), e: one("e") as u32, op }
    }
}

/// The wires that a line reads.
pub fn call_inputs(call: &Call) -> Vec<usize> {
    match &call.op {
        Op::Seed(_) | Op::Sbar(_) => vec![],
        Op::Lin { inputs, .. } | Op::MixSum { inputs, .. } => inputs.clone(),
        Op::Apply { input, .. }
        | Op::Rescale { input, .. }
        | Op::Widen(input)
        | Op::Raise(input)
        | Op::Shift { input, .. }
        | Op::Absorb { input, .. } => vec![*input],
        Op::MulSum { pairs, rest, .. } => pairs.iter().flat_map(|&(a, b)| [a, b]).chain(*rest).collect(),
    }
}

impl Listed {
    /// For each wire, the last line that reads it. A mixsum also reads the inputs of its shifts, for their bounds
    /// and digits.
    pub fn last_uses(&self) -> HashMap<usize, usize> {
        let (mut last, mut sources) = (HashMap::new(), HashMap::new());
        for (at, call) in self.calls.iter().enumerate() {
            if let Op::Shift { input, .. } = call.op {
                sources.insert(call.id, input);
            }
            for id in call_inputs(call) {
                last.insert(id, at);
                if let (Op::MixSum { .. }, Some(&source)) = (&call.op, sources.get(&id)) {
                    last.insert(source, at);
                }
            }
        }
        last
    }
}

/// The numbers of a constant, as the digest reads them.
fn constant_code(c: &Constant, out: &mut Vec<u64>) {
    match c {
        Constant::Integer(k) => out.extend([0, k.unsigned_abs(), (*k < 0) as u64]),
        Constant::Scalar { n, k } => out.extend([1, *n as u64, *k]),
        Constant::Spots { e, slots } => {
            out.extend([2, *e as u64, 0, slots.len() as u64]);
            out.extend(slots.iter().map(|&s| s as u64));
        }
        Constant::Rows { e, rows, values, other } => {
            out.extend([2, *e as u64, 1, rows.len() as u64]);
            out.extend(rows.iter().map(|&r| r as u64));
            out.push(values.len() as u64);
            out.extend(values);
            out.push(*other);
        }
        Constant::Marks { e, marks, scale } => {
            out.extend([2, *e as u64, 2, marks.len() as u64]);
            marks.iter().for_each(|&(s, v)| out.extend([s as u64, v]));
            out.push(*scale);
        }
        Constant::Diagonal { g, b } => out.extend([3, *g as u64, *b as u64]),
        Constant::Seed { i, g, b } => out.extend([4, *i as u64, *g as u64, *b as u64]),
        Constant::Delta => out.push(5),
    }
}

/// The numbers of a call line.
fn call_code(call: &Call) -> Vec<u64> {
    let mut out = vec![call.id as u64, call.level as u64, call.special as u64, call.e as u64];
    match &call.op {
        Op::Seed(b) => out.extend([0, *b as u64]),
        Op::Sbar(i) => out.extend([1, *i as u64]),
        Op::Lin { inputs, k, k0 } => {
            out.extend([2, inputs.len() as u64]);
            for (input, k) in inputs.iter().zip(k) {
                out.push(*input as u64);
                constant_code(k, &mut out);
            }
            constant_code(k0, &mut out);
        }
        Op::Apply { input, key } => out.extend([3, *input as u64, *key as u64]),
        Op::MulSum { pairs, rest, key, drop } => {
            out.extend([4, *key as u64, *drop as u64, pairs.len() as u64]);
            pairs.iter().for_each(|&(a, b)| out.extend([a as u64, b as u64]));
            match rest {
                Some(r) => out.extend([1, *r as u64]),
                None => out.push(0),
            }
        }
        Op::Rescale { input, drop } => out.extend([5, *input as u64, *drop as u64]),
        Op::Widen(input) => out.extend([6, *input as u64]),
        Op::Raise(input) => out.extend([7, *input as u64]),
        Op::Shift { input, key } => {
            out.extend([8, *input as u64]);
            match key {
                Some(k) => out.extend([1, *k as u64]),
                None => out.push(0),
            }
        }
        Op::MixSum { inputs, k } => {
            out.extend([9, inputs.len() as u64]);
            for (input, k) in inputs.iter().zip(k) {
                out.push(*input as u64);
                constant_code(k, &mut out);
            }
        }
        Op::Absorb { input, output } => out.extend([10, *input as u64, *output as u64]),
    }
    out
}

/// The digest of lines of numbers, as crate::testing::digest reads them.
pub fn digest(lines: impl IntoIterator<Item = Vec<u64>>) -> u128 {
    let lines =
        Vec::from_iter(lines.into_iter().map(|line| Vec::from_iter(line.into_iter().map(BigUint::from))));
    u128::try_from(crate::testing::digest(&lines)).expect("below 2^127")
}

impl Listed {
    /// The digest of the call lines.
    pub fn calls_digest(&self) -> u128 {
        digest(self.calls.iter().map(call_code))
    }

    /// The digest of the head lines, the outputs last.
    pub fn head_digest(&self) -> u128 {
        let mut lines = vec![self.primes.clone()];
        for key in &self.keys {
            let mut line = match key.map {
                None => vec![key.kind as u64],
                Some([e, a, b, c]) => vec![2, e as u64, a as u64, b as u64, c as u64],
            };
            line.extend([key.level as u64, key.special as u64, key.starts.len() as u64]);
            line.extend(key.starts.iter().map(|&s| s as u64));
            lines.push(line);
        }
        lines.extend(self.derives.iter().map(|d| d.iter().map(|&x| x as u64).collect()));
        lines.push(self.eps.iter().map(|&x| x as u64).collect());
        lines.push(self.giant.iter().map(|&x| x as u64).collect());
        lines.extend(self.along.iter().map(|a| a.iter().map(|&x| x as u64).collect()));
        lines.push(self.outputs.iter().map(|&x| x as u64).collect());
        digest(lines)
    }
}

/// A value of the replay: a ciphertext, or a shift on the extended modulus with the bounds that its mixsum needs.
enum Value {
    Ct(Ciphertext),
    Shift { c: Halves, source: usize, key: Option<usize>, special: usize },
}

/// The replay of a list on a loaded circuit.
pub struct Replay<'a> {
    circuit: &'a Circuit,
    /// The conjugate rows as the table stores them, before their rescale.
    stored: &'a [Ciphertext],
    vectors: &'a [u16],
    listed: &'a Listed,
    /// The crate's place of each key of the list.
    keys: Vec<usize>,
    values: HashMap<usize, Value>,
    /// The hoisted digits of a shift's input, by the input's wire.
    digits: HashMap<usize, crate::bgv::Digits>,
}

/// The crate's key whose shape the list's key line gives.
fn key_place(line: &KeyLine) -> usize {
    let matches = |(_, shape): &(usize, &Shape)| {
        shape.map == line.map
            && shape.level == line.level
            && shape.special == line.special
            && shape.starts == &line.starts[..]
            && (line.kind == 2 || (line.kind == 1) == (shape.level == 6 && shape.special == 2))
    };
    let found: Vec<usize> = SHAPES.iter().enumerate().filter(matches).map(|(i, _)| i).collect();
    assert_eq!(found.len(), 1, "the key {} has one shape in the crate", line.name);
    found[0]
}

/// The slot (z, q, a) of the list, s = 256 (20 z + q) + a, as a place of the crate's vectors of slots.
fn slot_place(s: usize) -> usize {
    let (k, a) = (s / ROW, s % ROW);
    slot_row(k / 20, k % 20) * ROW + slot_of(a)
}

impl<'a> Replay<'a> {
    pub fn new(
        circuit: &'a Circuit,
        stored: &'a [Ciphertext],
        vectors: &'a [u16],
        listed: &'a Listed,
    ) -> Self {
        let keys: Vec<usize> = listed.keys.iter().map(key_place).collect();
        for &[key, source, steps, work] in &listed.derives {
            let due = crate::keys::DERIVED.iter().find(|d| d.key == keys[key]).expect("a derived key");
            assert_eq!(
                (due.source, due.steps, due.level),
                (keys[source], steps, work),
                "the derivation of {}",
                listed.keys[key].name
            );
        }
        assert_eq!(listed.derives.len(), crate::keys::DERIVED.len());
        Self { circuit, stored, vectors, listed, keys, values: HashMap::new(), digits: HashMap::new() }
    }

    fn ct(&self, id: usize) -> &Ciphertext {
        match &self.values[&id] {
            Value::Ct(c) => c,
            Value::Shift { .. } => panic!("wire {id} is a shift"),
        }
    }

    fn key(&self, k: usize) -> &SwitchingKey {
        &self.circuit.keys[self.keys[k]]
    }

    /// A short element modulo pi^e with these values at the slots.
    fn encoded(&self, values: &[Slot], e: u32) -> Vec<i64> {
        self.circuit.slots.encode(values, self.circuit.cx.power(e))
    }

    /// The element delta, written out: the sum of (-1)^k zeta_7^(3^k), times the ones of Z[zeta_5] and Z[zeta_11].
    fn delta(&self) -> Vec<i64> {
        Vec::from_iter((0..DEGREE).map(|n| {
            let (xpow, i7) = (n % ROW, n % PART / 2560);
            if xpow == 0 { if i7 % 2 == 0 { 1 } else { -1 } } else { 0 }
        }))
    }

    /// The public factor of output i, step g and derived row b, as a whole element of the ring: h1 + delta h2,
    /// with each coefficient below p replaced by a short element of Z[eta] that equals it modulo pi.
    fn seed_factor(&self, i: usize, g: usize, b: usize) -> Vec<i64> {
        let stream = &self.vectors[((i * STEPS + g) * DERIVED_ROWS + b) * STREAM_LEN..][..STREAM_LEN];
        let short = Vec::from_iter((0..P as i64).map(|h| {
            let x = self.circuit.cx.power(1).flatten([-h; 4]);
            assert!(x[0] == x[2] && x[1] == x[3], "a short element of Z[eta]");
            [x[0], x[1]]
        }));
        Vec::from_iter((0..DEGREE).map(|n| {
            let (part, xpow, i7) = (n / PART, n % ROW, n % PART / 2560);
            let on = |h: u16| short[h as usize][part % 2];
            let (one, two) = (on(stream[xpow]), on(stream[ROW + xpow]));
            one - if i7 % 2 == 0 { two } else { -two }
        }))
    }

    /// The diagonal g, b: psi^(eps[a] giant[g] along[b][a] mod 512) at index a of every slot row.
    fn diagonal(&self, g: usize, b: usize) -> Vec<i64> {
        let (l, slots) = (self.listed, &self.circuit.slots);
        let psi = |k: usize| slots.psi[k % 512];
        let mut v = vec![Slot(0, 0); DEGREE];
        for k in 0..60 {
            for a in 0..ROW {
                v[slot_place(k * ROW + a)] = psi(l.eps[a] * l.giant[g] * l.along[b][a]);
            }
        }
        self.encoded(&v, FULL)
    }

    /// The coefficients of a plaintext constant.
    fn coefficients(&self, c: &Constant) -> Vec<i64> {
        let m = |e: u32| P.pow(e);
        match c {
            Constant::Spots { e, slots } => {
                let mut v = vec![Slot(0, 0); DEGREE];
                slots.iter().for_each(|&s| v[slot_place(s)] = Slot(1, 0));
                self.encoded(&v, *e)
            }
            Constant::Rows { e, rows, values, other } => {
                let mut v = vec![Slot(0, 0); DEGREE];
                for s in 0..60 * ROW {
                    let on = rows.contains(&(s / ROW));
                    let value = if on { values.get(s % ROW).copied().unwrap_or(0) } else { *other };
                    v[slot_place(s)] = Slot(value % m(*e), 0);
                }
                self.encoded(&v, *e)
            }
            Constant::Marks { e, marks, scale } => {
                let mut v = vec![Slot(0, 0); DEGREE];
                for &(s, value) in marks {
                    let at = slot_place(s);
                    v[at] = Slot((v[at].0 + value) % m(*e), 0);
                }
                v.iter_mut().for_each(|x| *x = Slot(mulm(x.0, *scale % m(*e), m(*e)), 0));
                self.encoded(&v, *e)
            }
            Constant::Diagonal { g, b } => self.diagonal(*g, *b),
            Constant::Seed { i, g, b } => self.seed_factor(*i, *g, *b),
            Constant::Delta => self.delta(),
            Constant::Integer(_) | Constant::Scalar { .. } => panic!("not a plaintext"),
        }
    }

    fn plaintext(&self, c: &Constant, level: usize) -> Plaintext {
        self.circuit.cx.plain(&self.coefficients(c), level)
    }

    /// Gives every result the factor 1, so that listed scalars go in as they stand.
    fn put(&mut self, call: &Call, mut c: Ciphertext) {
        assert_eq!((c.level, c.e), (call.level, call.e), "level and exponent of wire {}", call.id);
        c.factor = 1;
        self.values.insert(call.id, Value::Ct(c));
    }

    fn lin(&mut self, call: &Call, inputs: &[usize], k: &[Constant], k0: &Constant) {
        let cx = &self.circuit.cx;
        let integers = k.iter().all(|c| matches!(c, Constant::Integer(_))) && *k0 == Constant::Integer(0);
        let scalars = k.iter().all(|c| matches!(c, Constant::Scalar { .. } | Constant::Integer(_)))
            && matches!(k0, Constant::Scalar { .. } | Constant::Integer(_));
        let a = Vec::from_iter(inputs.iter().map(|&i| self.ct(i)));
        let out = if integers {
            let mut out = cx.truncate(a[0], call.level);
            assert_eq!(k[0], Constant::Integer(1), "an integer sum starts with 1 at wire {}", call.id);
            for j in 1..a.len() {
                match k[j] {
                    Constant::Integer(1) => cx.add_assign(&mut out, a[j], false),
                    Constant::Integer(-1) => cx.add_assign(&mut out, a[j], true),
                    _ => panic!("an integer other than 1 or -1 at wire {}", call.id),
                }
            }
            out
        } else if scalars {
            let value = |c: &Constant| match c {
                Constant::Scalar { k, .. } => *k,
                Constant::Integer(k) => k.rem_euclid(P4 as i64) as u64,
                _ => unreachable!(),
            };
            let n = match k.iter().chain([k0]).find_map(|c| match c {
                Constant::Scalar { n, .. } => Some(*n),
                _ => None,
            }) {
                Some(n) => n,
                None => call.e,
            };
            cx.lincomb_mod(&a, (k.iter().map(value).collect(), value(k0), call.level, 1), n)
        } else {
            let plains = Vec::from_iter(k.iter().map(|c| self.plaintext(c, call.level)));
            let a = Vec::from_iter(a.iter().map(|x| cx.truncate(x, call.level)));
            let mut out = cx.ptdot(&Vec::from_iter(a.iter()), &Vec::from_iter(plains.iter()));
            if *k0 != Constant::Integer(0) {
                cx.add_plain(&mut out, &self.plaintext(k0, call.level));
            }
            out
        };
        self.put(call, out);
    }

    fn mulsum(
        &mut self,
        call: &Call,
        pairs: &[(usize, usize)],
        rest: Option<usize>,
        key: usize,
        drop: usize,
    ) {
        let (cx, level, e) = (&self.circuit.cx, call.level + drop, call.e);
        let terms = Vec::from_iter(pairs.iter().map(|&(a, b)| (self.ct(a), self.ct(b))));
        let rest = rest.map(|r| self.ct(r));
        assert!(terms.iter().all(|(a, b)| a.e == e && b.e == e && a.level >= level && b.level >= level));
        let mut c: [Limbs; 3] = std::array::from_fn(|_| Limbs::zeros(level));
        for i in 0..level {
            let kernel = &cx.kernels[i];
            let pi = cx.pi(e, i);
            for part in 0..4 {
                let at = part * PART..(part + 1) * PART;
                let mut t: [Vec<u32>; 3] = std::array::from_fn(|_| vec![0; PART]);
                for (x, y) in &terms {
                    let (x0, x1, y0, y1) = (
                        &x.c[0][i][at.clone()],
                        &x.c[1][i][at.clone()],
                        &y.c[0][i][at.clone()],
                        &y.c[1][i][at.clone()],
                    );
                    kernel.mac(&mut t[0], x0, y0);
                    kernel.mac(&mut t[1], x0, y1);
                    kernel.mac(&mut t[1], x1, y0);
                    kernel.mac(&mut t[2], x1, y1);
                }
                for s in 0..3 {
                    kernel.smul(&mut t[s], pi[part]);
                }
                if let Some(r) = rest {
                    kernel.add(&mut t[0], &r.c[0][i][at.clone()]);
                    kernel.add(&mut t[1], &r.c[1][i][at.clone()]);
                }
                for s in 0..3 {
                    c[s].slices_mut()[i][at.clone()].copy_from_slice(&t[s]);
                }
            }
        }
        let all = Vec::from_iter(terms.iter().flat_map(|t| [t.0, t.1]).chain(rest));
        let bound = crate::bgv::bounds(&all).map(|b| {
            let pairs = Vec::from_iter(b.as_chunks().0.iter().map(|&[x, y]| (x, y)));
            NoiseBound::mul_sum(&pairs, rest.map(|_| b[b.len() - 1]))
        });
        let product = crate::bgv::Product::listed(c, level, 1, e, bound);
        assert_eq!(
            cx.special_for(level, self.key(key), drop),
            call.special,
            "special primes at wire {}",
            call.id
        );
        let out = cx.relinearize(product, self.key(key), drop);
        self.put(call, out);
    }

    fn shift(&mut self, call: &Call, input: usize, key: Option<usize>) {
        let cx = &self.circuit.cx;
        let x = self.ct(input).clone();
        let c = match key {
            None => cx.extend(&x, call.special),
            Some(k) => {
                if !self.digits.contains_key(&input) {
                    let digits = cx.hoist(&x, call.special, self.key(k));
                    self.digits.insert(input, digits);
                }
                cx.moved(&x, call.special, &self.digits[&input], self.key(k))
            }
        };
        self.values.insert(call.id, Value::Shift { c, source: input, key, special: call.special });
    }

    fn mixsum(&mut self, call: &Call, inputs: &[usize], k: &[Constant]) {
        let cx = &self.circuit.cx;
        let shifts = Vec::from_iter(inputs.iter().map(|id| match &self.values[id] {
            Value::Shift { c, source, key, special } => (c, *source, *key, *special),
            Value::Ct(_) => panic!("wire {id} is no shift"),
        }));
        let special = shifts[0].3;
        let (level, e) = (self.ct(shifts[0].1).level, self.ct(shifts[0].1).e);
        let signs = Vec::from_iter(k.iter().map(|c| match c {
            Constant::Integer(s) => *s,
            _ => panic!("a sign"),
        }));
        let images = Vec::from_iter(shifts.iter().map(|&(_, source, key, _)| {
            let x = self.ct(source);
            match key {
                None => crate::bgv::bounds(&[x]).expect("the bound is tracked")[0].clone(),
                Some(k) => crate::bgv::rotated(x, self.key(k).auto()).expect("the bound is tracked"),
            }
        }));
        let weights =
            Vec::from_iter(signs.iter().map(|&s| ([crate::noise::Complex::new(s as f64, 0.0); 2], 0.0)));
        let v =
            NoiseBound::lincomb(&Vec::from_iter(&images), &weights, [crate::noise::Complex::default(); 2])
                .seal();
        let mut switching = vec![0.0; crate::noise::H];
        for &(_, source, key, _) in &shifts {
            if let Some(k) = key {
                let digits = self.digits[&source].bound.as_ref().expect("the bound is tracked");
                switching.iter_mut().zip(self.key(k).auto().permuted(digits)).for_each(|(x, y)| *x += y);
            }
        }
        let all = crate::bgv::places(level, special);
        let mut c = crate::bgv::zeros(all.len());
        for s in 0..2 {
            for j in 0..all.len() {
                let kernel = &cx.kernels[all[j]];
                for (shift, &sign) in shifts.iter().zip(&signs) {
                    let out = &mut c[s].slices_mut()[j];
                    if sign > 0 { kernel.add(out, &shift.0[s][j]) } else { kernel.sub(out, &shift.0[s][j]) }
                }
            }
        }
        let key = Some(switching.iter().map(|x| x * (1.0 + crate::noise::ETA)).collect());
        let sum = Ciphertext { c, level, factor: 1, e, bound: None };
        let out = cx.step_down(sum, special, 0, Some(crate::bgv::Before { v, key, sub: false }));
        self.put(call, out);
    }

    /// The seed rows' bound joins output i's inner product: the norm of its public factors at each embedding,
    /// read after the rotations by 16 g, times the bound on a seed row's value and the noise of the derivation.
    fn absorb(&mut self, call: &Call, input: usize, output: usize) {
        let (circuit, embeddings) = (self.circuit, crate::noise::H);
        let rotation = circuit.keys[ROTATE_16_TOP].auto();
        let mut energy = vec![0.0; embeddings];
        for g in (0..STEPS).rev() {
            if g + 1 < STEPS {
                energy = rotation.permuted(&energy);
            }
            for b in 0..DERIVED_ROWS {
                let (values, error) = &self.circuit.cx.embedding.embed_int(&self.seed_factor(output, g, b));
                for j in 0..embeddings {
                    energy[j] += (values[j].abs() + error).powi(2);
                }
            }
        }
        let stored = KEY_BOUNDS.one * KEY_BOUNDS.prf * 284.2 * 3f64.sqrt();
        let mut c = self.ct(input).clone();
        let mut bound = (*c.bound.take().expect("the bound is tracked")).clone();
        for j in 0..embeddings {
            bound.e[j] += energy[j].sqrt() * (stored + circuit.seed_added()[j]);
        }
        c.bound = Some(Arc::new(bound.seal()));
        self.put(call, c);
    }

    /// Runs one line.
    pub fn step(&mut self, call: &Call) {
        let cx = &self.circuit.cx;
        match &call.op {
            Op::Seed(b) => {
                let c = self.circuit.derived_row(*b);
                let bound = Some(Arc::new(NoiseBound::zero()));
                self.put(call, Ciphertext { c, level: LEVELS, factor: 1, e: 1, bound });
            }
            Op::Sbar(i) => {
                let c = self.stored[*i].clone();
                self.put(call, c);
            }
            Op::Lin { inputs, k, k0 } => self.lin(call, inputs, k, k0),
            Op::Apply { input, key } => {
                assert_eq!(cx.special_for(call.level, self.key(*key), 0), call.special, "wire {}", call.id);
                let out = cx.apply(self.ct(*input), self.key(*key));
                self.put(call, out);
            }
            Op::MulSum { pairs, rest, key, drop } => self.mulsum(call, pairs, *rest, *key, *drop),
            Op::Rescale { input, drop } => {
                let out = cx.rescale(self.ct(*input).clone(), *drop);
                self.put(call, out);
            }
            Op::Widen(input) => {
                let out = cx.widen(self.ct(*input).clone());
                self.put(call, out);
            }
            Op::Raise(input) => {
                let mut out = self.ct(*input).clone();
                cx.raise(&mut out);
                self.put(call, out);
            }
            Op::Shift { input, key } => self.shift(call, *input, *key),
            Op::MixSum { inputs, k } => self.mixsum(call, inputs, k),
            Op::Absorb { input, output } => self.absorb(call, *input, *output),
        }
    }

    /// Drops the wires whose last use was line at, and their hoisted digits, but keeps the outputs.
    pub fn free(&mut self, at: usize, last: &HashMap<usize, usize>) {
        let listed = self.listed;
        let done = Vec::from_iter(
            last.iter().filter(|&(id, &end)| end == at && !listed.outputs.contains(id)).map(|(id, _)| *id),
        );
        for id in done {
            self.values.remove(&id);
            self.digits.remove(&id);
        }
    }

    /// Runs all lines, and gives the outputs in the list's order.
    pub fn run(mut self) -> Vec<Ciphertext> {
        let listed = self.listed;
        let last = listed.last_uses();
        for (at, call) in listed.calls.iter().enumerate() {
            self.step(call);
            self.free(at, &last);
        }
        listed.outputs.iter().map(|id| self.ct(*id).clone()).collect()
    }
}

/// The list of the Lean model.
pub(super) fn model_list() -> Listed {
    Listed::parse(include_str!("../../vectors/circuit.txt"))
}

/// The public vectors of the block that the tests replay.
pub(super) fn test_vectors() -> Vec<u16> {
    let mut r = crate::testing::Rng(8);
    (0..STREAMS * STREAM_LEN).map(|_| r.below(P) as u16).collect()
}

/// A table under test secrets, the evaluator on it, and the conjugate rows as stored.
pub(super) fn loaded() -> (crate::Evaluator, Vec<Ciphertext>) {
    use crate::dealer::Dealer;
    use crate::table::RowKind;
    let mut r = crate::testing::Rng(7);
    let main = r.ternary(DEGREE, 32);
    let opening = r.ternary(crate::opening::DEGREE, 4);
    let signing: Vec<i64> = (0..2_816)
        .map(|j| r.below(if j < 1_280 { 31 } else { 7 }) as i64 - if j < 1_280 { 15 } else { 3 })
        .collect();
    let gamma: Vec<i64> = (0..128).map(|_| r.below(1 << 20) as i64 - (1 << 19)).collect();
    let dealer = Dealer::new(&main, &opening, &signing, &gamma);
    let mut stored = Vec::new();
    let mut source = |row: &crate::table::Row| {
        let uniform = r.uniform(row);
        let small = if row.kind == RowKind::Seed {
            (0..row.count).map(|_| r.below(985) as i64 - 492).collect()
        } else {
            r.error(row.count)
        };
        let halves = [dealer.stored(row, &uniform, &small), uniform];
        if row.kind == RowKind::ConjugateKey {
            stored.push((row.clone(), halves.clone()));
        }
        Some(halves)
    };
    let engine = crate::Evaluator::load(&mut source).expect("the table loads");
    let circuit = &engine.circuit;
    let stored = stored.into_iter().map(|(row, halves)| circuit.stored_conjugate(&row, halves)).collect();
    (engine, stored)
}

#[cfg(test)]
mod replay_tests {
    use super::*;
    use crate::testing::Rng;
    use std::collections::HashSet;

    fn words(c: &Ciphertext) -> Vec<u32> {
        c.c.iter().flat_map(|half| half.iter().flat_map(|limb| limb.to_vec())).collect()
    }

    /// The value of an element of R1 at slot s = 256 (20 z + m) + a, by section 4 of the specification alone, in
    /// Z_{p^4}[sqrt 7].
    fn spec_value(x: &[i64], s: usize) -> Slot {
        let psi0 = Slot(336_188_036_121, 216_629_288_788);
        let (k, a) = (s / ROW, s % ROW);
        let (z, m) = (k / 20, k % 20);
        let e_a = if a < 128 { powm(5, a as u64, 512) } else { 512 - powm(5, (a - 128) as u64, 512) } as u128;
        let (xv, z5, z7, z11) = (
            psi0.pow(385 * e_a),
            psi0.pow(39_424 * (1u128 << (1 + 2 * (m / 10)))),
            psi0.pow(28_160 * 9u128.pow(z as u32)),
            psi0.pow(17_920 * (1u128 << (m % 10))),
        );
        let mut powers = vec![Slot(1, 0); ROW];
        for t in 1..ROW {
            powers[t] = powers[t - 1].mul(xv);
        }
        let mut sum = Slot(0, 0);
        for comp in 0..240 {
            let (pa, pb, pc) = (comp / 60, comp / 10 % 6, comp % 10);
            let unit = z5.pow(1 << pa).mul(z7.pow(3u128.pow(pb as u32))).mul(z11.pow(1 << pc));
            let mut inner = Slot(0, 0);
            for t in 0..ROW {
                let c = x[comp * ROW + t];
                if c != 0 {
                    inner = inner.add(Slot::int(c).mul(powers[t]));
                }
            }
            sum = sum.add(inner.mul(unit));
        }
        sum
    }

    fn reduced(v: Slot, e: u32) -> (u64, u64) {
        (v.0 % P.pow(e), v.1 % P.pow(e))
    }

    /// All Rows and up to three plaintexts of each other kind hold their values, by section 4 alone, at six random
    /// slots. Spots and Marks add listed slots. Rows add index 0 of each row, and 1 to 32 of the first two listed.
    #[test]
    #[ignore = "slow: evaluations at many slots"]
    fn each_constant_holds_its_values_at_its_slots() {
        let listed = model_list();
        let (engine, stored) = loaded();
        let vectors = test_vectors();
        let replay = Replay::new(&engine.circuit, &stored, &vectors, &listed);
        let mut seen: Vec<Constant> = Vec::new();
        for call in &listed.calls {
            if let Op::Lin { k, k0, .. } = &call.op {
                for c in k.iter().chain([k0]) {
                    let kind = |c: &Constant| std::mem::discriminant(c);
                    let room = matches!(c, Constant::Rows { .. })
                        || seen.iter().filter(|d| kind(d) == kind(c)).count() < 3;
                    let fresh = !matches!(c, Constant::Integer(_) | Constant::Scalar { .. })
                        && room
                        && !seen.contains(c);
                    if fresh {
                        seen.push(c.clone());
                    }
                }
            }
        }
        let mut r = Rng(9);
        let psi = Slot(0, 119_875_402_435);
        for c in &seen {
            let x = replay.coefficients(c);
            let mut slots: Vec<usize> = (0..6).map(|_| r.below(60 * ROW as u64) as usize).collect();
            let due = |s: usize| -> (u32, Slot) {
                match c {
                    Constant::Spots { e, slots } => (*e, Slot(slots.contains(&s) as u64, 0)),
                    Constant::Rows { e, rows, values, other } => {
                        let v = if rows.contains(&(s / ROW)) {
                            values.get(s % ROW).copied().unwrap_or(0)
                        } else {
                            *other
                        };
                        (*e, Slot(v, 0))
                    }
                    Constant::Marks { e, marks, scale } => {
                        let m = P.pow(*e);
                        let sum =
                            marks.iter().filter(|mark| mark.0 == s).fold(0, |sum, mark| (sum + mark.1) % m);
                        (*e, Slot(mulm(sum, scale % m, m), 0))
                    }
                    Constant::Diagonal { g, b } => {
                        let a = s % ROW;
                        (
                            FULL,
                            psi.pow(((listed.eps[a] * listed.giant[*g] * listed.along[*b][a]) % 512) as u128),
                        )
                    }
                    Constant::Delta => {
                        let z7 = Slot(336_188_036_121, 216_629_288_788)
                            .pow(28_160 * 9u128.pow((s / ROW / 20) as u32));
                        let d = (0..6).fold(Slot(0, 0), |sum, k| {
                            let term = z7.pow(3u128.pow(k));
                            if k % 2 == 0 { sum.add(term) } else { sum.sub(term) }
                        });
                        (FULL, d)
                    }
                    Constant::Seed { i, g, b } => {
                        let stream =
                            &vectors[((i * STEPS + g) * DERIVED_ROWS + b) * STREAM_LEN..][..STREAM_LEN];
                        let whole = Vec::from_iter((0..DEGREE).map(|n| {
                            let (xpow, i7) = (n % ROW, n % PART / 2560);
                            // h1 + delta h2 with integer coefficients. The unit of R1 is -1 on every component,
                            // and delta is (-1)^b on component b of Z[zeta_7] times the units of the others.
                            let (one, two) = (stream[xpow] as i64, stream[ROW + xpow] as i64);
                            -one + if i7 % 2 == 0 { two } else { -two }
                        }));
                        (1, spec_value(&whole, s))
                    }
                    _ => unreachable!(),
                }
            };
            if let Constant::Spots { slots: on, .. } = c {
                slots.extend(on.iter().take(4));
            }
            if let Constant::Marks { marks, .. } = c {
                slots.extend(marks.iter().take(4).map(|m| m.0));
            }
            if let Constant::Rows { rows, .. } = c {
                slots.extend((0..60).map(|k| k * ROW));
                slots.extend(rows.iter().take(2).flat_map(|k| (1..=32).map(move |a| k * ROW + a)));
            }
            let first_wrong = |x: &[i64]| {
                slots.iter().copied().find(|&s| {
                    let (e, want) = due(s);
                    reduced(spec_value(x, s), e) != reduced(want, e)
                })
            };
            assert_eq!(first_wrong(&x), None, "the first slot at which {c:?} fails");
            if let Some(planted) = planted(&replay, c) {
                assert!(first_wrong(&planted).is_some(), "a planted change of {c:?}");
            }
        }
        let kinds: HashSet<_> = seen.iter().map(std::mem::discriminant).collect();
        assert_eq!(kinds.len(), 6, "the list forms each kind of constant");
        let other = |c: &&Constant| matches!(c, Constant::Rows { other, .. } if *other != 0);
        assert_eq!(seen.iter().filter(other).count(), 2, "two Rows have a value on the other rows");
    }

    /// A change that the test above must see: in Rows, zero on the other rows, or else the last two unequal
    /// neighbours swapped, or else the last value dropped; in Delta, p more in one coefficient.
    fn planted(replay: &Replay, c: &Constant) -> Option<Vec<i64>> {
        match c.clone() {
            Constant::Rows { e, rows, mut values, other } => {
                match (other, (1..values.len()).rfind(|&a| values[a - 1] != values[a])) {
                    (0, Some(a)) => values.swap(a - 1, a),
                    (0, None) => values.truncate(values.len() - 1),
                    _ => {}
                }
                Some(replay.coefficients(&Constant::Rows { e, rows, values, other: 0 }))
            }
            Constant::Delta => {
                let mut x = replay.delta();
                x[0] += P as i64;
                Some(x)
            }
            _ => None,
        }
    }

    /// The digests that the Lean model states for the list.
    const CALLS: u128 = 110_975_007_313_494_324_639_488_218_276_853_265_939;
    const HEAD: u128 = 96_183_136_174_083_447_029_494_327_881_182_347_193;

    #[test]
    fn the_list_is_the_models() {
        let listed = model_list();
        assert_eq!((listed.calls_digest(), listed.head_digest()), (CALLS, HEAD));
        // Control: one changed number gives another digest.
        let mut planted = listed.clone();
        planted.calls[100].level += 1;
        assert_ne!(planted.calls_digest(), CALLS);
    }

    /// Whether two values agree within 2^-16 of the larger, or are both below 2^-200 of the scale.
    fn near(x: f64, y: f64, scale: f64) -> bool {
        (x - y).abs() <= x.abs().max(y.abs()) * 2f64.powi(-16)
            || (x.abs() + y.abs()) <= scale * 2f64.powi(-200)
    }

    /// The bounds of two ciphertexts agree at each embedding: a, b, g and e.
    fn bounds_agree(got: &Ciphertext, due: &Ciphertext) -> Result<(), String> {
        let (Some(x), Some(y)) = (&got.bound, &due.bound) else {
            return if got.bound.is_none() && due.bound.is_none() {
                Ok(())
            } else {
                Err("one bound is missing".into())
            };
        };
        let scale = y.e.iter().fold(0f64, |m, v| m.max(v.abs()));
        match (&x.foreign, &y.foreign) {
            (None, None) => {}
            (Some(fx), Some(fy)) => {
                let ((sx, cx), (sy, cy)) = (fx.parts(), fy.parts());
                if cx != cy {
                    return Err("the counts of the foreign term".into());
                }
                if let Some(j) =
                    (0..sx.len()).find(|&j| !near(sx[j], sy[j], sy.iter().fold(0f64, |m, v| m.max(*v))))
                {
                    return Err(format!("the foreign squares at {j}: {} against {}", sx[j], sy[j]));
                }
            }
            _ => return Err("one foreign term is missing".into()),
        }
        for j in 0..crate::noise::H {
            let pairs = [
                (x.a[j].re, y.a[j].re),
                (x.a[j].im, y.a[j].im),
                (x.b[j].re, y.b[j].re),
                (x.b[j].im, y.b[j].im),
                (x.g[j], y.g[j]),
                (x.e[j], y.e[j]),
            ];
            for (n, (u, v)) in pairs.into_iter().enumerate() {
                if !near(u, v, scale) {
                    return Err(format!("embedding {j}, field {n}: {u} against {v}"));
                }
            }
        }
        Ok(())
    }

    /// The outputs of the list, against those of the circuit: the words of each, or also its bound.
    fn compare(replayed: &[Ciphertext], due: &[&Ciphertext], with_bounds: bool) -> Result<(), String> {
        if replayed.len() != due.len() {
            return Err("another count of outputs".into());
        }
        for (k, (got, due)) in replayed.iter().zip(due).enumerate() {
            if (got.level, got.e) != (due.level, due.e) || words(got) != words(due) {
                return Err(format!("the words of output {k}"));
            }
            if with_bounds {
                bounds_agree(got, due).map_err(|why| format!("the bound of output {k}: {why}"))?;
            }
        }
        Ok(())
    }

    #[test]
    #[ignore = "slow: a whole block, and the list three times"]
    fn the_list_gives_the_circuits_outputs() {
        let listed = model_list();
        assert_eq!((listed.calls_digest(), listed.head_digest()), (CALLS, HEAD));
        let (engine, stored) = loaded();
        let vectors = test_vectors();
        let circuit = &engine.circuit;
        let out = circuit.evaluate(&vectors);
        let due: Vec<&Ciphertext> =
            out.nonces.iter().chain(&out.products).chain(&out.exponentials).chain([&out.one_hot]).collect();
        let replay = |listed: &Listed| Replay::new(circuit, &stored, &vectors, listed).run();
        assert_eq!(compare(&replay(&listed), &due, true), Ok(()));

        // Plants, each seen to fail: a scalar of the lift moved by one, and the last rs4 rotation under rs5.
        let mut scalar = listed.clone();
        let at = scalar
            .calls
            .iter()
            .position(|c| matches!(&c.op, Op::Lin { k, .. } if matches!(k[0], Constant::Scalar { n: 4, .. })))
            .expect("a scalar modulo pi^4");
        if let Op::Lin { k, .. } = &mut scalar.calls[at].op
            && let Constant::Scalar { k, .. } = &mut k[0]
        {
            *k = (*k + 1) % P4;
        }
        assert!(compare(&replay(&scalar), &due, false).is_err(), "a changed scalar at line {at}");
        let mut key = listed.clone();
        let (rs4, rs5) = (listed.key("rs4"), listed.key("rs5"));
        let at = key
            .calls
            .iter()
            .rposition(|c| matches!(c.op, Op::Apply { key, .. } if key == rs4))
            .expect("a rotation");
        if let Op::Apply { key, .. } = &mut key.calls[at].op {
            *key = rs5;
        }
        assert!(compare(&replay(&key), &due, false).is_err(), "another key at line {at}");
    }
}
