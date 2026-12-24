//! Lays the parts of a circuit out as rows. Each op asks for the rows that `symb` in `LimbTerms.lean` lists, over
//! columns and over *symbols*, which stand for the variables and the fresh forms. A linear row with a symbol in it
//! defines that symbol and disappears. The symbols that remain get auxiliary words. What the symbols became is the
//! advice for Lean's check.
use crate::program::*;
use prover::cx::{Cx, Part as Region, Row};
use prover::field::{kinv, kmul, F};
use std::collections::hash_map::Entry;
use std::collections::{HashMap, HashSet};
use std::mem::take;
use std::slice::from_ref as one;

/// The column that holds 1. Columns are 256 block + word, with blocks counted from the first one outside the mask zone.
pub const ONE: u32 = 168;
const SYMBOL: u32 = 1 << 28;
/// Port names from here on belong to a copy.
const PER_COPY: u32 = 100_000;
/// Virtual blocks from here on are adders.
const ADDERS: u32 = 1 << 20;

pub type Triple = [Form; 3];

/// The circuit under construction, in columns counted from the first block outside the mask zone.
pub struct Target<'a> {
    pub cx: &'a mut Cx,
    zone: u32,
}
impl<'a> Target<'a> {
    pub fn new(cx: &'a mut Cx) -> Self {
        let zone = cx.one() >> 8;
        Target { cx, zone }
    }
    fn region(repeated: bool) -> Region {
        if repeated {
            Region::Copies
        } else {
            Region::Main
        }
    }
    /// A block for a call; `cur_free` gives its words 180 to 183 to the auxiliary words.
    fn block(&mut self, repeated: bool, cur_free: bool) -> u32 {
        let b = self.cx.alloc_block(Self::region(repeated));
        if cur_free {
            self.cx.release_cur(Self::region(repeated), b);
        }
        b - self.zone
    }
    fn adder(&mut self, repeated: bool) -> u32 {
        self.cx.alloc_adder(Self::region(repeated)) - self.zone
    }
    fn word(&mut self, repeated: bool) -> u32 {
        self.cx.alloc_word(Self::region(repeated)) - 256 * self.zone
    }
    /// A sum of products over K, or over F with each element given by its three coordinates.
    fn row(&mut self, repeated: bool, over_k: bool, ps: &[(&[Form], &[Form])], c: &[Form]) {
        let join = |t: &[Form]| {
            assert!(t.iter().flatten().all(|e| e.0 < SYMBOL), "a symbol without a word");
            let term =
                |j: usize, e: &(u32, u64)| (e.0 + 256 * self.zone, F(std::array::from_fn(|i| if i == j { e.1 } else { 0 })));
            t.iter().enumerate().flat_map(|(j, f)| f.iter().map(move |e| term(j, e))).collect()
        };
        let r = Row { ps: ps.iter().map(|p| (join(p.0), join(p.1))).collect(), c: join(c) };
        self.cx.push_row(Self::region(repeated), over_k, r);
    }
    /// The first repeated block and the number of copies.
    pub fn copies(&self) -> (u32, u32) {
        let (k, first) = self.cx.copies();
        if k == 1 {
            (u32::MAX, 1)
        } else {
            (first as u32 - self.zone, k as u32)
        }
    }
}

/// Where the honest value of a word comes from.
#[derive(Clone, Copy, Debug)]
pub enum Source {
    Var { part: u16, index: u32 },
    Fresh { part: u16, reg: u32, j: u8 },
    Reg { part: u16, reg: u32 },
    Virtual(u32),
}

/// What a part's variables, blocks and fresh forms became.
#[derive(Default)]
pub struct Layout {
    pub vars: Vec<(u32, Form)>,
    pub blocks: Vec<(u32, u32)>,
    pub fresh: Vec<(u32, u32, Form)>,
    pub ports: Vec<u32>,
    /// The registers whose blocks this part fills.
    pub owned: Vec<(u32, u32)>,
}

#[derive(Default)]
pub struct Compiled {
    pub layouts: Vec<Layout>,
    /// (column, source, repeated)
    pub words: Vec<(u32, Source, bool)>,
    /// Blocks and words of the inner verifier's virtual columns.
    pub virtual_blocks: Vec<(u32, u32)>,
    pub virtual_words: Vec<(u32, u32)>,
    /// The calls that each part adds (in each copy, if it is repeated).
    pub calls: Vec<(String, usize)>,
}

pub fn add(a: &[(u32, u64)], b: &[(u32, u64)]) -> Form {
    let (mut i, mut j, mut o) = (0, 0, Vec::with_capacity(a.len() + b.len()));
    while i < a.len() && j < b.len() {
        if a[i].0 == b[j].0 {
            if a[i].1 != b[j].1 {
                o.push((a[i].0, a[i].1 ^ b[j].1));
            }
            i += 1;
            j += 1;
        } else if a[i].0 < b[j].0 {
            o.push(a[i]);
            i += 1;
        } else {
            o.push(b[j]);
            j += 1;
        }
    }
    o.extend(&a[i..]);
    o.extend(&b[j..]);
    o
}
fn scale(c: u64, a: &[(u32, u64)]) -> Form {
    match c {
        0 => vec![],
        1 => a.to_vec(),
        _ => a.iter().map(|e| (e.0, kmul(e.1, c))).collect(),
    }
}
fn constant(c: u64) -> Form {
    if c == 0 {
        vec![]
    } else {
        vec![(ONE, c)]
    }
}
fn col(c: u32) -> Form {
    vec![(c, 1)]
}
/// Sorts, and adds up the entries of one column.
fn normal(mut v: Form) -> Form {
    v.sort_unstable_by_key(|e| e.0);
    let mut o: Form = Vec::with_capacity(v.len());
    for e in v {
        match o.last_mut() {
            Some(l) if l.0 == e.0 => l.1 ^= e.1,
            _ => o.push(e),
        }
    }
    o.retain(|e| e.1 != 0);
    o
}

/// Coordinate `j` of a sum of products in F, as products in K (`fx` in Lean), without the empty ones.
fn coordinate(j: usize, ps: &[(Triple, Triple)]) -> Vec<(Form, Form)> {
    let mut o = vec![];
    for ([a, b, c], [d, e, f]) in ps {
        let q = match j {
            0 => [(a, d.clone()), (b, f.clone()), (c, e.clone())],
            1 => [(a, e.clone()), (b, add(d, f)), (c, add(e, f))],
            _ => [(a, f.clone()), (b, e.clone()), (c, add(d, f))],
        };
        o.extend(q.into_iter().filter(|p| !p.0.is_empty() && !p.1.is_empty()).map(|p| (p.0.clone(), p.1)));
    }
    o
}

struct Symbol {
    /// Must stay a single column.
    column: bool,
    uses: u32,
    is: Option<Form>,
    source: Source,
}

struct Pass<'a, 'b> {
    t: &'a mut Target<'b>,
    parts: &'a [Part],
    repeated: bool,
    symbols: Vec<Symbol>,
    linear: Vec<Form>,
    products: Vec<RawRow>,
    wide: Vec<(Vec<(Triple, Triple)>, Triple)>,
    shared: HashMap<(Code, Vec<Form>), (Vec<Form>, u32, Vec<Form>)>,
    /// Named ports that are not columns yet.
    names: HashMap<u32, Form>,
    virt_block: HashMap<u32, u32>,
    virt_word: HashMap<u32, Form>,
    cur_free: HashSet<u32>,
    /// (word, rest of a linear row) to the blocks that have such a row: finds the block of a call that is laid out already.
    wired: HashMap<(u32, Form), Vec<u32>>,
    missed: usize,
    /// The hash call behind a named port, as (part, register); and the blocks of the calls laid out so far.
    hashed: HashMap<u32, (usize, u32)>,
    placed: HashMap<(usize, u32), u32>,
}

/// The call whose output register `r` is, or is set equal to without a condition.
fn producer(p: &Part, r: u32) -> Option<u32> {
    match p.codes[r as usize] {
        Code::Out(_) => Some(p.args(r as usize)[0]).filter(|&c| matches!(p.codes[c as usize], Code::Call { .. })),
        Code::Var(_) => p.zeros.iter().find_map(|&z| match (p.codes[z as usize], p.args(z as usize)) {
            (Code::Gate, &[x, g]) if p.codes[g as usize] == Code::Cst(1) && p.codes[x as usize] == Code::Xor => {
                match *p.args(x as usize) {
                    [a, b] if a == r && matches!(p.codes[b as usize], Code::Out(_)) => producer(p, b),
                    _ => None,
                }
            }
            _ => None,
        }),
        _ => None,
    }
}

impl Pass<'_, '_> {
    fn symbol(&mut self, column: bool, source: Source) -> Form {
        self.symbols.push(Symbol { column, uses: 0, is: None, source });
        col(SYMBOL + self.symbols.len() as u32 - 1)
    }
    /// Is f a symbol that is not defined yet?
    fn open(&self, f: &Form) -> bool {
        matches!(f[..], [(s, 1)] if s >= SYMBOL && self.symbols[(s - SYMBOL) as usize].is.is_none())
    }
    fn virt(&mut self, c: u32) -> Form {
        if c == ONE {
            return col(ONE);
        }
        let (b, j) = (c >> 8, c & 255);
        if j < 193 {
            let free = self.cur_free.contains(&b);
            let t = &mut *self.t;
            let r = *self.virt_block.entry(b).or_insert_with(|| if b >= ADDERS { t.adder(false) } else { t.block(false, free) });
            return col(256 * r + j);
        }
        if !self.virt_word.contains_key(&c) {
            let s = self.symbol(true, Source::Virtual(c));
            self.virt_word.insert(c, s);
        }
        self.virt_word[&c].clone()
    }
    fn virt_form(&mut self, f: &Form) -> Form {
        normal(f.iter().map(|e| (self.virt(e.0)[0].0, e.1)).collect())
    }
    fn lin(&mut self, f: Form) {
        if !f.is_empty() {
            self.linear.push(f);
        }
    }
    fn product(&mut self, ps: Vec<(Form, Form)>, c: Form) {
        self.products.push((ps, c));
    }

    /// The rows of an inner verifier's calls. Three rows that are the coordinates of one product in F become that product.
    fn raw_rows(&mut self, p: &Part) {
        let rows: Vec<RawRow> = (p.rows.iter())
            .map(|(ps, c)| (ps.iter().map(|(a, b)| (self.virt_form(a), self.virt_form(b))).collect(), self.virt_form(c)))
            .collect();
        for &b in &p.blocks {
            if b >= ADDERS {
                self.virt(256 * b + 188);
            }
        }
        let mut i = 0;
        while i < rows.len() {
            let (ps, c) = &rows[i];
            if ps.is_empty() {
                if c.len() <= 12 {
                    for (k, e) in c.iter().enumerate().filter(|(_, e)| e.1 == 1 && e.0 < SYMBOL && e.0 != ONE) {
                        let mut rest = c.clone();
                        rest.remove(k);
                        self.wired.entry((e.0 & 255, rest)).or_default().push(e.0 >> 8);
                    }
                }
                self.lin(c.clone());
            } else if ps.len() == 3 && i + 2 < rows.len() {
                let f = vec![(
                    [ps[0].0.clone(), ps[1].0.clone(), ps[2].0.clone()],
                    [ps[0].1.clone(), ps[2].1.clone(), ps[1].1.clone()],
                )];
                let live =
                    |q: &[(Form, Form)]| q.iter().filter(|p| !p.0.is_empty() && !p.1.is_empty()).cloned().collect::<Vec<_>>();
                assert!((1..3).all(|j| coordinate(j, &f) == live(&rows[i + j].0)), "three products that are no coordinate");
                self.wide.push((f, [c.clone(), rows[i + 1].1.clone(), rows[i + 2].1.clone()]));
                i += 2;
            } else {
                self.product(ps.clone(), c.clone());
            }
            i += 1;
        }
    }

    /// The block on which most of the wires (word, form) are rows already.
    fn find_block(&self, wires: &[(u32, Form)]) -> Option<u32> {
        let mut votes: HashMap<u32, u32> = HashMap::new();
        for (j, f) in wires {
            if let [(c, 1)] = f[..] {
                if c < SYMBOL && c & 255 == *j && c != ONE {
                    *votes.entry(c >> 8).or_default() += 2;
                }
            }
            if let Some(l) = self.wired.get(&(*j, f.clone())).filter(|l| l.len() <= 64) {
                l.iter().for_each(|&b| *votes.entry(b).or_default() += if *j == 166 { 64 } else { 1 });
            }
        }
        votes.into_iter().max_by_key(|&(b, n)| (n, b)).map(|x| x.0)
    }

    fn part(&mut self, index: usize, ports: &HashMap<u32, u32>) -> Layout {
        let parts = self.parts;
        let p = &parts[index];
        let part = index as u16;
        let mut lay = Layout::default();
        if p.kind == Kind::Calls {
            self.raw_rows(p);
            return lay;
        }
        assert!(p.loose_selector().is_none(), "part {}: a selector that need not be a bit", p.name);
        // a wide block keeps the upper half of the output elsewhere
        let high = p.codes.iter().any(|c| matches!(c, Code::Call { high: true, .. }));
        assert!(!(high && self.t.cx.wide()), "part {}: an upper half in a wide circuit", p.name);
        // two parts that open one digest at a port share the calls of that hash
        let mut twin: HashMap<u32, u32> = HashMap::new();
        for &(r, name) in p.ports.iter().filter(|_| p.kind == Kind::Relation) {
            let Some(mut mine) = producer(p, r) else { continue };
            let (other, mut theirs) = *self.hashed.entry(name).or_insert((index, mine));
            while other != index && p.codes[mine as usize] == parts[other].codes[theirs as usize] {
                twin.insert(mine, self.placed[&(other, theirs)]);
                match (producer(p, p.args(mine as usize)[1]), producer(&parts[other], parts[other].args(theirs as usize)[1])) {
                    (Some(a), Some(b)) => (mine, theirs) = (a, b),
                    _ => break,
                }
            }
        }
        let mut vars: HashMap<u32, Form> = HashMap::new();
        let mut vals: Vec<Vec<Form>> = Vec::with_capacity(p.codes.len());
        for (r, &code) in p.codes.iter().enumerate() {
            let reg = r as u32;
            if let Code::Out(j) = code {
                let v = vals[p.args(r)[0] as usize].get(j as usize).cloned().unwrap_or_default();
                vals.push(vec![v]);
                continue;
            }
            let x: Vec<Form> = p.args(r).iter().map(|&a| vals[a as usize].first().cloned().unwrap_or_default()).collect();
            let g = |i: usize| x.get(i).cloned().unwrap_or_default();
            let mut var = |s: &mut Self, i: u32| {
                let f = vars.entry(i).or_insert_with(|| {
                    if p.kind == Kind::Relation {
                        s.symbol(false, Source::Var { part, index: i })
                    } else {
                        s.virt(i)
                    }
                });
                f.clone()
            };
            // ops that need no fresh form and no block
            let plain = match code {
                Code::Var(i) => Some(var(self, i)),
                Code::Bit(i) => {
                    let v = var(self, i);
                    self.product(vec![(v.clone(), v.clone())], v.clone());
                    Some(v)
                }
                Code::Bit1(i) => {
                    let v = var(self, i);
                    let s = scale(SELECT_1, &v);
                    self.product(vec![(s.clone(), add(&s, &constant(SELECT_1)))], vec![]);
                    Some(v)
                }
                Code::Cst(c) => Some(constant(c)),
                Code::Xor => match (&x[..], p.args(r)) {
                    // a choice y + b (x + y) is named itself, in place of the product, so that chains of choices stay short
                    ([y, f], &[_, a]) if p.codes[a as usize] == Code::Gate && !y.is_empty() && self.open(f) => {
                        let z = self.symbol(false, Source::Reg { part, reg });
                        self.symbols[(f[0].0 - SYMBOL) as usize].is = Some(add(y, &z));
                        Some(z)
                    }
                    ([y, f], _) => Some(add(y, f)),
                    _ => Some(normal(x.concat())),
                },
                Code::Scale(c) => Some(scale(c, &x[0])),
                Code::Not => Some(add(&constant(1), &x[0])),
                _ => None,
            };
            if let Some(v) = plain {
                vals.push(vec![v]);
                continue;
            }
            let digits = if let Code::Digits(i) = code { vec![var(self, i), var(self, i + 1), var(self, i + 2)] } else { vec![] };
            let key = (code, if digits.is_empty() { x.clone() } else { digits.clone() });
            // an op on the same forms as an earlier one shares its rows; a copy of one form is a name, and is not shared
            if let Some((v, b, f)) = self.shared.get(&key) {
                lay.blocks.push((reg, *b));
                self.placed.insert((index, reg), *b);
                lay.fresh.extend(f.iter().enumerate().filter(|e| !e.1.is_empty()).map(|(j, f)| (reg, j as u32, f.clone())));
                vals.push(v.clone());
                continue;
            }
            let range = match code {
                Code::Dot | Code::Gate | Code::Test(_) => 0..1,
                Code::IsZero => 0..2,
                Code::FDot => 0..3,
                Code::Bits => 0..64,
                Code::Digits(_) => 5..7,
                _ => 0..0,
            };
            let mut f: Vec<Form> = vec![vec![]; range.start];
            f.extend(range.map(|j| self.symbol(false, Source::Fresh { part, reg, j: j as u8 })));
            // wires (word, form) of the ops that take a block
            let run = |word: u32, from: usize, n: usize| (0..n).map(|i| (word + i as u32, g(from + i))).collect::<Vec<_>>();
            let ctl = |len: u8, flags: u8, bits: u64, rest: Form| (167, add(&constant(control(len, flags, bits)), &rest));
            let wires: Vec<(u32, Form)> = match code {
                Code::Call { len, flags, high } => {
                    [vec![ctl(len, flags, 1 | (high as u64) << 7, vec![])], run(166, 0, 1), run(176, 1, 4), run(168, 5, 8)]
                        .concat()
                }
                Code::Node(flags) => {
                    [vec![ctl(64, flags, 0x19, scale(SELECT_SIDE, &x[5]))], run(166, 0, 1), run(176, 1, 4), run(180, 6, 4)]
                        .concat()
                }
                Code::Tri(flags) => {
                    let s = add(&scale(SELECT_1, &x[13]), &scale(SELECT_2, &x[14]));
                    [vec![ctl(64, flags, 7, s)], run(166, 0, 1), run(176, 1, 4), run(168, 5, 8)].concat()
                }
                Code::Alu | Code::And => run(188, 0, 2),
                Code::Test(j) => vec![(188, g(0)), (189, constant(1 << j)), (192, scale(1 << j, &f[0]))],
                _ => vec![],
            };
            let mut b = 0;
            if !wires.is_empty() {
                let found = if p.kind == Kind::Whole { self.find_block(&wires) } else { twin.get(&reg).copied() };
                self.missed += (p.kind == Kind::Whole && found.is_none()) as usize;
                b = found.unwrap_or_else(|| {
                    let b = match code {
                        Code::Alu | Code::And | Code::Test(_) => self.t.adder(self.repeated),
                        _ => self.t.block(self.repeated, matches!(code, Code::Call { high: false, .. })),
                    };
                    lay.owned.push((reg, b));
                    b
                });
                lay.blocks.push((reg, b));
                self.placed.insert((index, reg), b);
                for (j, w) in &wires {
                    self.lin(add(&col(256 * b + j), w));
                }
            }
            let cols = |w: u32, n: u32| (0..n).map(|i| col(256 * b + w + i)).collect::<Vec<_>>();
            let v: Vec<Form> = match code {
                Code::Dot => {
                    let last = if x.len() % 2 == 1 { x[x.len() - 1].clone() } else { vec![] };
                    let ps: Vec<_> = x.chunks_exact(2).map(|q| (q[0].clone(), q[1].clone())).collect();
                    self.product(ps, add(&f[0], &last));
                    f.clone()
                }
                Code::Gate => {
                    self.product(vec![(g(1), g(0))], f[0].clone());
                    f.clone()
                }
                Code::IsZero => {
                    self.product(vec![(g(0), f[1].clone())], add(&constant(1), &f[0]));
                    self.product(vec![(g(0), f[0].clone())], vec![]);
                    vec![f[0].clone()]
                }
                Code::Test(_) => f.clone(),
                Code::Call { high, .. } => [cols(184, 4), cols(180, 4 * high as u32)].concat(),
                Code::Tri(_) => [cols(184, 4), cols(180, 4)].concat(),
                Code::Node(_) => {
                    for i in 0..4 {
                        let s = vec![(256 * b + 168 + i, 1), (256 * b + 172 + i, 1), (256 * b + 180 + i, 1)];
                        self.lin(add(&s, &x[10 + i as usize]));
                    }
                    cols(184, 4)
                }
                Code::Alu => {
                    let carry = add(&col(256 * b + 191), &scale(2, &g(2)));
                    self.product(vec![(carry.clone(), carry.clone())], carry.clone());
                    vec![(188..191).map(|j| (256 * b + j, 1)).collect(), carry, col(256 * b + 192)]
                }
                Code::And => cols(192, 1),
                Code::FDot => {
                    let n = x.len() / 6 * 6;
                    let t = |q: &[Form]| [q[0].clone(), q[1].clone(), q[2].clone()];
                    let ps = x[..n].chunks(6).map(|q| (t(q), t(&q[3..]))).collect();
                    self.wide.push((ps, [0, 1, 2].map(|j| add(&f[j], &g(n + j)))));
                    f.clone()
                }
                Code::Bits => {
                    let sum = normal((0..64).map(|j| (f[j][0].0, 1u64 << j)).collect());
                    self.lin(add(&sum, &x[0]));
                    f.iter().for_each(|f| self.products.push((vec![(f.clone(), f.clone())], f.clone())));
                    f.clone()
                }
                Code::Digits(_) => {
                    let ([p, q, u], a, s) = ([0, 1, 2].map(|i| &digits[i]), &f[5], &f[6]);
                    let z = [p.clone(), q.clone(), u.clone()];
                    self.wide.push((vec![(z.clone(), z)], [p.clone(), u.clone(), add(q, u)]));
                    self.product(vec![(q.clone(), scale(SELECT_1, u))], scale(SELECT_1, s));
                    let c = add(&scale(SELECT_1, &add(p, a)), &scale(SELECT_2, s));
                    self.product(vec![(add(p, &constant(5)), scale(SELECT_1, s))], c);
                    vec![p.clone(), q.clone(), u.clone(), add(&add(u, s), &add(p, a)), add(q, s), a.clone(), s.clone()]
                }
                _ => panic!("part {}: no rows for {code:?}", p.name),
            };
            lay.fresh.extend(f.iter().enumerate().filter(|e| !e.1.is_empty()).map(|(j, f)| (reg, j as u32, f.clone())));
            if !(code == Code::Dot && x.len() == 1) {
                self.shared.insert(key, (v.clone(), b, f));
            }
            vals.push(v);
        }
        for &z in &p.zeros {
            self.lin(vals[z as usize][0].clone());
        }
        for (i, &r) in p.public.iter().enumerate() {
            self.lin(add(&col(169 + i as u32), &vals[r as usize][0]));
        }
        for &(r, name) in &p.ports {
            let c = match ports.get(&name) {
                Some(&c) => col(c),
                None => match self.names.entry(name) {
                    Entry::Occupied(e) => e.get().clone(),
                    Entry::Vacant(e) => {
                        self.symbols.push(Symbol { column: true, uses: 0, is: None, source: Source::Reg { part, reg: r } });
                        e.insert(col(SYMBOL + self.symbols.len() as u32 - 1)).clone()
                    }
                },
            };
            lay.ports.push(c[0].0);
            self.lin(add(&c, &vals[r as usize][0]));
        }
        lay.vars = vars.into_iter().collect();
        lay.vars.sort();
        lay
    }

    /// Replaces the defined symbols in a form.
    fn resolve(&mut self, f: &mut Form) {
        if !f.iter().any(|e| e.0 >= SYMBOL && self.symbols[(e.0 - SYMBOL) as usize].is.is_some()) {
            return;
        }
        let mut o = Vec::with_capacity(f.len() + 4);
        for &(s, c) in f.iter() {
            match if s >= SYMBOL { self.symbols[(s - SYMBOL) as usize].is.take() } else { None } {
                Some(mut d) => {
                    self.resolve(&mut d);
                    o.extend(d.iter().map(|e| (e.0, if c == 1 { e.1 } else { kmul(e.1, c) })));
                    self.symbols[(s - SYMBOL) as usize].is = Some(d);
                }
                None => o.push((s, c)),
            }
        }
        *f = normal(o);
    }
    /// Uses the resolved relation f = 0 to define one of its symbols, if the forms that use it grow by little.
    fn eliminate(&mut self, f: &Form, slack: usize) -> bool {
        let alias = f.len() == 2 && f[0].1 == f[1].1 && f[0].0 != ONE;
        let sym = |e: &(u32, u64)| &self.symbols[(e.0 - SYMBOL) as usize];
        let best = (f.iter().filter(|e| e.0 >= SYMBOL && (alias || !sym(e).column))).min_by_key(|e| (sym(e).column, sym(e).uses));
        let Some(&(s, c)) = best else { return false };
        let uses = sym(&(s, c)).uses as usize;
        if f.len() > 2 && uses.saturating_sub(1) * (f.len() - 2) > f.len() + slack {
            return false;
        }
        let rest: Form = f.iter().filter(|e| e.0 != s).cloned().collect();
        for e in rest.iter().filter(|e| e.0 >= SYMBOL) {
            self.symbols[(e.0 - SYMBOL) as usize].uses += uses.saturating_sub(2) as u32;
        }
        self.symbols[(s - SYMBOL) as usize].is = Some(scale(if c == 1 { 1 } else { kinv(c) }, &rest));
        true
    }

    fn simplify(&mut self) {
        let (mut linear, mut products, mut wide) = (take(&mut self.linear), take(&mut self.products), take(&mut self.wide));
        linear.iter_mut().for_each(|f| self.resolve(f));
        products
            .iter_mut()
            .for_each(|(ps, c)| ps.iter_mut().flat_map(|p| [&mut p.0, &mut p.1]).chain([c]).for_each(|f| self.resolve(f)));
        wide.iter_mut().for_each(|(ps, c)| {
            ps.iter_mut().flat_map(|p| p.0.iter_mut().chain(&mut p.1)).chain(c).for_each(|f| self.resolve(f))
        });
        (self.linear, self.products, self.wide) = (linear, products, wide);
        let mut uses = vec![0u32; self.symbols.len()];
        let mut count = |f: &Form| f.iter().filter(|e| e.0 >= SYMBOL).for_each(|e| uses[(e.0 - SYMBOL) as usize] += 1);
        self.linear.iter().for_each(&mut count);
        for (ps, c) in &self.products {
            ps.iter().flat_map(|p| [&p.0, &p.1]).chain([c]).for_each(&mut count);
        }
        for (ps, c) in &self.wide {
            ps.iter().flat_map(|p| p.0.iter().chain(&p.1)).chain(c).for_each(&mut count);
        }
        self.symbols.iter_mut().zip(uses).for_each(|(s, n)| s.uses = n);
        for round in 0.. {
            let mut moved = 0;
            // short rows first: zeros, names and wires
            for (longest, slack) in [(1, 0), (2, 0), (3, 4), (usize::MAX, if round == 0 { 4 } else { 16 })] {
                let rows = take(&mut self.linear);
                for mut f in rows {
                    self.resolve(&mut f);
                    if f.is_empty() {
                        continue;
                    }
                    if f.len() <= longest && self.eliminate(&f, slack) {
                        moved += 1;
                    } else {
                        self.linear.push(f);
                    }
                }
            }
            let mut seen: HashMap<Vec<(Form, Form)>, Form> = HashMap::new();
            for (mut ps, mut c) in take(&mut self.products) {
                ps.iter_mut().for_each(|p| {
                    self.resolve(&mut p.0);
                    self.resolve(&mut p.1)
                });
                self.resolve(&mut c);
                ps.retain(|p| !p.0.is_empty() && !p.1.is_empty());
                if ps.is_empty() {
                    moved += !c.is_empty() as usize;
                    self.lin(c);
                    continue;
                }
                // a product with a constant is a linear relation, and so are two rows with the same products
                if let [(a, b)] = &ps[..] {
                    let k = |f: &Form| if let [(ONE, k)] = f[..] { Some(k) } else { None };
                    if let Some(l) = k(a).map(|k| scale(k, b)).or_else(|| k(b).map(|k| scale(k, a))) {
                        let l = add(&l, &c);
                        moved += (!l.is_empty() && self.eliminate(&l, 16)) as usize;
                    }
                }
                match seen.entry(ps.clone()) {
                    Entry::Occupied(e) => {
                        let mut l = add(e.get(), &c);
                        self.resolve(&mut l);
                        if l.is_empty() || self.eliminate(&l, 16) {
                            moved += 1;
                            continue;
                        }
                    }
                    Entry::Vacant(e) => drop(e.insert(c.clone())),
                }
                self.products.push((ps, c));
            }
            let mut seen: HashMap<Vec<(Triple, Triple)>, Triple> = HashMap::new();
            for (mut ps, mut c) in take(&mut self.wide) {
                ps.iter_mut().flat_map(|p| p.0.iter_mut().chain(&mut p.1)).chain(&mut c).for_each(|f| self.resolve(f));
                ps.retain(|p| p.0.iter().any(|f| !f.is_empty()) && p.1.iter().any(|f| !f.is_empty()));
                let live: Vec<_> = (0..3).map(|j| coordinate(j, &ps)).collect();
                if live.iter().filter(|l| !l.is_empty()).count() <= 1 {
                    moved += 1;
                    self.products.extend(live.into_iter().zip(c));
                    continue;
                }
                for j in (0..3).filter(|&j| live[j].is_empty()) {
                    let mut l = c[j].clone();
                    self.resolve(&mut l);
                    moved += (!l.is_empty() && self.eliminate(&l, 4)) as usize;
                }
                match seen.entry(ps.clone()) {
                    Entry::Occupied(e) => {
                        let old = e.get().clone();
                        let same = (0..3).filter(|&j| {
                            let mut l = add(&old[j], &c[j]);
                            self.resolve(&mut l);
                            l.is_empty() || self.eliminate(&l, 16)
                        });
                        if same.count() == 3 {
                            moved += 1;
                            continue;
                        }
                    }
                    Entry::Vacant(e) => drop(e.insert(c.clone())),
                }
                self.wide.push((ps, c));
            }
            if moved == 0 {
                break;
            }
        }
    }

    /// Gives a word to every symbol that some row, port or virtual column still reads; the others become zero.
    fn place(&mut self, out: &mut Compiled) {
        let mut live = vec![false; self.symbols.len()];
        let mut mark = |f: &Form| f.iter().filter(|e| e.0 >= SYMBOL).for_each(|e| live[(e.0 - SYMBOL) as usize] = true);
        self.linear.iter().for_each(&mut mark);
        self.products.iter().for_each(|(ps, c)| ps.iter().flat_map(|p| [&p.0, &p.1]).chain([c]).for_each(&mut mark));
        self.wide.iter().for_each(|(ps, c)| ps.iter().flat_map(|p| p.0.iter().chain(&p.1)).chain(c).for_each(&mut mark));
        for s in 0..live.len() {
            if self.symbols[s].column {
                let mut f = col(SYMBOL + s as u32);
                self.resolve(&mut f);
                f.iter().filter(|e| e.0 >= SYMBOL).for_each(|e| live[(e.0 - SYMBOL) as usize] = true);
            }
        }
        for s in 0..live.len() {
            if self.symbols[s].is.is_none() {
                let c = live[s].then(|| self.t.word(self.repeated));
                out.words.extend(c.map(|c| (c, self.symbols[s].source, self.repeated)));
                self.symbols[s].is = Some(c.map(col).unwrap_or_default());
            }
        }
    }

    /// Hands the rows to the circuit.
    fn emit(&mut self) {
        let rep = self.repeated;
        let mut seen: HashSet<RawRow> = HashSet::new();
        for (mut ps, mut c) in take(&mut self.wide) {
            ps.iter_mut().flat_map(|p| p.0.iter_mut().chain(&mut p.1)).chain(&mut c).for_each(|f| self.resolve(f));
            if (0..3).filter(|&j| seen.insert((coordinate(j, &ps), c[j].clone()))).count() > 0 {
                self.t.row(rep, false, &ps.iter().map(|p| (&p.0[..], &p.1[..])).collect::<Vec<_>>(), &c);
            }
        }
        let linear = take(&mut self.linear).into_iter().map(|f| (vec![], f));
        let mut rows = vec![];
        for (mut ps, mut c) in linear.chain(take(&mut self.products)) {
            ps.iter_mut().flat_map(|p| [&mut p.0, &mut p.1]).chain([&mut c]).for_each(|f| self.resolve(f));
            if (!ps.is_empty() || !c.is_empty()) && seen.insert((ps.clone(), c.clone())) {
                rows.push(Some((ps, c)));
            }
        }
        // up to three sums of products with the same left factors, or the same right ones, are the coordinates of one sum over F
        for side in 0..2 {
            let mut open: HashMap<Vec<Form>, Vec<usize>> = HashMap::new();
            for (i, (ps, _)) in rows.iter().enumerate().filter_map(|(i, r)| Some((i, r.as_ref().filter(|r| r.0.len() > 1)?))) {
                open.entry(ps.iter().map(|p| [&p.0, &p.1][side].clone()).collect()).or_default().push(i);
            }
            let mut groups: Vec<_> = open.values().flat_map(|g| g.chunks(3)).filter(|g| g.len() > 1).collect();
            groups.sort();
            for g in groups {
                let g: Vec<RawRow> = g.iter().map(|&i| rows[i].take().unwrap()).collect();
                let other: Vec<Vec<Form>> =
                    (0..g[0].0.len()).map(|k| g.iter().map(|r| [&r.0[k].1, &r.0[k].0][side].clone()).collect()).collect();
                let pair =
                    |k: usize| if side == 0 { (one(&g[0].0[k].0), &other[k][..]) } else { (&other[k][..], one(&g[0].0[k].1)) };
                self.t.row(
                    rep,
                    false,
                    &(0..other.len()).map(pair).collect::<Vec<_>>(),
                    &g.iter().map(|r| r.1.clone()).collect::<Vec<_>>(),
                );
            }
        }
        for (ps, c) in rows.into_iter().flatten() {
            self.t.row(rep, true, &ps.iter().map(|p| (one(&p.0), one(&p.1))).collect::<Vec<_>>(), one(&c));
        }
    }
}

/// Moves the blocks from `first` on by `j`.
pub fn shift(c: u32, first: u32, j: u32) -> u32 {
    if c >> 8 >= first {
        c + 256 * j
    } else {
        c
    }
}

/// `frame` lists the columns of the frame's ports.
pub fn compile(t: &mut Target, parts: &[Part], frame: &[u32]) -> Compiled {
    let mut out = Compiled { layouts: parts.iter().map(|_| Layout::default()).collect(), ..Default::default() };
    let mut ports: HashMap<u32, u32> = frame.iter().enumerate().map(|(i, &c)| (i as u32, c)).collect();
    let (first, copies) = t.copies();
    // a port that repeated parts share with the rest lies outside the copies
    for (i, p) in parts.iter().enumerate().filter(|p| p.1.repeated) {
        for &(_, name) in p.ports.iter().filter(|q| q.1 < PER_COPY) {
            let owner = parts
                .iter()
                .enumerate()
                .filter(|q| !q.1.repeated)
                .find_map(|(k, q)| Some((k, q.ports.iter().find(|x| x.1 == name)?.0)));
            ports.entry(name).or_insert_with(|| {
                let (k, reg) = owner.unwrap_or_else(|| panic!("port {name} of part {i} has no owner"));
                let c = t.word(false);
                out.words.push((c, Source::Reg { part: k as u16, reg }, false));
                c
            });
        }
    }
    for repeated in [true, false] {
        let mut pass = Pass {
            t: &mut *t,
            parts,
            repeated,
            symbols: vec![],
            linear: vec![],
            products: vec![],
            wide: vec![],
            shared: HashMap::new(),
            names: HashMap::new(),
            virt_block: HashMap::new(),
            virt_word: HashMap::new(),
            cur_free: HashSet::new(),
            wired: HashMap::new(),
            missed: 0,
            hashed: HashMap::new(),
            placed: HashMap::new(),
        };
        let mine: Vec<usize> = (0..parts.len()).filter(|&i| parts[i].repeated == repeated).collect();
        if mine.is_empty() {
            continue;
        }
        pass.cur_free = free_cur(parts);
        for &i in &mine {
            out.layouts[i] = pass.part(i, &ports);
        }
        pass.simplify();
        pass.place(&mut out);
        pass.emit();
        for &i in &mine {
            let l = &mut out.layouts[i];
            l.vars.iter_mut().for_each(|v| pass.resolve(&mut v.1));
            l.fresh.iter_mut().for_each(|v| pass.resolve(&mut v.2));
            for c in &mut l.ports {
                let mut f = col(*c);
                pass.resolve(&mut f);
                *c = f[0].0;
            }
        }
        for (name, mut f) in take(&mut pass.names) {
            pass.resolve(&mut f);
            for j in 0..if repeated { copies } else { 1 } {
                ports.insert(name + PER_COPY * j, shift(f[0].0, first, j));
            }
        }
        out.virtual_blocks.extend(pass.virt_block.iter().map(|(&a, &b)| (a, b)));
        for (c, mut f) in take(&mut pass.virt_word) {
            pass.resolve(&mut f);
            out.virtual_words.push((c, f[0].0));
        }
        assert!(pass.missed == 0, "calls of the inner verifier were not found");
        for &i in &mine {
            let (p, l) = (&parts[i], &out.layouts[i]);
            let adders =
                l.owned.iter().filter(|o| matches!(p.codes[o.0 as usize], Code::Alu | Code::And | Code::Test(_))).count();
            let n = if p.kind == Kind::Calls {
                pass.virt_block.keys().filter(|&&b| b < ADDERS).count()
            } else {
                l.owned.len() - adders
            };
            out.calls.push((p.name.clone(), n));
        }
    }
    out.virtual_blocks.sort();
    out.virtual_words.sort();
    out
}

/// The virtual blocks whose words 180 to 183 are free: no selector, no upper half of the output, and nothing reads them.
fn free_cur(parts: &[Part]) -> HashSet<u32> {
    let (mut plain, mut read) = (HashSet::new(), HashSet::new());
    for p in parts.iter().filter(|p| p.kind != Kind::Relation) {
        let rows = p.rows.iter().flat_map(|(ps, c)| ps.iter().flat_map(|q| [&q.0, &q.1]).chain([c])).flatten().map(|e| e.0);
        let vars = p.codes.iter().filter_map(|c| if let Code::Var(i) = c { Some(*i) } else { None });
        read.extend(rows.chain(vars).filter(|c| (180..184).contains(&(c & 255))).map(|c| c >> 8));
        for (ps, c) in &p.rows {
            if let ([], [(x, 1), (ONE, k)] | [(ONE, k), (x, 1)]) = (&ps[..], &c[..]) {
                if x & 255 == 167 && k >> 57 == 0 {
                    plain.insert(x >> 8);
                }
            }
        }
    }
    &plain - &read
}
