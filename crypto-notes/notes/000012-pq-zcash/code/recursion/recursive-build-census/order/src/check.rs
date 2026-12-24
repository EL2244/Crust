//! The five rules, tested on a circuit file with no advice.
use crate::format::*;
use crate::system::*;
use std::collections::{BTreeMap, HashMap, HashSet};

const START: u64 = 1;
const END: u64 = 2;
const PARENT: u64 = 4;
const ROOT: u64 = 8;
const KEYED: u64 = 16;
const NEVER: u32 = u32::MAX;
/// Times: step n of a child is n, step n of the fold is FOLD + n, and the circuit's own statement comes last.
const FOLD: u32 = 1000;
const LAST: u32 = 2000;

type Quad = [Val; 4];
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
enum Key {
    Tree(usize, u64),
    Step(usize, u64),
    Named(usize),
}
struct Call {
    u: usize,
    t: Val,
    len: usize,
    flags: u64,
    /// fixed select bits, and words that switch select bits
    sel: u64,
    switch: Vec<(u32, u64)>,
    cv: Quad,
    m: [Val; 8],
    cur: Quad,
    out: Quad,
    hi: Option<Quad>,
    key: Option<Key>,
}
struct Message {
    key: Key,
    blocks: Vec<usize>,
    root: usize,
    more: Vec<usize>,
    words: Vec<Val>,
}
#[derive(Default)]
pub struct Report {
    pub faults: BTreeMap<String, (usize, String)>,
    pub calls: [usize; 5],
    pub children: Vec<(&'static str, usize, usize)>,
    pub fold: Option<(usize, usize)>,
    pub hints: usize,
    /// the inputs of the calls that verify and fold children, apart from the outputs in headers
    pub inputs: HashSet<u32>,
    /// for planting faults: the digest of a child's first step, the upper half of its output, a word that it hashes,
    /// a challenge, a hash key, a word that gives index bits, and an input of the application
    pub silent: Option<u32>,
    pub upper: Option<u32>,
    pub early: Option<u32>,
    pub challenge: Option<u32>,
    pub key: Option<u32>,
    pub test: Option<u32>,
    pub plain: Option<u32>,
}
impl Report {
    fn fault(&mut self, rule: usize, what: &str, at: impl std::fmt::Debug) {
        self.faults.entry(format!("rule {rule}: {what}")).or_insert((0, format!("{at:?}"))).0 += 1;
    }
}
fn quad(v: &[Val]) -> Quad {
    v[..4].try_into().unwrap()
}
fn fixed(d: Digest) -> Quad {
    d.map(|x| (0, x))
}
fn form(v: Val, c: u64) -> Form {
    let mut f = vec![(0, [kmul(v.1, c), 0, 0])];
    if v.0 != 0 {
        f.push((v.0, [c, 0, 0]));
    }
    tidy(&mut f);
    f
}
fn sum(fs: &[Form]) -> Form {
    let mut f = fs.concat();
    tidy(&mut f);
    f
}

pub fn check(c: &Circuit) -> Report {
    let mut r = Report::default();
    let n = 1 + c.cap * c.cw;
    let mut used = vec![false; n];
    c.eqs.iter().flat_map(|e| e.words()).for_each(|w| used[w as usize] = true);
    let mut cl = Classes::new(n);
    let input = |u: usize, i: usize| c.word(u, if i < 4 { 176 + i } else { 164 + i });
    // a fixed select bit makes a piece of the input equal to its piece of cur
    let eqs = cl.reduce(c.eqs.clone(), |cl| {
        let mut changed = false;
        for u in c.zb + 1..c.cap {
            if let (0, lf) = cl.find(c.word(u, 167)) {
                for i in (0..12).filter(|i| lf >> (57 + i / 2) & 1 == 1) {
                    let (a, b) = (cl.find(input(u, i)), cl.find(c.word(u, 180 + i % 4)));
                    changed |= cl.join(a, b);
                }
            }
        }
        changed
    });
    let mut near: Vec<Vec<u32>> = vec![vec![]; n];
    let mut open = vec![0u32; eqs.len()];
    for (i, e) in eqs.iter().enumerate() {
        let mut w: Vec<u32> = e.words().filter(|&w| w != 0).collect();
        w.sort_unstable();
        w.dedup();
        open[i] = w.len() as u32;
        w.iter().for_each(|&w| near[w as usize].push(i as u32));
    }
    let mut bit = vec![false; n];
    let (mut nonzero, mut square) = (HashSet::new(), HashMap::new());
    for e in eqs.iter().filter(|e| e.ps.len() == 1) {
        let (a, b) = &e.ps[0];
        if a == b && *a == e.c && a.len() == 1 && a[0].1 == [1, 0, 0] {
            bit[a[0].0 as usize] = true;
        }
        if constant(&e.c).is_some_and(|k| k != [0; 3]) {
            nonzero.extend([a, b]);
        }
        if a == b {
            square.insert(a, &e.c);
        }
    }
    // selectors: their sum is 1, and each times the sum of those before it is 0, so exactly one is 1
    let mut group: HashMap<u32, Vec<u32>> = HashMap::new();
    let zero: HashSet<(&Form, &Form)> = eqs
        .iter()
        .filter(|e| e.ps.len() == 1 && e.c.is_empty())
        .flat_map(|e| [(&e.ps[0].0, &e.ps[0].1), (&e.ps[0].1, &e.ps[0].0)])
        .collect();
    for e in
        eqs.iter().filter(|e| e.ps.is_empty() && e.c.len() > 3 && e.c[0].0 == 0 && e.c.iter().all(|x| x.1 == [1, 0, 0]))
    {
        let mut left = e.c[1..].to_vec();
        while let Some(i) =
            (0..left.len()).find(|&i| zero.contains(&(&[&left[..i], &left[i + 1..]].concat(), &vec![left[i]])))
        {
            left.remove(i);
        }
        if left.len() == 1 {
            e.c[1..].iter().for_each(|x| drop(group.insert(x.0, e.c[1..].iter().map(|y| y.0).collect())));
        }
    }
    // whether a linear form vanishes by one or two of the linear equations
    let linear =
        |w: u32| near[w as usize].iter().map(|&i| &eqs[i as usize]).filter(|e| e.ps.is_empty()).map(|e| e.c.clone());
    let vanishes = |f: &Form| {
        let one = |g: &Form| g.is_empty() || g.iter().any(|x| x.0 != 0 && linear(x.0).any(|e| e == *g));
        one(f) || f.iter().any(|x| x.0 != 0 && linear(x.0).any(|e| one(&sum(&[f.clone(), e]))))
    };

    // Rule 1: the calls
    let mut calls: Vec<Call> = vec![];
    let selects = |s: u64| s & !(0x7e << 56) == 0;
    for u in c.zb + 1..c.cap {
        let mut at = |j: usize| cl.find(c.word(u, j));
        let (w, mut lf, mut switch) = (at(167), None, vec![]);
        if w.0 == 0 {
            lf = Some(w.1);
        } else if let Some(e) = linear(w.0).find(|e| {
            e.iter().all(|x| {
                x.0 == 0 || x.0 == w.0 && x.1[0] == 1 || x.0 != w.0 && bit[x.0 as usize] && x.1[0] & !(0x7e << 56) == 0
            })
        }) {
            lf = Some(w.1 ^ if e[0].0 == 0 { e[0].1[0] } else { 0 });
            switch = e.iter().filter(|x| x.0 != 0 && x.0 != w.0).map(|x| (x.0, x.1[0] >> 57)).collect();
        } else if let Some((k, span)) = range(w.0, &eqs, &near, 4, &selects)
            .or_else(|| cases(w.0, &eqs, &near, &bit).filter(|r| r.1.iter().all(|&s| selects(s))))
        {
            lf = Some(w.1 ^ k);
            switch = vec![(w.0, span.iter().fold(0, |a, s| a | s >> 57) | 64)];
        }
        let Some(lf) = lf.filter(|lf| lf >> 56 & 1 == 1) else {
            if (166..180)
                .chain(184..188)
                .chain(190..if c.wide() { 194 } else { 190 })
                .any(|j| j != 167 && used[c.word(u, j) as usize])
            {
                r.fault(1, "a block is read as a call, but its length, flags or IV are not fixed", u);
            }
            continue;
        };
        let (len, flags) = ((lf & 255) as usize, lf >> 32 & 255);
        let m: [Val; 8] = std::array::from_fn(|i| at(168 + i));
        if len > 64 || lf & 0x00ff_ff00_ffff_ff00 != 0 {
            r.fault(1, "a malformed length", u);
        } else if m[len.div_ceil(8)..].iter().any(|&x| x != (0, 0))
            || len % 8 != 0 && (m[len / 8].0 != 0 || m[len / 8].1 >> (8 * (len % 8)) != 0)
        {
            r.fault(1, "a word past the end of the message is not zero", u);
        }
        let [cv, cur, out] = [176, 180, 184].map(|j| std::array::from_fn(|i| at(j + i)));
        let hi = if c.wide() { Some(std::array::from_fn(|i| at(190 + i))) } else { (lf >> 63 == 1).then_some(cur) };
        calls.push(Call { u, t: at(166), len, flags, sel: lf >> 57 & 63, switch, cv, m, cur, out, hi, key: None });
    }

    // the hash keys
    let derived: Vec<usize> =
        (0..calls.len()).filter(|&i| calls[i].flags == 75 && calls[i].cv == fixed(keys_context())).collect();
    let mut keys: HashMap<u32, (usize, bool)> = HashMap::new();
    for (d, &i) in derived.iter().enumerate() {
        let x = &calls[i];
        if x.len != 40 || x.t != (0, 0) || x.hi.is_none() || x.sel != 0 || !x.switch.is_empty() {
            r.fault(2, "a malformed derivation of hash keys", x.u);
            return r;
        }
        keys.extend(x.out.iter().map(|w| (w.0, (d, false))));
        keys.extend(x.hi.unwrap().iter().map(|w| (w.0, (d, true))));
    }
    let offsets: HashMap<Digest, u64> = (0..256).map(|i| (offset(i), i)).collect();
    let named = ["agg", "fp", "fc"].map(|s| fixed(named_key(s)));
    for i in 0..calls.len() {
        let x = &calls[i];
        let mut key = named.iter().position(|k| *k == x.cv).map(Key::Named);
        if let Some(&(d, upper)) = x.cv.iter().find_map(|w| keys.get(&w.0)) {
            let k = if upper { calls[derived[d]].hi.unwrap() } else { calls[derived[d]].out };
            let off = offsets
                .get(&std::array::from_fn(|j| x.cv[j].1 ^ k[j].1))
                .filter(|_| (0..4).all(|j| x.cv[j].0 == k[j].0));
            key = off.map(|&o| if upper { Key::Step(d, o) } else { Key::Tree(d, o) });
            if key.is_none() {
                r.fault(2, "a chaining value is partly a hash key", x.u);
            }
        }
        if key.is_some() && (x.flags & (START | PARENT) == 0 || x.flags & 0xf0 != KEYED) {
            r.fault(2, "a call under a hash key has the wrong flags", x.u);
        }
        if x.m.iter().chain(if x.hi == Some(x.cur) { &[][..] } else { &x.cur[..] }).any(|w| keys.contains_key(&w.0)) {
            r.fault(2, "a hash key is hashed", x.u);
        }
        calls[i].key = key;
    }
    keys.keys()
        .filter(|&&w| !near[w as usize].is_empty())
        .for_each(|&w| r.fault(2, "a constraint reads a hash key", c.place(w)));

    // messages: chunks of chained calls, joined by parent calls
    let maker: HashMap<Quad, usize> = calls.iter().enumerate().rev().map(|(i, x)| (x.out, i)).collect();
    fn chunk(calls: &[Call], maker: &HashMap<Quad, usize>, mut i: usize) -> Option<(Key, Vec<usize>)> {
        let mut b = vec![i];
        while calls[i].flags & START == 0 {
            i = *maker
                .get(&calls[i].cv)
                .filter(|&&p| calls[p].flags & (END | PARENT | ROOT) == 0 && calls[p].len == 64 && b.len() < 16)?;
            b.push(i);
        }
        b.reverse();
        b.iter().all(|&j| calls[j].flags & 0xf0 == KEYED && calls[j].t == calls[i].t).then_some((calls[i].key?, b))
    }
    /// the chunks under a call, with all the calls met
    fn tree(
        calls: &[Call],
        maker: &HashMap<Quad, usize>,
        i: usize,
        met: &mut Vec<usize>,
    ) -> Option<(Key, Vec<Vec<usize>>)> {
        let x = &calls[i];
        if x.flags & PARENT == 0 {
            let (k, b) = chunk(calls, maker, i).filter(|_| x.flags & END != 0)?;
            met.extend(&b);
            return Some((k, vec![b]));
        }
        met.push(i);
        let mut side = |q: &[Val]| {
            maker.get(&quad(q)).filter(|&&p| calls[p].flags & ROOT == 0).and_then(|&p| tree(calls, maker, p, met))
        };
        let (a, b) = (side(&x.m[..4])?, side(&x.m[4..])?);
        let ok = x.key == Some(a.0)
            && a.0 == b.0
            && x.len == 64
            && x.t == (0, 0)
            && x.flags & (START | END) == 0
            && x.sel == 0
            && x.switch.is_empty();
        (ok && a.1.len().is_power_of_two() && a.1.len() >= b.1.len()).then(|| (a.0, [a.1, b.1].concat()))
    }
    let (mut messages, mut placed) = (vec![], vec![false; calls.len()]);
    let mut last: HashMap<(Quad, [Val; 8], usize, u64), usize> = HashMap::new();
    for i in (0..calls.len()).filter(|&i| calls[i].flags & ROOT != 0 && calls[i].t == (0, 0)) {
        let mut met = vec![];
        let Some((key, chunks)) = tree(&calls, &maker, i, &mut met) else { continue };
        let whole = chunks.iter().enumerate().all(|(j, b)| {
            calls[b[0]].t == (0, j as u64) && (j + 1 == chunks.len() || b.len() == 16 && calls[b[15]].len == 64)
        });
        let blocks = chunks.concat();
        if whole && blocks.iter().all(|&j| calls[j].len % 8 == 0 && calls[j].len > 0) {
            met.iter().for_each(|&j| placed[j] = true);
            last.insert((calls[i].cv, calls[i].m, calls[i].len, calls[i].flags), messages.len());
            let words = blocks.iter().flat_map(|&j| &calls[j].m[..calls[j].len / 8]).copied().collect();
            messages.push(Message { key, blocks, root: i, more: vec![], words });
        }
    }
    for (i, x) in calls.iter().enumerate().filter(|(i, x)| !placed[*i] && x.flags & ROOT != 0 && x.t.0 == 0) {
        if let Some(&m) = last.get(&(x.cv, x.m, x.len, x.flags)) {
            messages[m].more.push(i);
        }
    }
    for m in &mut messages {
        m.more.sort_by_key(|&i| calls[i].t.1);
        m.more.iter().for_each(|&i| placed[i] = true);
        if m.more
            .iter()
            .enumerate()
            .any(|(j, &i)| calls[i].t.1 != j as u64 + 1 || calls[i].sel != 0 || !calls[i].switch.is_empty())
        {
            r.fault(2, "output blocks are not numbered in order", calls[m.root].u);
        }
    }
    derived.iter().for_each(|&i| placed[i] = true);
    calls
        .iter()
        .enumerate()
        .filter(|(i, x)| x.key.is_some() && !placed[*i])
        .for_each(|(_, x)| r.fault(2, "a call under a hash key belongs to no whole message", x.u));
    let digest = |m: &Message| calls[m.root].out;
    let by_digest: HashMap<Quad, usize> = messages.iter().enumerate().map(|(i, m)| (digest(m), i)).collect();
    let mut by_key: BTreeMap<Key, Vec<usize>> = BTreeMap::new();
    messages.iter().enumerate().for_each(|(i, m)| by_key.entry(m.key).or_default().push(i));
    let under = |k: Key| by_key.get(&k).map_or(&[][..], |v| &v[..]);
    // the values inside a message go to the next call and nowhere else
    let mut taken = vec![0u32; n];
    calls
        .iter()
        .flat_map(|x| {
            x.cv.iter().chain(&x.m).chain([&x.t]).chain(if x.switch.is_empty() { &[][..] } else { &x.cur[..] })
        })
        .for_each(|w| taken[w.0 as usize] += 1);
    let roots: HashSet<usize> =
        messages.iter().flat_map(|m| m.more.iter().chain([&m.root])).chain(&derived).copied().collect();
    let repeats: HashMap<Quad, u32> = messages.iter().map(|m| (calls[m.root].cv, m.more.len() as u32)).collect();
    for (_, x) in calls.iter().enumerate().filter(|(i, _)| placed[*i] && !roots.contains(i)) {
        if x.out.iter().any(|w| {
            w.0 == 0 || !near[w.0 as usize].is_empty() || taken[w.0 as usize] != 1 + repeats.get(&x.out).unwrap_or(&0)
        }) {
            r.fault(2, "an inner chaining value is read", x.u);
        }
    }
    // only the further output blocks are read whole
    let whole: HashSet<usize> = messages.iter().flat_map(|m| &m.more).chain(&derived).copied().collect();
    for (_, x) in calls.iter().enumerate().filter(|(i, _)| placed[*i] && !whole.contains(i)) {
        if x.hi.iter().flatten().any(|w| w.0 == 0 || !near[w.0 as usize].is_empty() || taken[w.0 as usize] != 0) {
            r.fault(2, "the upper half of an output is read", x.u);
        }
    }

    // Rule 2: the header, the statements and the steps
    let public: Vec<Val> = (168..176).map(|j| cl.find(c.word(c.zb, j))).collect();
    let Some(own) = by_digest
        .get(&quad(&public[1..]))
        .map(|&i| &messages[i])
        .filter(|m| m.key == Key::Named(0) && m.words.len() > 10)
    else {
        r.fault(2, "the statement holds no header", c.id);
        return r;
    };
    if own.words[0] != (0, c.id) || public[5] != own.words[0] || public[6] != own.words[1] || public[7] != (0, 0) {
        r.fault(2, "the statement differs from the header", c.id);
    }
    let key = quad(&own.words[2..]);
    let (mut sources, mut outputs): (BTreeMap<u32, Vec<Val>>, BTreeMap<u32, Vec<Val>>) = Default::default();
    let (mut kids, mut fold, mut due, mut allowed) = (HashMap::new(), None, vec![], HashSet::new());
    let mut counted = vec![false; messages.len()];
    counted[by_digest[&digest(own)]] = true;
    for (d, &i) in derived.iter().enumerate() {
        let x = &calls[i];
        let chain: Vec<&Message> = (1..).map_while(|s| under(Key::Step(d, s)).first()).map(|&m| &messages[m]).collect();
        let word = |tag: u64, rank: Val| vanishes(&sum(&[form(x.m[0], 1), form(rank, 4096), form((0, tag), 1)]));
        if quad(&x.m[1..]) != key || chain.is_empty() {
            r.fault(2, "hash keys derived from another registry key, or not used", x.u);
            continue;
        }
        let is_fold = word(6 << 54 | 1 << 40 | c.id << 32, own.words[1]);
        let sh = (1..5)
            .find(|&t| chain[0].words.len() == 12 && word(1 << 54 | 1 << 40 | t << 32, chain[0].words[10]))
            .and_then(shape);
        let plan = match &sh {
            Some(s) => s.steps(),
            None if is_fold && fold.is_none() => {
                let first = 11 * (derived.len() - 1) + if under(Key::Named(2)).is_empty() { 0 } else { 19 };
                steps(&[vec![(first, 0, Role::Plain)], vec![(6, 0, Role::Plain); (own.words.len() - 13) / 3]].concat())
            }
            None => {
                r.fault(2, "hash keys derived from an unknown word", x.u);
                continue;
            }
        };
        if chain.len() != plan.len()
            || chain.iter().zip(&plan).any(|(m, p)| (m.words.len(), m.more.len()) != (p.0, p.1))
        {
            r.fault(2, "the steps do not have the lengths of the format", x.u);
            continue;
        }
        let mut state = key;
        for (s, (m, p)) in chain.iter().zip(&plan).enumerate() {
            counted[by_digest[&digest(m)]] = true;
            if quad(&m.words) != state || m.blocks.iter().any(|&b| calls[b].sel != 0 || !calls[b].switch.is_empty()) {
                r.fault(2, "a step does not continue from the one before", calls[m.root].u);
            }
            state = digest(m);
            let again = chain.get(s + 1).map_or(0, |x| if x.blocks.len() == 1 { x.more.len() as u32 } else { 0 });
            let read = state.iter().any(|w| w.0 == 0 || !near[w.0 as usize].is_empty());
            if p.2 == Role::Silent && (read || state.iter().any(|w| taken[w.0 as usize] != 1 + again)) {
                r.fault(2, "a step that gives no challenge is read", calls[m.root].u);
            }
            let t = s as u32 + 1 + if sh.is_none() { FOLD } else { 0 };
            sources.entry(t).or_default().extend(&m.words[4..]);
            outputs.entry(t).or_default().extend(
                m.more
                    .iter()
                    .flat_map(|&j| calls[j].out.into_iter().chain(calls[j].hi.into_iter().flatten()))
                    .chain(state),
            );
        }
        let first = 1 + plan.iter().position(|p| p.2 != Role::Silent).unwrap();
        let Some(sh) = sh else {
            r.fold = Some((plan.len(), first));
            let pad = |i: usize| {
                under(Key::Named(1)).first().map_or((0, 0), |&m| *messages[m].words.get(i).unwrap_or(&(0, 0)))
            };
            let point = |i: usize| [own.words[10 + i], digest(chain[first + i / 3])[i % 3], pad(i)].map(|v| form(v, 1));
            (0..own.words.len() - 13)
                .filter(|&i| !vanishes(&sum(&point(i))))
                .for_each(|i| r.fault(2, "the accumulator's point is not the challenge plus the pad", i));
            fold = Some(chain[..first].iter().flat_map(|m| &m.words[4..]).copied().collect::<Vec<_>>());
            continue;
        };
        r.children.push((sh.name, plan.len(), first));
        (r.silent, r.challenge) = (Some(digest(chain[0])[0].0), Some(digest(chain[first - 1])[0].0));
        let x = &chain[0].words[4..];
        (r.early, r.upper) = (Some(x[1].0), calls[chain[0].root].hi.map(|h| h[0].0));
        match by_digest.get(&quad(&x[1..])).filter(|&&h| messages[h].key == Key::Named(0) && !counted[h]) {
            Some(&h)
                if x[0] == (0, 1)
                    && x[7] == (0, 0)
                    && messages[h].words[..2] == x[5..7]
                    && quad(&messages[h].words[2..]) == key =>
            {
                counted[h] = true;
                due.push((h, 1));
            }
            _ => r.fault(2, "a child's statement does not match a header", calls[chain[0].root].u),
        }
        kids.insert(state, (x[5], x[6]));
        let test = plan.iter().position(|p| p.2 == Role::Test(0)).unwrap();
        (r.key, r.test) = (Some(calls[i].out[0].0), Some(c.word(calls[chain[test].more[0]].u, 184)));

        // Rule 3: the trees
        let mut tops: HashMap<Quad, (usize, usize)> = HashMap::new();
        for (l, &(_, _, t, _)) in sh.levels.iter().enumerate() {
            let s = plan.iter().position(|p| p.2 == Role::Root(l)).unwrap();
            match by_digest
                .get(&quad(&chain[s].words[4..]))
                .filter(|&&m| messages[m].key == Key::Tree(d, 31) && messages[m].words.len() == 8 * t && !counted[m])
            {
                Some(&m) => {
                    counted[m] = true;
                    due.push((m, s as u32 + 1));
                    tops.extend(messages[m].blocks.iter().enumerate().map(|(j, &b)| (calls[b].cur, (l, j))));
                }
                None => r.fault(3, "the step holds no root of this level", (l, calls[chain[s].root].u)),
            }
        }
        let above: HashMap<Quad, usize> =
            (1..31).flat_map(|h| under(Key::Tree(d, h))).map(|&m| (calls[messages[m].root].cur, m)).collect();
        let blocks: HashMap<Quad, usize> =
            under(Key::Tree(d, 31)).iter().flat_map(|&m| &messages[m].blocks).map(|&b| (calls[b].cur, b)).collect();
        let side = |x: &Call| match x.switch[..] {
            [(b, 60)] if x.sel == 12 || x.sel == 48 => Some((b, (x.sel == 48) as u64)),
            _ => None,
        };
        let mut opened = HashSet::new();
        for &leaf in under(Key::Tree(d, 0)) {
            let (mut at, mut path) = (digest(&messages[leaf]), vec![leaf]);
            while let Some(&m) = above
                .get(&at)
                .filter(|&&m| messages[m].key == Key::Tree(d, path.len() as u64) && messages[m].words.len() == 8)
            {
                path.push(m);
                at = digest(&messages[m]);
            }
            let Some(&(l, j)) = tops
                .get(&at)
                .filter(|p| path.len() == sh.levels[p.0].1 && messages[leaf].words.len() == sh.column(p.0) + 1)
            else {
                r.fault(3, "a path ends under no hashed root", calls[messages[leaf].root].u);
                continue;
            };
            let bits: Option<Vec<Val>> =
                path[1..].iter().map(|&m| messages[m].root).chain([blocks[&at]]).map(|b| side(&calls[b])).collect();
            let index = *messages[leaf].words.last().unwrap();
            let place = |b: &Vec<Val>| {
                sum(&b
                    .iter()
                    .enumerate()
                    .map(|(i, &b)| form(b, 1 << i))
                    .chain([form(index, 1), form((0, (l as u64) << 40 | (j << path.len()) as u64), 1)])
                    .collect::<Vec<_>>())
            };
            if !bits.as_ref().is_some_and(|b| vanishes(&place(b)))
                || !opened.insert((l, j))
                || messages[leaf].blocks.iter().any(|&b| calls[b].sel != 0 || !calls[b].switch.is_empty())
            {
                r.fault(3, "a path does not follow the index in its leaf", calls[messages[leaf].root].u);
                continue;
            }
            let [root, test] =
                [Role::Root(l), Role::Test(l)].map(|x| 1 + plan.iter().position(|p| p.2 == x).unwrap() as u32);
            allowed.insert(index.0);
            path.iter().for_each(|&m| counted[m] = true);
            due.extend(path.iter().map(|&m| (m, root)));
            sources.entry(LAST + 1 + test).or_default().extend(bits.unwrap());
        }
        if opened.len() != sh.levels.iter().map(|x| x.2).sum() {
            r.fault(3, "a subtree is not opened", calls[i].u);
        }
    }
    let mut hints = HashSet::new();
    if let Some(f) = &fold {
        let k = kids.len();
        for j in (0..k).filter(|_| f.len() >= 11 * k) {
            match kids.remove(&quad(&f[8 * j..])) {
                Some((id, rank)) if vanishes(&sum(&[form(f[8 * j + 4], 1), form(id, 1), form(rank, 256)])) => {
                    allowed.extend(f[8 * j..8 * j + 4].iter().map(|w| w.0))
                }
                _ => r.fault(2, "the fold does not hash a child's state, id and rank", j),
            }
            hints.extend(f[8 * j + 5..8 * j + 8].iter().chain(&f[8 * k + 3 * j..8 * k + 3 * j + 3]).map(|w| w.0));
        }
        let t = FOLD + r.fold.unwrap().1 as u32;
        if let ([p], [s]) = (under(Key::Named(1)), under(Key::Named(2))) {
            (counted[*p], counted[*s]) = (true, true);
            due.extend([(*p, t), (*s, t)]);
            if digest(&messages[*s]) != quad(&f[f.len() - 4..])
                || messages[*s].words.len() != 12
                || messages[*p].words.len() != own.words.len() - 13
            {
                r.fault(2, "the fold does not hash the commitment to the pads", c.id);
            }
        }
        allowed.extend(own.words[10..].iter().map(|w| w.0));
    } else if !derived.is_empty() {
        r.fault(2, "children but no fold", c.id);
    }
    messages.iter().zip(&counted).filter(|x| !x.1).for_each(|(m, _)| {
        r.fault(3, "a message under a hash key has no place in the format", (m.key, calls[m.root].u))
    });

    // Rule 4: when each word is fixed, and whether a challenge went into it
    let (mut time, mut tainted) = (vec![NEVER; n], vec![false; n]);
    time[0] = 0;
    let mut binds: HashMap<u32, Vec<usize>> = HashMap::new();
    messages
        .iter()
        .enumerate()
        .filter(|(_, m)| !matches!(m.key, Key::Step(..)))
        .for_each(|(i, m)| digest(m).iter().for_each(|w| binds.entry(w.0).or_default().push(i)));
    let bits_due = sources.split_off(&(LAST + 1));
    sources.entry(0).or_default().extend(key);
    sources.insert(LAST, public[1..].to_vec());
    let mut opened_at = vec![NEVER; messages.len()];
    for (&t, words) in &sources {
        if Some(t) == r.fold.map(|_| FOLD + 1) {
            let meets = |w: u32| near[w as usize].iter().any(|&e| eqs[e as usize].words().any(|x| tainted[x as usize]));
            let free: HashSet<u32> =
                fold.iter().flatten().map(|w| w.0).filter(|&w| time[w as usize] == NEVER && meets(w)).collect();
            r.hints = free.len();
            if free != hints || hints.len() != 6 * r.children.len() {
                r.fault(4, "the fold's first message does not fix exactly the hints", free.len());
            }
        }
        // the outputs of the steps are marked first, so a word that equals one counts as a challenge
        let mut queue: Vec<(u32, bool)> = words.iter().map(|w| (w.0, false)).collect();
        for w in outputs.get(&t).into_iter().flatten() {
            if time[w.0 as usize] != NEVER {
                r.fault(2, "the output of a step is fixed before the step", c.place(w.0));
            }
            queue.push((w.0, true));
        }
        if t == 0 {
            eqs.iter().zip(&open).filter(|x| *x.1 <= 64).for_each(|(e, _)| {
                queue.extend(solve(e, &time, &bit, &group, &nonzero, &square).into_iter().map(|w| (w, false)))
            });
        }
        while let Some((w, by_challenge)) = queue.pop() {
            if time[w as usize] != NEVER {
                continue;
            }
            (time[w as usize], tainted[w as usize]) = (t, by_challenge);
            for &e in &near[w as usize] {
                open[e as usize] -= 1;
                let (left, e) = (open[e as usize], &eqs[e as usize]);
                if left > 0 && (left <= 3 || e.ps.is_empty() && left <= 64) {
                    let new = solve(e, &time, &bit, &group, &nonzero, &square);
                    let mark = !new.is_empty() && e.words().any(|x| tainted[x as usize]);
                    queue.extend(new.into_iter().map(|x| (x, mark)));
                }
            }
            // a fixed digest fixes its message, barring collisions
            for &i in binds.get(&w).into_iter().flatten() {
                let m = &messages[i];
                if opened_at[i] == NEVER && digest(m).iter().all(|x| time[x.0 as usize] != NEVER) {
                    opened_at[i] = if digest(m).iter().any(|x| tainted[x.0 as usize]) { NEVER - 1 } else { t };
                    let cur = m.blocks.iter().filter(|&&b| !calls[b].switch.is_empty()).flat_map(|&b| calls[b].cur);
                    let late = |x: &Val| m.key != Key::Named(0) && allowed.contains(&x.0);
                    queue.extend(m.words.iter().copied().filter(|x| !late(x)).chain(cur).map(|x| (x.0, false)));
                }
            }
        }
    }
    due.iter().filter(|&&(m, t)| opened_at[m] > t).for_each(|&(m, _)| {
        r.fault(
            3,
            "a message is not fixed by the step that should fix it",
            (messages[m].key, calls[messages[m].root].u),
        )
    });
    for (&t, bits) in &bits_due {
        bits.iter()
            .filter(|b| time[b.0 as usize] != t - LAST - 1 || !tainted[b.0 as usize])
            .for_each(|b| r.fault(3, "an index bit does not come from its test", c.place(b.0)));
    }
    for e in eqs.iter().filter(|e| e.words().any(|x| tainted[x as usize])) {
        e.words()
            .filter(|&x| time[x as usize] == NEVER)
            .for_each(|x| r.fault(4, "a free word meets a challenge", c.place(x)));
    }

    // Rule 5: where values that depend on a challenge are hashed
    for m in &messages {
        let from = if matches!(m.key, Key::Step(..)) { 4 } else { 0 };
        m.words[from..]
            .iter()
            .filter(|w| tainted[w.0 as usize] && !allowed.contains(&w.0))
            .for_each(|w| r.fault(5, "a challenge is hashed where the format has none", c.place(w.0)));
        r.calls[match m.key {
            Key::Step(..) => 1,
            Key::Tree(..) => 2,
            Key::Named(_) => 3,
        }] += m.blocks.len() + m.more.len() + m.words.len().div_ceil(128) - 1;
    }
    r.calls[0] = derived.len();
    let outs: HashSet<Val> = under(Key::Named(0)).iter().flat_map(|&m| quad(&messages[m].words[6..])).collect();
    for (i, x) in calls.iter().enumerate() {
        if placed[i] {
            let words = [&x.t, &(0, 0)]
                .into_iter()
                .chain(&x.m)
                .chain(&x.cv)
                .chain(&x.cur)
                .zip(166..if x.sel != 0 || !x.switch.is_empty() { 184 } else { 180 });
            r.inputs.extend(words.filter(|w| !outs.contains(w.0)).map(|w| c.word(x.u, w.1)));
            continue;
        }
        r.calls[4] += 1;
        r.plain = r.plain.or(x.m.iter().map(|w| w.0).find(|&w| time[w as usize] == NEVER));
        let cur = if x.sel != 0 || !x.switch.is_empty() { &x.cur[..] } else { &[] };
        if x.cv
            .iter()
            .chain(&x.m)
            .chain(cur)
            .chain([&x.t])
            .map(|w| w.0)
            .chain(x.switch.iter().map(|s| s.0))
            .any(|w| tainted[w as usize])
        {
            r.fault(5, "a call of the application reads a challenge", x.u);
        }
    }
    r
}

/// A constant and a set of values, such that the value of w is the constant plus a sum of some of the values.
fn range(w: u32, eqs: &[Eq], near: &[Vec<u32>], depth: usize, fits: &dyn Fn(u64) -> bool) -> Option<(u64, Vec<u64>)> {
    let of = |f: &Form| {
        f.iter().try_fold((0, vec![]), |(k, mut span): (u64, Vec<u64>), x| {
            let (a, b) = if x.0 == 0 { (1, vec![]) } else { range(x.0, eqs, near, depth.checked_sub(1)?, &|_| true)? };
            span.extend(b.iter().map(|&s| kmul(s, x.1[0])));
            Some((k ^ kmul(a, x.1[0]), span))
        })
    };
    let boolean = |f: &Form| of(f).is_some_and(|(k, s)| k < 2 && s.iter().all(|&x| x < 2));
    let try_eq = |e: &Eq| {
        let a = e.c.iter().find(|x| x.0 == w)?.1[0];
        let one = match &e.ps[..] {
            [] => false,
            [(x, y)] if x == y && *x == e.c => true,
            [(x, y)] if !x.iter().chain(y).any(|t| t.0 == w) && boolean(x) && boolean(y) => true,
            _ => return None,
        };
        let (k, mut span) = of(&e.c.iter().filter(|x| x.0 != w).copied().collect())?;
        span.extend(one.then_some(1));
        let inv = kinv(a);
        Some((kmul(k, inv), span.iter().map(|&s| kmul(s, inv)).collect::<Vec<_>>()))
            .filter(|r| r.1.iter().all(|&s| fits(s)))
    };
    // (w + a)(w + b) = 0
    let root = |f: &Form| if let [(0, [a, 0, 0]), (x, [1, 0, 0])] = f[..] { (x == w).then_some(a) } else { None };
    let two = |e: &Eq| {
        if let ([p], []) = (&e.ps[..], &e.c[..]) {
            root(&p.0).zip(root(&p.1)).filter(|(a, b)| fits(a ^ b))
        } else {
            None
        }
    };
    if let Some((a, b)) = near[w as usize].iter().find_map(|&e| two(&eqs[e as usize])) {
        return Some((a, vec![a ^ b]));
    }
    let mut l: Vec<&Eq> = near[w as usize]
        .iter()
        .map(|&e| &eqs[e as usize])
        .filter(|e| e.k && e.c.iter().any(|x| x.0 == w) && e.words().count() <= 16)
        .collect();
    l.sort_by_key(|e| e.c.len());
    l.into_iter().take(8).find_map(try_eq)
}

/// The same, by trying all values of the bits in the short equations on w, and solving for the other words.
fn cases(w: u32, eqs: &[Eq], near: &[Vec<u32>], bit: &[bool]) -> Option<(u64, Vec<u64>)> {
    let others = |e: &Eq| e.words().filter(|&x| x != 0 && !bit[x as usize]).collect::<HashSet<u32>>();
    let short = |w: u32| {
        near[w as usize]
            .iter()
            .copied()
            .filter(|&e| Some(&eqs[e as usize]).is_some_and(|e| e.k && e.words().count() <= 16 && others(e).len() <= 3))
    };
    let l: HashSet<u32> = short(w).flat_map(|e| others(&eqs[e as usize])).flat_map(short).collect();
    let l: Vec<&Eq> = l.iter().map(|&e| &eqs[e as usize]).collect();
    let bits: Vec<u32> =
        l.iter().flat_map(|e| e.words()).filter(|&x| bit[x as usize]).collect::<HashSet<_>>().into_iter().collect();
    let mut values = vec![];
    for v in 0..1u32 << Some(bits.len()).filter(|&n| n <= 8)? {
        let put = |f: &Form| {
            sum(&[f
                .iter()
                .map(|x| bits.iter().position(|&b| b == x.0).map_or(*x, |i| (0, [x.1[0] * (v >> i & 1) as u64, 0, 0])))
                .collect()])
        };
        let scale = |f: &Form, s: u64| -> Form { f.iter().map(|x| (x.0, [kmul(x.1[0], s), 0, 0])).collect() };
        let linear = |e: &&Eq| {
            let term = |p: &(Form, Form)| {
                let (a, b) = (put(&p.0), put(&p.1));
                constant(&a).map(|s| scale(&b, s[0])).or(constant(&b).map(|s| scale(&a, s[0])))
            };
            Some(sum(&e.ps.iter().map(term).chain([Some(put(&e.c))]).collect::<Option<Vec<_>>>()?))
        };
        let mut rows: Vec<Form> = l.iter().filter_map(linear).collect();
        while let Some((i, x)) =
            rows.iter().enumerate().find_map(|(i, f)| f.iter().find(|x| x.0 != 0 && x.0 != w).map(|x| (i, *x)))
        {
            let pivot = rows.swap_remove(i);
            let clear = |f: &Form| {
                f.iter()
                    .find(|y| y.0 == x.0)
                    .map_or(f.clone(), |y| sum(&[f.clone(), scale(&pivot, kmul(y.1[0], kinv(x.1[0])))]))
            };
            rows = rows.iter().map(clear).collect();
        }
        let f = rows.iter().find(|f| f.iter().any(|x| x.0 == w))?;
        values.push(if f.len() == 2 { kmul(f[0].1[0], kinv(f[1].1[0])) } else { 0 });
    }
    Some((values[0], values.iter().map(|v| v ^ values[0]).collect()))
}

/// The words that an equation fixes, given those already fixed.
fn solve(
    e: &Eq,
    time: &[u32],
    bit: &[bool],
    group: &HashMap<u32, Vec<u32>>,
    nonzero: &HashSet<&Form>,
    square: &HashMap<&Form, &Form>,
) -> Vec<u32> {
    let free = |f: &Form| -> Form { f.iter().filter(|x| time[x.0 as usize] == NEVER).copied().collect() };
    let known = |f: &Form| f.iter().all(|x| time[x.0 as usize] != NEVER);
    // the words of a form whose value is known
    let read = |f: &Form| {
        let (f, mut o) = (free(f), vec![]);
        for p in (0..3).map(|j| part(&f, j)) {
            let mut basis: Vec<u64> = vec![];
            let independent = p.iter().all(|x| {
                let v = basis.iter().fold(x.1[0], |v, b| v.min(v ^ b));
                basis.push(v);
                basis.sort_unstable_by(|a, b| b.cmp(a));
                bit[x.0 as usize] && v != 0
            });
            if p.len() == 1 || independent {
                o.extend(p.iter().map(|x| x.0));
            } else if let Some(g) =
                p.first().and_then(|x| group.get(&x.0)).filter(|g| p.iter().all(|x| g.contains(&x.0)))
            {
                let weights: HashSet<u64> =
                    g.iter().map(|w| p.iter().find(|x| x.0 == *w).map_or(0, |x| x.1[0])).collect();
                o.extend(g.iter().filter(|_| weights.len() == g.len()));
            }
        }
        o
    };
    let open: Vec<_> = e.ps.iter().filter(|p| !known(&p.0) || !known(&p.1)).collect();
    match open[..] {
        [] => read(&e.c),
        // a root, or a quotient whose divisor cannot be zero
        [(a, b)] if known(&e.c) => {
            let (a, q) = if known(a) { (a, b) } else { (b, a) };
            let alone = e.ps.len() == 1
                && (nonzero.contains(&e.c) || constant(&sum(&[a.clone(), e.c.clone()])).is_some_and(|k| k != [0; 3]));
            if a == q || known(a) && (alone || nonzero.contains(a)) { read(q) } else { vec![] }
        }
        // coordinates in the basis 1, z, z^2
        [p, q] => {
            let word = |p: &'_ (Form, Form)| match (&p.0[..], &p.1[..]) {
                ([(w, [1, 0, 0])], _) if known(&p.1) => Some((*w, p.1.clone())),
                (_, [(w, [1, 0, 0])]) if known(&p.0) => Some((*w, p.0.clone())),
                _ => None,
            };
            let (Some(p), Some(q), [(w, [1, 0, 0])]) = (word(p), word(q), &free(&e.c)[..]) else { return vec![] };
            let basis = |z: &Form, y: &Form| square.get(z).is_some_and(|s| *s == y) && nonzero.contains(&part(z, 2));
            if basis(&p.1, &q.1) || basis(&q.1, &p.1) { vec![*w, p.0, q.0] } else { vec![] }
        }
        _ => vec![],
    }
}
