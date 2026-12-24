//! The tables of Section 4 as plain functions on headers. A fused step is the composition of the steps that it fuses.
//! The tests compare each circuit with these functions.

use crate::names::*;
use crate::steps::{Epoch, Input, Step, Use, Walk, SLOTS, STEPS};
use prime_rows::auth::c0;
use prime_rows::gadgets::le4;

type Out = Option<Hd>;

fn need(holds: bool) -> Option<()> {
    holds.then_some(())
}

/// The general checks on a header.
fn general(h: &Hd) -> Option<()> {
    let epochs: &[u64] = match h[0] {
        SEG => &h[1..3],
        CLEAR => &h[1..4],
        HEAP | ROUTED | HALVES | BANK | PAIR | TREE | SECRET | LIVE | FLAT | BINDCUR | JOINCUR => &h[1..2],
        _ => &[],
    };
    let dep = match h[0] {
        STRETCH => h[1],
        HEAP => h[2],
        ROUTED | FLAT => h[20],
        _ => 0,
    };
    need(epochs.iter().all(|e| *e <= ELAST) && dep <= DJ as u64)
}

/// The name of a list that opens whole.
fn name(l: &List, kind: u64) -> Option<Dg> {
    need(l.depth <= DL && l.words.iter().skip(CH << l.depth).all(|x| *x == Z))?;
    Some(l.name(kind))
}

fn same(a: Vec<Dg>, b: Vec<Dg>) -> Option<()> {
    need(sorted(a) == sorted(b))
}

fn climb(tag: &str, x: Dg, up: &[(u64, Dg)]) -> Dg {
    up.iter().fold(x, |x, s| if s.0 == 1 { hx(tag, &[&s.1, &x]) } else { hx(tag, &[&x, &s.1]) })
}

/// The root of the tree of chunks above x, by a path.
fn above(x: &Dg, p: &Mem) -> Option<Dg> {
    need(*x != Z && p.ch.len() <= CH && p.ch.contains(x))?;
    Some(climb("nd", chunk(&p.ch), &p.up))
}

fn in_name(x: &Dg, kind: u64, p: &Mem) -> Option<Dg> {
    need(p.up.len() <= DL && p.jn.len() <= DJ)?;
    Some(climb("jn", hx("list", &[&[kind, p.up.len() as u64, 0, 0], &above(x, p)?]), &p.jn))
}

fn on_stretch(a: &Dg, s: &Hd, p: &Mem) -> Option<()> {
    need(*a == hw(s, 0) || in_name(a, ANC, p) == Some(hw(s, 2)))
}

fn stamp(a: &Dg, e: u64, n: &Dg) -> Option<Dg> {
    need(e <= ELAST && *n != eps(TG))?;
    Some(tick(a, e, n))
}

fn choose(h: &Hd, side: bool) -> Hd {
    let bits = h[3].wrapping_add((side as u64) << h[2].min(63));
    hd(ROUTED, [h[1], h[2] + 1, bits], [hw(h, 0), hw(h, 1), hw(h, 2), hw(h, 3 + side as usize), Z])
}

/// RoutedJoin's conditions and fields, with a given type and name.
fn join(l: &Hd, r: &Hd, ty: u64, set: Dg) -> Out {
    need(l[1..4] == r[1..4] && hw(l, 2) == hw(r, 2) && hw(l, 1) == hw(r, 0) && l[20].max(r[20]) < DJ as u64)?;
    Some(hd(ty, [l[1], l[2], l[3]], [hw(l, 0), hw(r, 1), hw(l, 2), set, nw(1 + l[20].max(r[20]))]))
}

fn halve(h: &Hd, words: Vec<Dg>, w: &Step) -> Out {
    need(h[2] < DEEPEST)?;
    for (b, l) in w.right.iter().enumerate() {
        need(l.members().iter().all(|x| spell(route(&hw(h, 2), x), h[2], 1) == b as u64))?;
    }
    same(words, [w.right[0].members(), w.right[1].members()].concat())?;
    Some(hd(HALVES, [h[1], h[2], h[3]], [hw(h, 0), hw(h, 1), hw(h, 2), name(&w.right[0], TG)?, name(&w.right[1], TG)?]))
}

fn flatten(h: &Hd, words: Vec<Dg>, w: &Step) -> Out {
    same(words, w.right[0].members())?;
    Some(hd(FLAT, [h[1], h[2], h[3]], [hw(h, 0), hw(h, 1), hw(h, 2), name(&w.right[0], TG)?, nw(h[20])]))
}

fn absent(bank: &Hd, x: &Dg, c: &Cell) -> Option<()> {
    let y = route(&hw(bank, 2), x);
    need(bank[1] < ELAST && *x != Z && bank[2] <= DEEPEST && spell(y, 0, bank[2]) == bank[3] && !c.words.contains(x))?;
    let sides = c.up.iter().enumerate().fold(0, |s, (i, u)| s | ((u.0 == 1) as u64) << i);
    need(
        c.up.len() == CB
            && sides == spell(y, bank[2], CB as u64)
            && climb("bn", levels(&c.words, CD)[CD][0], &c.up) == hw(bank, 3),
    )
}

fn clear_open(b: &Hd, x: &Dg, c: &Cell) -> Out {
    absent(b, x, c)?;
    Some(hd(SEG, [b[1], b[1] + 1, 0], [hw(b, 0), hw(b, 1), sequence(b[1], &[*x]), Z, Z]))
}

fn clear_extend(s: &Hd, b: &Hd, x: &Dg, c: &Cell) -> Out {
    absent(b, x, c)?;
    need(hw(s, 1) == hw(b, 0) && s[2] == b[1])?;
    Some(hd(SEG, [s[1], s[2] + 1, 0], [hw(s, 0), hw(b, 1), extend(hw(s, 2), &[*x]), Z, Z]))
}

fn note_start(n: &Note) -> Out {
    need(n.v <= MAXV && n.e0 <= ELAST && n.cm() != Z)?;
    Some(n.secret())
}

fn bind(s: &Hd, secret: &Hd) -> Out {
    need(s[1] <= s[2])?;
    let nf: Vec<Dg> = (s[1]..s[2]).map(|e| hx("nf", &[&hw(secret, 3), &nw(e)])).collect();
    need(sequence(s[1], &nf) == hw(s, 2))?;
    Some(hd(CLEAR, [s[1], s[2], secret[1]], [hw(s, 0), hw(s, 1), hw(secret, 0), hw(secret, 1), Z]))
}

fn old_live_open(c: &Hd, b: &Hd, p: &Mem) -> Out {
    need(c[4..12] == b[4..12] && c[1] == c[3] && c[1] == b[1] && c[2] == c[1] + 1 && p.up.len() == CD && p.jn.len() == CB)?;
    need(climb("bn", above(&hw(c, 3), p)?, &p.jn) == hw(b, 3))?;
    Some(hd(LIVE, [c[2], 0, 0], [Z, hw(c, 1), hw(c, 2), Z, Z]))
}

fn live_on(l: &Hd, c: &Hd, cross: bool) -> Out {
    need(hw(l, 2) == hw(c, 2) && l[1] == c[1])?;
    need(if cross { c[2] == c[1] + 1 && hw(c, 1) == entry(&hw(l, 1), c[2]) } else { hw(c, 0) == hw(l, 1) })?;
    Some(hd(LIVE, [c[2], 0, 0], [Z, hw(c, 1), hw(l, 2), Z, Z]))
}

fn range_open(r: &Hd, ty: u64, h: &Hd, up: &Up) -> Out {
    let h: Hd = [&[ty], &h[1..]].concat().try_into().unwrap();
    need(up.len() <= RANGE_PATH && climb("rn", range_leaf(&h), up) == hw(r, 2))?;
    Some(h)
}

fn tree_down(t: &Hd, levels: &[([Dg; 4], usize)]) -> Out {
    need(levels.len() == LV)?;
    let end = levels.iter().try_fold(hw(t, 3), |r, l| (hx("bt", &[&l.0.concat()]) == r).then(|| l.0[l.1.min(3)]))?;
    Some(hd(TREE, [t[1], 0, 0], [hw(t, 0), hw(t, 1), hw(t, 2), end, Z]))
}

fn tree_open(t: &Hd, b: &Hd) -> Out {
    let bank = hd(BANK, [t[1], b[2], b[3]], [hw(t, 0), hw(t, 1), hw(t, 2), hw(b, 3), Z]);
    need(b[2] <= DEEPEST && b[3] < 1 << 32 && bank_leaf(&bank) == hw(t, 3))?;
    Some(bank)
}

fn bank_of(tree: &Hd, y: &Epoch) -> Out {
    tree_open(&y.levels.chunks(LV).try_fold(*tree, |t, l| tree_down(&t, l))?, &y.bank)
}

/// The net value of an Act, modulo 2^72.
fn net(h: &Hd) -> u128 {
    (h[1] as u128 + ((h[2] as u128) << 64)) % (1 << 72)
}

fn act(a: Dg, net: u128, list: Dg) -> Hd {
    hd(ACTS, [net as u64, (net >> 64) as u64 & 255, 0], [Z, a, list, Z, Z])
}

fn minus(v: u64) -> u128 {
    (1 << 72) - v as u128
}

fn fee(f: &Fee, net: u128) -> Option<Dg> {
    let vbal = f.vbal as i64;
    need(f.fee <= f.feemax && f.feemax <= MAXV && vbal.unsigned_abs() <= MAXV && f.e <= ELAST && f.change() != Z)?;
    need(net % (1 << 72) == (vbal as i128 + f.feemax as i128).rem_euclid(1 << 72) as u128)?;
    Some(f.root())
}

fn spend_root(nid: &Dg, mk: &Dg, e: u64, theta: &Dg, ak: &Dg) -> Option<Dg> {
    need(e < ELAST)?;
    let pair = [e, e + 1].map(|e| hx("nf", &[mk, &nw(e)]));
    Some(action_root(&hx("rk", &[&hx("sp", &[theta, nid]), ak]), &pair))
}

/// The approval roots and the new state.
fn walk(s: &Dg, w: &Walk) -> Option<(Vec<Dg>, Dg)> {
    let state = if w.resumed { hx("aw", &[&w.avk, &w.m, &w.top]) } else { hx("as", &[&w.avk, &w.m, &w.top, &nw(w.seat)]) };
    need(state == *s && !w.links.is_empty())?;
    let (mut c, mut roots) = (w.top, vec![]);
    for l in &w.links {
        let kind = (l.kind == 1) as usize;
        let word = hx(["rk", "fcw"][kind], &[&l.x, &hx("ak", &[&w.avk, &l.beta])]);
        need(c == hx("c", &[&l.below, &nw(kind as u64), &word]))?;
        c = l.below;
        roots.push(hx(["au", "af"][kind], &[&word, &w.m]));
    }
    Some((roots, if c == c0() { Z } else { hx("aw", &[&w.avk, &w.m, &c]) }))
}

fn close(a: Dg, list: &Dg) -> Hd {
    hd(STAMP, [0; 3], [Z, a, canonical(WD, &[hx("wd", &[list])]), Z, Z])
}

fn pay(w: &Step, [l, r, s]: &[Hd; 3]) -> Out {
    let (a, kept) = (w.anchor, List::new(w.left[0].words.iter().take(CH - SLOTS - 1).copied().collect()));
    let step = &w.name[3..];
    let (from_act, stretch) = (step.contains('A'), step.contains('S'));
    let lives = [step.starts_with('L').then_some(l), (step.contains("LL") || step.contains("AL")).then_some(r)];
    need(!stretch || a == hw(s, 1))?;
    need(if from_act { a == hw(l, 1) && kept.name(ACT) == hw(l, 2) } else { kept.members().is_empty() })?;
    let (mut words, mut sum) = (vec![], if from_act { net(l) } else { 0 });
    for (i, x) in w.slots.iter().enumerate() {
        let live = lives.get(i).copied().flatten();
        need(live.is_none() || x.kind == Use::Spend)?;
        words.push(match x.kind {
            Use::Idle => Z,
            Use::Output => {
                let o = Output { theta: x.theta, rcm: x.note.rcm, pk: x.pk, v: x.note.v, au: x.note.ak };
                need(o.v <= MAXV)?;
                sum += minus(o.v);
                action_root(&o.rk(), &o.pair())
            }
            Use::Spend => {
                let n = &x.note;
                note_start(n)?;
                let (at, e) = match live {
                    Some(h) => need(hw(h, 2) == n.nid()).map(|_| (hw(h, 1), h[1]))?,
                    None => (tick(&x.before, n.e0, &in_name(&n.cm(), TG, &Mem { jn: vec![], ..x.born.clone() })?), n.e0),
                };
                need(at == a || stretch && on_stretch(&at, s, &x.lift).is_some())?;
                sum += n.v as u128;
                spend_root(&n.nid(), &n.mk(), e, &x.theta, &n.ak)?
            }
        });
    }
    let acted = from_act || words.iter().any(|x| *x != Z);
    need(acted || w.with_fee && w.fee.feemax == 0)?;
    words.extend(&kept.words);
    words.resize(CH - 1, Z);
    words.push(if w.with_fee { fee(&w.fee, sum)? } else { Z });
    let list = List::new(words).name(ACT);
    Some(if w.with_fee { hd(BUN, [0; 3], [Z, a, list, Z, Z]) } else { act(a, sum, list) })
}

fn read(w: &Step, range: &Hd, before: &Hd) -> Out {
    let own = w.name.starts_with("Sync");
    let mut seg = (w.name == "ReadExtend").then_some(*before);
    let mut live = (w.name == "SyncExtend").then_some(*before);
    for (i, y) in w.read.epochs.iter().enumerate() {
        let tree = range_open(range, TREE, &y.tree, &y.up)?;
        let bank = bank_of(&tree, y)?;
        if own {
            let clear = bind(&clear_open(&bank, &w.note.nf(bank[1]), &y.cell)?, &note_start(&w.note)?)?;
            live = Some(match &live {
                Some(l) => live_on(l, &clear, i == 0 && w.read.cross)?,
                None => old_live_open(&clear, &bank_of(&tree, &w.read.birth)?, &w.member)?,
            });
        } else {
            seg = Some(seg.map_or_else(|| clear_open(&bank, &y.word, &y.cell), |s| clear_extend(&s, &bank, &y.word, &y.cell))?);
        }
    }
    need(!w.read.epochs.is_empty())?;
    let object = if own { live? } else { seg? };
    let kept = |i: usize| w.bag.filter(|_| w.picks[i] > 0).map_or(Z, |b| hw(&b, w.picks[i].min(5) - 1));
    Some(if w.read.into_bag { hd(BAG, [0; 3], [hroot(range), hroot(&object), kept(2), kept(3), kept(4)]) } else { object })
}

/// The header that a step outputs from the inputs in its witness, if its conditions hold.
pub fn output(w: &Step) -> Out {
    let mut input = w.inputs;
    for (i, asked) in STEPS.iter().find(|s| s.0 == w.name)?.1.iter().enumerate() {
        let ty = input[i][0];
        need(match asked {
            Input::No | Input::Any => true,
            Input::Is(t) => ty == *t,
            Input::Routed => ty == ROUTED || ty == HALVES,
            Input::RoutedOrFlat => ty == ROUTED || ty == HALVES || ty == FLAT,
        })?;
        if !matches!(asked, Input::No | Input::Any) {
            general(&input[i])?;
        }
        if ty == HALVES && matches!(asked, Input::Routed | Input::RoutedOrFlat) {
            input[i] = choose(&input[i], w.sides[i]);
        }
    }
    let out = table(w, &input)?;
    general(&out)?;
    Some(out)
}

fn table(w: &Step, input: &[Hd; 3]) -> Out {
    let [l, r, x] = input;
    let (a, e) = (w.anchor, w.epoch);
    let left = || [w.left[0].members(), w.left[1].members()].concat();
    // the lists of the first and second input, an absent one counting as empty
    let opened = |kind, first: Option<&Hd>, second: Option<&Hd>, at: usize| {
        let of = |h: Option<&Hd>| h.map_or(eps(kind), |h| hw(h, at));
        need(name(&w.left[0], kind)? == of(first) && name(&w.left[1], kind)? == of(second))
    };
    let sum = |added: &[Dg]| same([&left()[..], added].concat(), w.right[0].members()).and(name(&w.right[0], ACT));
    let whole = || opened(TG, Some(l), None, 3).or(need(hx("jn", &[&name(&w.left[0], TG)?, &name(&w.left[1], TG)?]) == hw(l, 3)));
    let stamps = || {
        let n = w.stamps.min(2);
        let end = (0..n).try_fold(a, |a, i| stamp(&a, e, &name(&w.left[i], TG)?))?;
        need(w.r0 != Z && w.left[n..].iter().all(|l| name(l, TG) == Some(eps(TG))))?;
        Some(hd(ROUTED, [e, 0, 0], [a, end, w.r0, Z, nw((n == 2) as u64)]))
    };
    let word = |i: usize| w.words.get(i).copied().unwrap_or(Z);
    let tree = |root: Dg| hd(TREE, [l[1], 0, 0], [hw(l, 0), hw(l, 1), hw(l, 2), root, Z]);
    let range = |root: Dg| hd(RANGE, [0; 3], [Z, Z, root, Z, Z]);
    let equal_net = || need(l[1] == r[1] && l[4..16] == r[4..16]);
    let meet = || need(hw(l, 1) == hw(r, 0) && l[2] == r[1]);
    let later = || need(le4(&hw(l, 3)) < le4(&hw(r, 4)));
    let lifted = || [&l[..8], &r[8..12], &l[12..]].concat().try_into().ok();
    let nf = |mk: &Dg, e: u64| hx("nf", &[mk, &nw(e)]);
    match w.name {
        "HeapStart" => Some(hd(HEAP, [e, 0, 0], [a, stamp(&a, e, &w.word)?, w.word, Z, Z])),
        "HeapAdd" => Some(hd(
            HEAP,
            [l[1], l[2] + 1, 0],
            [hw(l, 0), stamp(&hw(l, 1), l[1], &w.word)?, hx("jn", &[&hw(l, 2), &w.word]), Z, Z],
        )),
        "HeapRoute" => need(w.r0 != Z).map(|_| hd(ROUTED, [l[1], 0, 0], [hw(l, 0), hw(l, 1), w.r0, hw(l, 2), nw(l[2])])),
        "StampRoute" => need(w.r0 != Z).and(Some(hd(ROUTED, [e, 0, 0], [a, stamp(&a, e, &w.word)?, w.r0, w.word, Z]))),
        "EmptyRoute" => need(w.r0 != Z).map(|_| hd(ROUTED, [e, 0, 0], [a, a, w.r0, eps(TG), Z])),
        "RoutedJoin" => join(l, r, ROUTED, hx("jn", &[&hw(l, 3), &hw(r, 3)])),
        "Choose" => need(w.inputs[0][0] == HALVES).map(|_| *l),
        "Halve" => whole().and(halve(l, left(), w)),
        "JoinHalve" => opened(TG, Some(l), Some(r), 3).and(halve(&join(l, r, ROUTED, Z)?, left(), w)),
        "StampsHalve" => halve(&stamps()?, left(), w),
        "Flatten" => whole().and(flatten(l, left(), w)),
        "JoinFlatten" => opened(TG, Some(l), Some(r), 3).and(flatten(&join(l, r, FLAT, Z)?, left(), w)),
        "StampsFlatten" => flatten(&stamps()?, left(), w),
        "Store" | "JoinStore" => {
            let l = &if w.name == "Store" {
                whole().map(|_| *l)
            } else {
                opened(TG, Some(l), Some(r), 3).and(join(l, r, ROUTED, Z))
            }?;
            need(l[1] < ELAST && hw(l, 0) == entry(&a, l[1]))?;
            let placed =
                |(j, c): (usize, &Vec<Dg>)| c.iter().all(|x| *x == Z || spell(route(&hw(l, 2), x), l[2], CB as u64) == j as u64);
            need(w.cells.0.iter().enumerate().all(placed))?;
            same(left(), List::new(w.cells.0.concat()).members())?;
            Some(hd(BANK, [l[1], l[2], l[3]], [hw(l, 0), entry(&hw(l, 1), l[1] + 1), hw(l, 2), w.cells.name(), Z]))
        }
        "BankPair" => equal_net().map(|_| hd(PAIR, [l[1], 0, 0], [hw(l, 0), hw(l, 1), hw(l, 2), bank_leaf(l), bank_leaf(r)])),
        "PairJoin" => equal_net().map(|_| hd(PAIR, [l[1], 0, 0], [hw(l, 0), hw(l, 1), hw(l, 2), hw(l, 3), hw(r, 3)])),
        "TreeJoin" => equal_net().map(|_| tree(hx("bt", &[&l[16..], &r[16..]]))),
        "Raise" => Some(tree(hx("bt", &[&[hw(l, 3); 4].concat()]))),
        "TreeDown" => tree_down(l, &w.levels),
        "TreeOpen" => tree_open(l, &w.header),
        "RangeStartTree" | "RangeStartSeg" | "RangeStartStretch" => Some(range(range_leaf(l))),
        "RangeJoin" => Some(range(hx("rn", &[&hw(l, 2), &hw(r, 2)]))),
        "RangeEmpty" => Some(range(Z)),
        "RangeSub" => need(hx("rn", &[&word(0), &word(1)]) == hw(l, 2)).map(|_| range(word(w.sides[0] as usize))),
        "RangeOpenTree" => range_open(l, TREE, &w.header, &w.up),
        "RangeOpenSeg" => range_open(l, SEG, &w.header, &w.up),
        "RangeOpenStretch" => range_open(l, STRETCH, &w.header, &w.up),
        "ClearOpen" => clear_open(l, &w.word, &w.cell),
        "ClearExtend" => clear_extend(l, r, &w.word, &w.cell),
        "ClearJoin" => {
            meet().and(need(r[1] + w.words.len() as u64 == r[2] && sequence(r[1], &w.words) == hw(r, 2)))?;
            Some(hd(SEG, [l[1], r[2], 0], [hw(l, 0), hw(r, 1), extend(hw(l, 2), &w.words), Z, Z]))
        }
        "NoteStart" => note_start(&w.note),
        "Bind" => bind(l, r),
        "LiveOpen" => Some(hd(
            LIVE,
            [l[1], 0, 0],
            [Z, tick(&a, l[1], &in_name(&hw(l, 1), TG, &Mem { jn: vec![], ..w.member.clone() })?), hw(l, 0), Z, Z],
        )),
        "OldLiveOpen" => old_live_open(l, r, &w.member),
        "LiveExtend" => live_on(l, r, false),
        "LiveCross" => live_on(l, r, true),
        "StretchStart" => stamp(&a, e, &w.word).map(|b| hd(STRETCH, [0; 3], [a, b, canonical(ANC, &[b]), Z, Z])),
        "StretchJoin" => need(hw(l, 1) == hw(r, 0))
            .map(|_| hd(STRETCH, [1 + l[1].max(r[1]), 0, 0], [hw(l, 0), hw(r, 1), hx("jn", &[&hw(l, 2), &hw(r, 2)]), Z, Z])),
        "LiveShift" | "ActExtend" | "BunExtend" | "StampExtend" => on_stretch(&hw(l, 1), r, &w.member).and(lifted()),
        "SpendAttach" => need(hw(l, 2) == hw(r, 0) && r[2] <= MAXV && l[1] < ELAST)
            .map(|_| hd(SPH, [r[2], 0, 0], [nf(&hw(r, 3), l[1]), hw(l, 1), hw(l, 2), hw(r, 2), nf(&hw(r, 3), l[1] + 1)])),
        "SpendRoot" => need(w.note.pk() == hw(l, 3)).map(|_| {
            let rk = hx("rk", &[&hx("sp", &[&w.output.theta, &hw(l, 2)]), &w.note.ak]);
            act(hw(l, 1), l[1] as u128, canonical(ACT, &[action_root(&rk, &[hw(l, 0), hw(l, 4)])]))
        }),
        "OutputAttach" => need(w.output.v <= MAXV).map(|_| hd(OUH, [w.output.v, 0, 0], [w.output.rcm, w.output.pk, Z, Z, Z])),
        "OutputRoot" => {
            let o = Output { rcm: hw(l, 0), pk: hw(l, 1), v: l[1], ..w.output.clone() };
            Some(act(a, minus(o.v), canonical(ACT, &[action_root(&o.rk(), &o.pair())])))
        }
        "ActSum" => {
            opened(ACT, Some(l), Some(r), 2).and(need(hw(l, 1) == hw(r, 1))).and(Some(act(hw(l, 1), net(l) + net(r), sum(&[])?)))
        }
        "FeeJoin" => opened(ACT, Some(l), None, 2).and(Some(hd(BUN, [0; 3], [Z, hw(l, 1), sum(&[fee(&w.fee, net(l))?])?, Z, Z]))),
        "FeeStart" => need(w.fee.feemax == 0).and(Some(hd(BUN, [0; 3], [Z, a, canonical(ACT, &[fee(&w.fee, 0)?]), Z, Z]))),
        "AuthWalk" => {
            let (roots, state) = walk(&hw(r, 3), &w.walk)?;
            opened(ACT, None, Some(r), 2).and(Some(hd(AUTHS, [0; 3], [Z, Z, sum(&roots)?, state, hw(r, 4)])))
        }
        "AuthJoin" | "JoinClose" | "WalkJoin" | "WalkJoinClose" => {
            let (roots, state) = if w.name.starts_with("Walk") { walk(&hw(r, 3), &w.walk)? } else { (vec![], hw(r, 3)) };
            opened(ACT, Some(l), Some(r), 2).and(later()).and(need(state == Z))?;
            let list = sum(&roots)?;
            Some(if w.name.ends_with("Close") {
                close(hw(l, 1), &list)
            } else {
                hd(BUN, [0; 3], [Z, hw(l, 1), list, hw(r, 4), Z])
            })
        }
        "Close" => Some(close(hw(l, 1), &hw(l, 2))),
        "Gather" | "Gather1" | "LiftGather" => {
            opened(WD, Some(l), (w.name != "Gather1").then_some(r), 2)?;
            match w.name {
                "Gather" => need(hw(l, 1) == hw(r, 1))?,
                "LiftGather" => need(hw(l, 1) == hw(x, 1)).and(on_stretch(&hw(r, 1), x, &w.member))?,
                _ => (),
            }
            same(left(), [w.right[0].members(), w.right[1].members()].concat()).and(name(&w.right[1], WD))?;
            Some(hd(STAMP, [0; 3], [Z, hw(l, 1), name(&w.right[0], WD)?, Z, Z]))
        }
        "StackAct" | "StackStamp" => {
            let (kind, d) = (if l[0] == ACTS { ACT } else { WD }, w.left[0].depth.max(w.left[1].depth));
            opened(kind, Some(l), Some(r), 2).and(need(hw(l, 1) == hw(r, 1) && d < DL))?;
            let padded = |x: &List| [&x.words[..], &vec![Z; (CH << d) - x.words.len()]].concat();
            let list = List { words: [padded(&w.left[0]), padded(&w.left[1])].concat(), depth: d + 1 }.name(kind);
            Some(if kind == ACT { act(hw(l, 1), net(l) + net(r), list) } else { hd(STAMP, [0; 3], [Z, hw(l, 1), list, Z, Z]) })
        }
        "TickLive" | "TickAct" | "TickBun" | "TickStamp" => {
            let end = w.words.iter().try_fold(hw(l, 1), |a, n| stamp(&a, e, n))?;
            need(e <= ELAST).and([&l[..8], &end, &l[12..]].concat().try_into().ok())
        }
        "IdStamp" | "IdBun" | "IdAct" | "IdAuths" | "IdRange" => Some(*l),
        "Bag1" | "Bag2" => {
            let offer = |h: &Hd| {
                (0..5)
                    .map(|i| {
                        if h[0] == BAG {
                            hw(h, i)
                        } else if i == 0 {
                            hroot(h)
                        } else {
                            Z
                        }
                    })
                    .collect::<Vec<_>>()
            };
            let offered = [vec![Z], offer(l), if w.name == "Bag2" { offer(r) } else { vec![Z; 5] }].concat();
            Some(hd(BAG, [0; 3], w.picks.map(|i| offered[i.min(10)])))
        }
        "BindStart" => Some(hd(BINDCUR, [e, 0, 0], [hroot(l), sequence(e, &[]), Z, Z, Z])),
        "BindMove" => need(hroot(&w.header) == hw(l, 0)).map(|_| {
            let words: Vec<Dg> =
                (0..w.moves as u64).map(|i| nf(&hw(&w.header, 3), l[1].wrapping_add(l[2]).wrapping_add(i))).collect();
            hd(BINDCUR, [l[1], l[2].wrapping_add(w.moves as u64), 0], [hw(l, 0), extend(hw(l, 1), &words), Z, Z, Z])
        }),
        "BindEnd" => {
            need(hroot(&w.header) == hw(r, 0) && l[1] == r[1] && hw(l, 2) == hw(r, 1) && l[2] == r[1].wrapping_add(r[2]))
                .map(|_| hd(CLEAR, [l[1], l[2], w.header[1]], [hw(l, 0), hw(l, 1), hw(&w.header, 0), hw(&w.header, 1), Z]))
        }
        "JoinStart" => Some(hd(JOINCUR, [e, 0, 0], [w.word, w.word, sequence(e, &[]), Z, Z])),
        "JoinMove" => {
            let k = l[2].wrapping_add(w.words.len() as u64);
            Some(hd(JOINCUR, [l[1], k, 0], [hw(l, 0), extend(hw(l, 1), &w.words), extend(hw(l, 2), &w.words), Z, Z]))
        }
        "JoinEnd" => {
            meet().and(need(hw(l, 2) == hw(x, 0) && r[1] == x[1] && r[2] == x[1].wrapping_add(x[2]) && hw(r, 2) == hw(x, 2)))?;
            Some(hd(SEG, [l[1], r[2], 0], [hw(l, 0), hw(r, 1), hw(x, 1), Z, Z]))
        }
        "ReadOpen" | "ReadExtend" | "SyncOpen" | "SyncExtend" => read(w, l, r),
        _ => pay(w, input),
    }
}
