//! Odd shapes, planted lies, changed advice and spoiled proofs. Run with --test-threads=1: the C code has global state.
use list_proof::{circuit::*, gadgets::*, lists::*, plan::*, proofs::*};
use prover::{
    cx::*,
    field::{kinv, kmul},
    hash::{bytes_of, prg, Dg},
    shape::Shape,
};

const UNIT: u32 = 1088;
const FIRST: Dg = [7; 4];
/// A body with n actions. types gives the fat groups; len is the memo's length in words, or None for the exact one.
fn body(seed: u64, n: usize, types: u64, format: u8, branch: u32, expiry: u32, len: Option<usize>) -> Vec<u8> {
    let c = n.div_ceil(4);
    let fat = |r: usize| types >> (r % 61) & 1 == 1;
    let len = len.unwrap_or((1 + c.div_ceil(8) + 87 * c + 1679 * (0..c).filter(|&r| fat(r)).count() + 54) / 32);
    let random = |s, k: usize| bytes_of(&prg(&[seed; 4], s, k.div_ceil(8)))[..k].to_vec();
    let mut memo = random(1, 32 * len);
    (0..c.min(8 * memo.len().saturating_sub(1)))
        .for_each(|r| memo[1 + r / 8] = memo[1 + r / 8] & !(1 << (r % 8)) | (fat(r) as u8) << (r % 8));
    memo.first_mut().map(|b| *b = format);
    let head = [&(n as u16).to_le_bytes()[..], &[1], &[0; 8], &branch.to_le_bytes(), &expiry.to_le_bytes()].concat();
    let b = [head, random(2, 32 * c), (len as u16).to_le_bytes().to_vec(), memo, random(3, 43 + 64 * n)].concat();
    [&(b.len() as u32).to_le_bytes()[..], &[0; 32], &b].concat()
}
fn plain_body(seed: u64, c: usize, types: u64) -> Vec<u8> {
    body(seed, 4 * c, types, 11, 1, 8760 + 640 * (seed % 3 == 0) as u32, None)
}
/// Eight blocks; those with an even number have a mint.
fn unit(blocks: &[Vec<Vec<u8>>]) -> Vec<u8> {
    let block = |k: usize| {
        let b = blocks.get(k).cloned().unwrap_or_default();
        let mint = if k % 2 == 0 { [&[1, 0, 0, 0][..], &[9; 32], &[1, 0, 0, 0]].concat() } else { vec![0; 8] };
        [(b.len() as u32).to_le_bytes().to_vec(), b.concat(), mint].concat()
    };
    [(0..8).flat_map(block).collect(), vec![0; 64]].concat()
}
/// Whether the circuit, with one check left out, proves the tuple of the list of these excerpts.
fn passes(blocks: &[u8], w: Work, mut listed: Vec<Cut>, off: &'static str) -> Result<bool, Vec<&'static str>> {
    let (roots, list) = (serve(&Keys::new(), UNIT, blocks).0, list(&Keys::new(), UNIT, &mut listed));
    let mut lay = Layout::new(&FIRST);
    lay.faults.off = off;
    let phi = lay.add(w, |phi| tuple(UNIT, &roots, phi, &list).unwrap().0).ok_or_else(|| lay.faults.failed.clone())?;
    Ok(lay.state == {
        let mut s = idle(&hash2(CHAIN, &FIRST, &hash(TUPLE, &tuple(UNIT, &roots, &phi, &list).unwrap().0)));
        s[COUNT] = 2;
        s
    })
}
fn sample() -> Vec<u8> {
    let first =
        vec![plain_body(1, 1, 0), plain_body(2, 1, 1), plain_body(3, 2, 2), plain_body(4, 19, 0x5a5a5), plain_body(5, 1, 0)];
    unit(&[first, vec![], (10..30).map(|s| plain_body(s, 1, s)).collect(), vec![plain_body(6, 3, 5)]])
}

#[test]
fn x_generates_the_group() {
    assert!([3, 5, 17, 257, 641, 65537, 6700417].iter().all(|p| power(u64::MAX / p) != 1));
}

#[test]
fn every_shape_is_proved() {
    let mut all = vec![];
    for c in (1..=34).chain([56, 57, 63, 64, 65, 127, 128, 129, 500, 1016, 1017, 1023]) {
        all.extend([0, !0, 0x123456789abcdef, 1 << ((c - 1) % 61)].map(|t| plain_body(c as u64 ^ t, c, t)));
    }
    for (c, len) in
        [1, 2, 3, 9, 300, 1023].iter().flat_map(|&c| [0, 1, 4, 7, 8, 9, 56, 59, 112, 128, 129, 5000, 65535].map(|l| (c, Some(l))))
    {
        for (n, format, branch, expiry) in
            [(4 * c, 11, 1, 9000), (4 * c, 2, 1, 9000), (4 * c - 1, 11, 1, 9000), (4 * c, 11, 2, 9000), (4 * c, 11, 1, 0)]
        {
            all.push(body(all.len() as u64, n, 6, format, branch, expiry, len));
        }
    }
    all.extend([(4095, 3), (0, 1), (0, 4)].map(|(n, len)| body(0, n, 0, 11, 1, 9000, Some(len))));
    for part in all.chunks(40) {
        let blocks = unit(&part.chunks(9).map(|b| b.to_vec()).collect::<Vec<_>>());
        let cuts = serve(&Keys::new(), UNIT, &blocks).1;
        assert_eq!(passes(&blocks, work(&blocks, &cuts), cuts, ""), Ok(true));
    }
    // two proofs in one block, and an empty unit
    for blocks in [unit(&[(0..PER as u64 + 3).map(|s| plain_body(s, 1, s)).collect()]), unit(&[])] {
        let cuts = serve(&Keys::new(), UNIT, &blocks).1;
        assert_eq!(passes(&blocks, work(&blocks, &cuts), cuts, ""), Ok(true));
    }
}

#[test]
fn lies_are_refused_by_the_check_that_is_there_for_them() {
    let blocks = sample();
    let cuts = serve(&Keys::new(), UNIT, &blocks).1;
    let extra = unit(&[vec![plain_body(99, 1, 0)]]);
    let (extra_cut, extra) =
        (serve(&Keys::new(), UNIT, &extra).1, work(&extra, &serve(&Keys::new(), UNIT, &extra).1).tiles[0].clone());
    type Lie<'a> = (&'static str, &'static str, Box<dyn Fn(&mut Work, &mut Vec<Cut>) + 'a>);
    // leaves out the last member: its tile, its deferred bundle and its three groups
    let last = |w: &mut Work, c: &mut Vec<Cut>| {
        (w.tiles.pop_back(), w.deferred.pop_back(), c.truncate(c.len() - 3));
        w.walks.iter().rposition(|s| s.act == Act::Tile).unwrap()
    };
    let lies: Vec<Lie> = vec![
        ("a wtxid is left out", "end: tiles", Box::new(|w, c| (w.tiles[0].slots[1].how = Use::Empty, c.remove(1)).0)),
        (
            "a member is taken for empty",
            "empty",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks[i].act = Act::Zero
            }),
        ),
        (
            "a member is taken for the mints",
            "mints",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks[i].act = Act::Mints
            }),
        ),
        (
            "the walk stops early",
            "end: walk",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks.truncate(i)
            }),
        ),
        (
            "a right child is not pushed",
            "push",
            Box::new(|w, c| {
                let i = last(w, c);
                let j = (0..i).rev().find(|&j| w.walks[j].act == Act::Upper && w.walks[j].top.is_some()).unwrap();
                (w.walks[j].top, w.walks[i - 1].top) = (None, w.walks[i].top);
                w.walks.remove(i);
            }),
        ),
        (
            "a node is opened without its right child",
            "open",
            Box::new(|w, c| {
                let i = last(w, c);
                let j = (0..i).rev().find(|&j| w.walks[j].act == Act::Upper && w.walks[j].top.is_some()).unwrap();
                (w.walks[j].children[1], w.walks[j].top, w.walks[i - 1].top) = ([0; 4], None, w.walks[i].top);
                w.walks.remove(i);
            }),
        ),
        (
            "a word of the stack is skipped",
            "pop",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks[i - 1].top = w.walks[i].top;
                w.walks.remove(i);
            }),
        ),
        ("a memo is taken for missing", "memo", Box::new(|w, c| (w.tiles[0].slots[0].how = Use::NoMemo, c.remove(0)).0)),
        ("another format is shown", "memo", Box::new(|w, c| (w.tiles[0].slots[0].head.words[0] ^= 1, c.remove(0)).0)),
        ("a tag is changed", "memo", Box::new(|w, c| (w.tiles[0].slots[0].head.words[0] ^= 1 << 16, c[0].n ^= 1 << 56).0)),
        ("a deferred bundle is dropped", "end: deferred", Box::new(|w, c| (w.deferred.pop_back(), c.truncate(c.len() - 3)).1)),
        (
            "a wrong count of fat groups",
            "claim",
            Box::new(|w, c| (w.deferred.back_mut().unwrap().1[0].fat = 1, c.truncate(c.len() - 3)).1),
        ),
        ("three groups are read as one", "groups", Box::new(|_, _| {})),
        (
            "a pair's hashes are swapped",
            "cells",
            Box::new(|w, c| {
                w.deferred[0].0.as_mut().unwrap().groups.swap(0, 1);
                (c[2].w, c[3].w) = (c[3].w, c[2].w);
            }),
        ),
        ("a wide bundle's hash is changed", "cells", Box::new(|w, c| (w.deferred[1].1[1].groups[0][0] ^= 1, c[12].w ^= 1).0)),
        (
            "a wtxid is added beside a short tree",
            "pass",
            Box::new(|w, c| {
                w.tiles[0].slots.resize(8, Small::default());
                (w.tiles[0].slots.push(extra.slots[0].clone()), c.push(extra_cut[0])).0
            }),
        ),
        (
            "a tile is added outside the chain",
            "tile",
            Box::new(|w, c| (w.tiles.push_back(Tile { used: false, ..extra.clone() }), c.push(extra_cut[0])).0),
        ),
        (
            "another bundle is resumed",
            "resume",
            Box::new(|w, c| {
                let other = unit(&[vec![plain_body(98, 2, 0)]]);
                let cuts = serve(&Keys::new(), UNIT, &other).1;
                let mut p = work(&other, &cuts).deferred[0].clone();
                p.0.as_mut().unwrap().before = [1; 4];
                (w.deferred.push_front(p), c.extend(cuts));
            }),
        ),
        (
            "another tile is taken for a member",
            "take",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks[i].children[1] = hash(WTXID, &extra.slots[0].wtxid);
                (w.tiles.push_back(extra.clone()), c.push(extra_cut[0])).0
            }),
        ),
        (
            "an empty word is popped",
            "pop",
            Box::new(|w, c| {
                let i = last(w, c);
                w.walks[i - 1].top.as_mut().unwrap().1 = [0; 4];
                w.walks[i].act = Act::Zero
            }),
        ),
    ];
    assert_eq!(passes(&blocks, work(&blocks, &cuts), cuts.clone(), ""), Ok(true));
    let mut all = true;
    for (name, check, lie) in &lies {
        let (mut w, mut c) = (work(&blocks, &cuts), cuts.clone());
        lie(&mut w, &mut c);
        if *check == "groups" {
            let wide = w.deferred.pop_back().unwrap().1;
            let slot = &mut w.tiles.back_mut().unwrap().slots[0];
            (slot.how, slot.head) = (Use::Open, wide[0].chunks[0].clone());
            let (k, second) = (c.len() - 3, c[c.len() - 2].n);
            (c[k].size, c[k].d, c[k].w) = (0, second, slot.txid[20]);
            c.truncate(k + 1);
        }
        let (on, off) = (passes(&blocks, w.clone(), c.clone(), ""), passes(&blocks, w, c, check));
        println!("{name}: {on:?}; without the check \"{check}\", {off:?}");
        all &= on == Err(vec![*check]) && off == Ok(true);
    }
    assert!(all);
    // a wide bundle is left unfinished: idle steps first, so that the unit ends after its second step
    let one = unit(&[vec![plain_body(4, 19, 0x5a5a5)]]);
    let c = serve(&Keys::new(), UNIT, &one).1;
    let mut w = work(&one, &c);
    w.deferred[0].1.pop_back();
    w.deferred.push_front((None, vec![Wide::default(); w.walks.len().div_ceil(16) - 2].into()));
    assert_eq!(passes(&one, w.clone(), c[..16].to_vec(), ""), Err(vec!["end: deferred"]));
    assert_eq!(passes(&one, w, c[..16].to_vec(), "end: deferred"), Ok(true));
    // the mints are opened, in a unit whose one mint is a wtxid
    let mut one = unit(&[]);
    one[8..40].copy_from_slice(bytes_of(&hash(WTXID, &extra.slots[0].wtxid)));
    let mut w = work(&one, &[]);
    let mints = w.walks.iter_mut().find(|s| s.act == Act::Mints).unwrap();
    (mints.act, mints.children[1]) = (Act::Tile, hash(WTXID, &extra.slots[0].wtxid));
    w.tiles.push_back(extra.clone());
    assert_eq!(passes(&one, w.clone(), extra_cut.clone(), ""), Err(vec!["level"]));
    assert_eq!(passes(&one, w, extra_cut.clone(), "level"), Ok(true));
    // a wide bundle is left after its first step, when a pair has moved on to a foreign bundle
    let one = unit(&[vec![plain_body(4, 19, 0x5a500), body(7, 8, 0, 2, 1, 9000, Some(7))]]);
    let c = serve(&Keys::new(), UNIT, &one).1;
    let mut w = work(&one, &c);
    let (mut first, foreign) = (w.deferred[0].1[0].clone(), w.tiles[0].slots[1].clone());
    let before = hash2(DEFER, &[0; 4], &hash(TXID, &first.txid));
    w.tiles[0].slots[1].how = Use::Defer;
    w.deferred = [(None, [first.clone()].into()), (Some(Small { before, ..foreign.clone() }), Default::default())].into();
    (first.take, first.before, first.txid, first.chunks[0]) = (false, before, foreign.txid, foreign.head);
    first.groups[2..].fill([0; 4]);
    w.deferred.push_back((None, [first].into()));
    assert_eq!(passes(&one, w.clone(), c[..8].to_vec(), ""), Err(vec!["busy"]));
    assert_eq!(passes(&one, w, c[..8].to_vec(), "busy"), Ok(true));
    // chi is changed after the product: a false tag is paid for with another chi, which a later section puts right
    let one = unit(&[vec![plain_body(1, 1, 0)]]);
    let (roots, mut c, _) = serve(&Keys::new(), UNIT, &one);
    let (w, mut lay) = (work(&one, &c), Layout::new(&FIRST));
    c[0].o ^= 1 << 63;
    let false_list = list(&Keys::new(), UNIT, &mut c);
    let other = |phi: &Dg| {
        let mut x = tuple(UNIT, &roots, phi, &false_list).unwrap().0;
        x[CHI.start + 1 - TUPLE_WORDS.start] ^= 1 << 63;
        x
    };
    let phi = lay.add(w, other).unwrap();
    let (all, end) = (&lay.leaves[0].sections, hash2(CHAIN, &FIRST, &hash(TUPLE, &tuple(UNIT, &roots, &phi, &false_list).unwrap().0)));
    let s = run(COMMON, &idle(&FIRST), &all[..all.len() - 1], &mut Faults::default()).unwrap();
    let shift = |off| run(COMMON, &s, &all[all.len() - 1..], &mut Faults { off, change: Some((10, 1 << 63)), ..Faults::default() });
    assert!(shift("").is_none() && shift("begin").is_some_and(|e| e[ELL] == end));
    // a tuple is closed that was never opened
    let close = |off| run(COMMON, &idle(&FIRST), &[Section { close: true, ..Section::default() }], &mut Faults { off, ..Faults::default() });
    assert!(close("").is_none() && close("end").is_some_and(|e| e[COUNT] == 2));
    // a slot is left empty, and its wtxid is put into the tile's tree all the same
    let forged = |w: Work, mut c: Vec<Cut>, off, put: (usize, Vec<u64>)| {
        let (roots, list, mut lay) = (serve(&Keys::new(), UNIT, &blocks).0, list(&Keys::new(), UNIT, &mut c), Layout::new(&FIRST));
        lay.faults = Faults { off, put, log: Some(vec![]), ..Faults::default() };
        let x = |phi: &Dg| tuple(UNIT, &roots, phi, &list).unwrap().0;
        let done = lay.add(w, x).map(|phi| lay.state[ELL] == hash2(CHAIN, &FIRST, &hash(TUPLE, &x(&phi))));
        (done.ok_or(lay.faults.failed), lay.faults.log.unwrap())
    };
    let mut w = work(&blocks, &cuts);
    let (log, word) = (forged(w.clone(), cuts.clone(), "", (0, vec![])).1, hash(WTXID, &w.tiles[0].slots[0].wtxid));
    let put = (1 + log.windows(4).position(|x| x == word).unwrap(), word.to_vec());
    w.tiles[0].slots[0].how = Use::Empty;
    assert_eq!(forged(w.clone(), cuts[1..].to_vec(), "", put.clone()).0, Err(vec!["bind"]));
    assert_eq!(forged(w, cuts[1..].to_vec(), "bind", put).0, Ok(true));
    // a false chunk: the memo's root is written as a combination of the five words on its path, with weights that add up to 1
    let (mut w, mut c) = (work(&blocks, &cuts), cuts.clone());
    let slot = &mut w.tiles[0].slots[0];
    (slot.head.words[0], slot.head.path, c[0].n) = (slot.head.words[0] ^ 1 << 16, vec![[77; 4]; SHALLOW], c[0].n ^ 1 << 56);
    let mut x = vec![hash(CHUNK, &slot.head.words[..4 * slot.head.len])];
    (0..SHALLOW).for_each(|l| x.push(hash2(MEMO, &x[l], &[77; 4])));
    let mut m: Vec<Vec<u64>> = (0..4).map(|j| (0..4).map(|i| x[i][j] ^ x[4][j]).chain([slot.txid[16 + j] ^ x[4][j]]).collect()).collect();
    for i in 0..4 {
        let row: Vec<u64> = m[i].iter().map(|v| kmul(*v, kinv(m[i][i]))).collect();
        m.iter_mut().for_each(|r| *r = r.iter().zip(&row).map(|(a, b)| a ^ kmul(r[i], *b)).collect());
        m[i] = row;
    }
    let log = forged(w.clone(), c.clone(), "memo", (0, vec![])).1;
    let put = (17 + log.windows(16).position(|x| x == [77; 16]).unwrap(), m.iter().map(|r| r[4]).collect::<Vec<_>>());
    assert_eq!(forged(w.clone(), c.clone(), "", put.clone()).0, Err(vec!["choice"]));
    assert_eq!(forged(w, c, "choice", put).0, Ok(true));
    // a wide bundle is dropped after its first step: a pair takes a foreign bundle, on which the next wide step then ends
    let two = unit(&[vec![plain_body(4, 19, 0x5a5a5), body(5, 8, 0, 2, 1, 9000, None)]]);
    let c = serve(&Keys::new(), UNIT, &two).1;
    let mut w = work(&two, &c);
    let before = hash2(DEFER, &[0; 4], &hash(TXID, &w.tiles[0].slots[0].txid));
    let pair = Small { before, ..w.tiles[0].slots[1].clone() };
    let mut step = Wide { before, txid: pair.txid, seen: w.deferred[0].1[1].seen, ..Wide::default() };
    step.chunks[0] = pair.head.clone();
    (w.tiles[0].slots[1].how, w.tiles[0].slots[1].head) = (Use::Defer, Chunk::default());
    w.deferred[0].1.truncate(1);
    w.deferred.extend([(Some(pair), vec![].into()), (None, vec![step].into())]);
    assert_eq!(passes(&two, w.clone(), c[..8].to_vec(), ""), Err(vec!["busy"]));
    assert_eq!(passes(&two, w, c[..8].to_vec(), "busy"), Ok(true));
    // U is changed while a unit is open (the fourth value of a section's advice), a unit is opened twice, and none is closed
    let section = |s: &State, w: Section, change, off| {
        let mut f = Faults { change, off, ..Faults::default() };
        run(COMMON, s, &[w], &mut f).ok_or(f.failed)
    };
    let opening = || Section { open: Some([0; 22]), ..Section::default() };
    let live = section(&idle(&FIRST), opening(), None, "").unwrap();
    assert_eq!(section(&live, Section::default(), Some((4, 1)), ""), Err(vec!["begin"]));
    assert_eq!(section(&live, Section::default(), Some((4, 1)), "begin").unwrap()[U], [1, 0, 0, 0]);
    assert!(section(&live, opening(), None, "") == Err(vec!["begin"]) && section(&live, opening(), None, "begin").is_ok());
    let closing = || Section { close: true, ..Section::default() };
    assert!(section(&idle(&FIRST), closing(), None, "") == Err(vec!["end"]) && section(&idle(&FIRST), closing(), None, "end").is_ok());
    // an honest witness and a false list; flags chosen otherwise than the list says
    let mut c = cuts.clone();
    c[5].o ^= 1 << 63;
    assert_eq!(passes(&blocks, work(&blocks, &cuts), c, ""), Ok(false));
    let mut w = work(&blocks, &cuts);
    w.tiles[0].slots[0].long[0] ^= true;
    assert_eq!(passes(&blocks, w, cuts.clone(), ""), Ok(false));
}

/// Values of the advice are changed one at a time. The unit must fail, or end as before, unless phi or the statement changes.
#[test]
fn changed_advice_changes_nothing() {
    let blocks = sample();
    let (roots, cuts, list) = serve(&Keys::new(), UNIT, &blocks);
    let mut lay = Layout::new(&FIRST);
    lay.add(work(&blocks, &cuts), |phi| tuple(UNIT, &roots, phi, &list).unwrap().0).unwrap();
    let mut all = lay.leaves[0].sections.clone();
    all.last_mut().unwrap().close = false;
    all.push(Section { close: true, ..Section::default() });
    let (mut s, mut tally) = (idle(&FIRST), [0; 5]);
    let last = run(COMMON, &s, &all, &mut Faults::default());
    for i in 0..all.len() - 1 {
        let mut f = Faults::default();
        let next = run(COMMON, &s, &all[i..=i], &mut f).unwrap();
        for at in (1..=f.count).step_by(if i < 2 { 3 } else { 41 }) {
            let change = Some((at, [1, 2, prg(&[at as u64; 4], 0, 1)[0]][at / 3 % 3]));
            tally[match run(COMMON, &s, &all[i..=i], &mut Faults { change, ..Faults::default() }) {
                None => 0,
                Some(e) if e == next => 1,
                Some(e) if e[PHI] != next[PHI] => 2,
                Some(e) if e[LIVE..THIN] != next[LIVE..THIN] || e[WIDTHS] != next[WIDTHS] || e[CHI] != next[CHI] => 3,
                Some(e) => {
                    assert!(run(COMMON, &e, &all[i + 1..], &mut Faults::default()).is_none_or(|e| Some(e) == last), "{i} {at}");
                    4
                }
            }] += 1;
        }
        s = next;
    }
    println!("refused, no effect, another phi, another statement, refused later: {tally:?}");
}

/// With one check left out, one changed value of the advice closes the unit on another product or count.
#[test]
fn checks_of_gadgets_are_needed() {
    let blocks = unit(&[vec![plain_body(2, 1, 1), plain_body(3, 2, 2), plain_body(4, 19, 0x5a5a5)]]);
    let (roots, cuts, list) = serve(&Keys::new(), UNIT, &blocks);
    let (z, mut w, mut all) = (Sizes { tiles: 1, pairs: 1, wides: 1, walks: 16 }, work(&blocks, &cuts), vec![]);
    while !w.done() {
        all.push(Section { close: false, ..w.section(z) });
    }
    all[0].open = Some(tuple(UNIT, &roots, &[0; 4], &list).unwrap().0);
    let run = |s: &State, w: &[Section], f: &mut Faults| {
        let mut c = Cx::native();
        let start = s.iter().map(|&v| c.ck(v)).collect();
        let end = w.iter().fold(start, |s, w| section(&mut G { c: &mut c, f }, z, s, w));
        c.ok.then(|| -> State { std::array::from_fn(|i| end[i].v()) })
    };
    let close = [Section { close: true, ..Section::default() }];
    let (mut s, mut found) = (idle(&FIRST), std::collections::BTreeSet::new());
    let last = run(&s, &all, &mut Faults::default()).unwrap();
    for i in 0..2 {
        let mut f = Faults::default();
        let next = run(&s, &all[i..=i], &mut f).unwrap();
        for change in (1..=f.count).flat_map(|at| [Some((at, 1)), Some((at, 2))]) {
            let mut f = Faults { change, ..Faults::default() };
            run(&s, &all[i..=i], &mut f);
            let [off] = f.failed[..] else { continue };
            if found.contains(off) {
                continue;
            }
            let e = run(&s, &all[i..=i], &mut Faults { off, change, ..Faults::default() }).unwrap();
            let Some(e) = run(&e, &all[i + 1..], &mut Faults::default()) else { continue };
            let same = |r: std::ops::Range<usize>| e[r.clone()] == last[r];
            let statement = same(0..THIN) && same(WIDTHS..PI.start);
            if statement && !(same(THIN..WIDTHS) && same(PI)) && run(&e, &close, &mut Faults::default()).is_some() {
                found.insert(off);
            }
        }
        s = next;
    }
    println!("another product or count without any one of {found:?}");
    assert!(!found.is_empty());
}

/// The matrices refuse exactly what the run on values refuses.
#[test]
fn matrices_agree_with_values() {
    let blocks = sample();
    let (roots, cuts, list) = serve(&Keys::new(), UNIT, &blocks);
    let mut lay = Layout::new(&FIRST);
    lay.add(work(&blocks, &cuts), |phi| tuple(UNIT, &roots, phi, &list).unwrap().0).unwrap();
    let w = &lay.leaves[0].sections;
    let table = |mode, s: &State, w: &Section, f: &mut Faults| {
        let mut c = Cx::new(mode, &Shape::mid());
        let s = s.iter().map(|&v| c.word(v)).collect();
        section(&mut G { c: &mut c, f }, sizes(COMMON), s, w);
        (c.ok, c.finish(1))
    };
    let (circuit, mut s, mut tally) =
        (table(Mode::Setup, &idle(&FIRST), &w[0], &mut Faults::default()).1 .1.unwrap(), idle(&FIRST), [0; 2]);
    for w in w {
        let mut f = Faults::default();
        let next = run(COMMON, &s, std::slice::from_ref(w), &mut f).unwrap();
        for at in (0..=f.count).step_by(97) {
            let (ok, t) = table(Mode::Witness, &s, w, &mut Faults { change: Some((at, 1 + at as u64 % 3)), ..Faults::default() });
            assert_eq!(ok, circuit.failures(&t.0).is_empty(), "value {at}");
            tally[ok as usize] += 1;
        }
        s = next;
    }
    println!("refused by both, accepted by both: {tally:?}");
}

#[test]
fn merges_need_adjacent_spans() {
    let (a, b) = (Span::tuples(&[1; 4], &[2; 4], 3), Span::tuples(&[2; 4], &[3; 4], 4));
    let run = |spans: [Span; 2], outs: [Dg; 2]| {
        let (mut c, mut f) = (Cx::native(), Faults::default());
        let outs = outs.map(|d| c.cd(&d));
        let out = Merge { spans: spans.to_vec(), used: 2 }.gadget(&mut G { c: &mut c, f: &mut f }, &outs);
        c.ok.then(|| dval(&out)).ok_or(f.failed)
    };
    assert_eq!(run([a, b], [a.out(), b.out()]), Ok(Span::tuples(&[1; 4], &[3; 4], 7).out()));
    assert_eq!(run([b, a], [b.out(), a.out()]), Err(vec!["adjacent"]));
    assert_eq!(run([a, b], [a.out(), a.out()]), Err(vec!["child"]));
}

#[test]
fn proofs() {
    let (s, blocks) = (Lists::new(), [sample(), unit(&[])]);
    let (mut ell, mut pool, mut sent) = (FIRST, vec![], vec![]);
    for b in &blocks {
        let ((roots, cuts, list), mut lay) = (serve(&Keys::new(), UNIT, b), Layout::new(&ell));
        let phi = lay.add(work(b, &cuts), |phi| tuple(UNIT, &roots, phi, &list).unwrap().0).unwrap();
        let leaf = s.leaf(&lay.leaves[0]).unwrap();
        pool.push(s.wrap(POOL, &s.wrap(DOWN, &leaf).unwrap()).unwrap());
        ell = lay.state[ELL].try_into().unwrap();
        sent.push((roots, phi, list));
        // a false end state is refused
        let mut l = lay.leaves[0].clone();
        l.end[0] ^= 1;
        assert!(s.leaf(&l).is_err());
    }
    assert!(s.merge(JOIN, &[pool[1].clone(), pool[0].clone()]).is_err());
    let p = s.wrap(SEAL, &s.merge(JOIN, &pool).unwrap()).unwrap().0;
    let words = [p.acc, p.proof].concat();
    let own = |i: usize| tuple(UNIT, &sent[i].0, &sent[i].1, &sent[i].2).unwrap().0;
    let (x, y) = (own(0), own(1));
    let middle = hash2(CHAIN, &FIRST, &hash(TUPLE, &x));
    assert!(s.check(&words, &FIRST, 2, &FIRST, &[x, y], &[]));
    assert!(s.check(&words, &FIRST, 2, &FIRST, &[x], &[hash(TUPLE, &y)]) && s.check(&words, &FIRST, 2, &middle, &[y], &[]));
    assert!(!s.check(&words, &FIRST, 3, &FIRST, &[x, y], &[]) && !s.check(&words, &middle, 2, &FIRST, &[x, y], &[]));
    assert!(!s.check(&words, &FIRST, 2, &FIRST, &[y, x], &[]) && !s.check(&words, &FIRST, 2, &FIRST, &[x], &[]));
    // each byte of the list, another phi, another root, and words of the proof
    for i in 0..sent[0].2.len() {
        let mut l = sent[0].2.clone();
        l[i] ^= 1;
        assert!(tuple(UNIT, &sent[0].0, &sent[0].1, &l).is_none_or(|z| !s.check(&words, &FIRST, 2, &FIRST, &[z.0, y], &[])));
    }
    let mut roots = sent[0].0;
    roots[1][0] ^= 1;
    for z in [tuple(UNIT, &sent[0].0, &[0; 4], &sent[0].2), tuple(UNIT, &roots, &sent[0].1, &sent[0].2)] {
        assert!(!s.check(&words, &FIRST, 2, &FIRST, &[z.unwrap().0, y], &[]));
    }
    for w in [&words[..0], &words[..9], &words[..words.len() - 1], &[&words[..], &[0]].concat()] {
        assert!(!s.check(w, &FIRST, 2, &FIRST, &[x, y], &[]));
    }
    // a proof of the second tuple alone does not cover the first
    let short = s.wrap(SEAL, &pool[1]).unwrap().0;
    let short = [short.acc, short.proof].concat();
    assert!(s.check(&short, &middle, 1, &middle, &[y], &[]) && !s.check(&short, &middle, 1, &FIRST, &[x, y], &[]));
    for i in (0..words.len()).step_by(61) {
        let mut w = words.clone();
        w[i] ^= 1 << (i % 64);
        assert!(!s.check(&w, &FIRST, 2, &FIRST, &[x, y], &[]), "word {i}");
    }
}
