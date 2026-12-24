//! One flipped bit in a filled board. The file is laid into the crate as a module of board.rs, whose fields are private.
use super::*;
use crate::*;
use harness::seed::fixed;
use std::panic::{AssertUnwindSafe, catch_unwind, set_hook};

const M: [u8; 32] = [0x22; 32];
const FRESH: [u8; 64] = [0x33; 64];

fn root(j: usize) -> [u8; 32] {
    fixed("root", j as u64)
}

fn board(n: usize, views: &[u64]) -> Board {
    let rule = Rule::Late;
    let epoch = Epoch { chain: [1; 32], number: 2, committee: [3; 64], n, rule };
    let table = |u: &u64| {
        let cx = epoch.context(*u);
        let entry = |j| {
            let r = release(&root(j), &cx, j);
            Some(Entry { key: key_of(&cx, &[9; 32], j, &r), digest: digest_of(&cx, j, &r) })
        };
        let entries: Vec<_> = (0..n).map(entry).collect();
        Table::for_rule(&epoch, *u, &[9; 32], &entries).map(|table| Planned { table, rule })
    };
    Board { number: 2, rule, n, views: views.to_vec(), tables: views.iter().map(table).collect() }
}

fn sealed(b: &Board, view: u64) -> Option<Vec<u8>> {
    catch_unwind(AssertUnwindSafe(|| b.table(2, view)?.seal(b"l", &M, &FRESH, 0))).ok().flatten()
}

/// Whether the slots below f, with the zero key at slot f, give the message at threshold t.
fn read(tb: &Table, f: usize, bytes: &[u8], t: usize) -> bool {
    let Some((slots, head)) = parse(tb, bytes) else { return false };
    let some: Vec<_> = (0..tb.entry.len()).map(|j| (j < f).then(|| release(&root(j), &tb.cx, j))).collect();
    let mut found = find(tb, b"l", &head, &some, &slots);
    if let Some(y) = share_from(tb, b"l", &head, f, &slots[f], &[0; 32]) {
        found.x.push(point(f));
        found.y.push(y);
    }
    0 < t
        && t <= found.x.len()
        && xor(&head.w, &hash::mask(&tb.d, b"l", &field::at_zero(t, &found.x, &found.y)).0) == M
}

#[test]
fn one_flipped_bit() {
    set_hook(Box::new(|_| {}));
    let views = [1, 2, 3, 4, 5, 6, 7, 12];
    for n in [4usize, 7, 25] {
        let f = (n - 1) / 3;
        let good = board(n, &views);
        let table = &good.table(2, 7).unwrap().table;
        let right = sealed(&good, 7);
        // Each count is a pair: openings from one board, and openings if the bytes leave only where both boards agree.
        let mut count = |opens: bool, bytes: &Option<Vec<u8>>, into: &mut (u32, u32)| {
            into.0 += opens as u32;
            into.1 += (opens && *bytes == right) as u32;
        };
        println!(
            "play: N = {n}, no fault: f slots read the message: {}",
            read(table, f, right.as_ref().unwrap(), f + 1)
        );

        let mut b = board(n, &views);
        let entry = table.entry[f].unwrap();
        let flip = |bit: usize| {
            let mut e = entry;
            e.key[bit / 8] ^= 1 << (bit % 8);
            e
        };
        let out: Vec<_> = (0..12288).filter(|bit| !crate::ext::valid_key(&flip(*bit).key)).collect();
        let mut key = (0, 0);
        for bit in &out[..16] {
            b.tables[6].as_mut().unwrap().table.entry[f] = Some(flip(*bit));
            let bytes = sealed(&b, 7);
            count(bytes.as_ref().is_some_and(|s| read(table, f, s, f + 1)), &bytes, &mut key);
        }
        println!(
            "play:   key of a slot: {} of 12288 flips leave the range; of 16, {} open beside f slots, {} with two boards",
            out.len(),
            key.0,
            key.1
        );

        let mut threshold = (0, 0);
        for bit in 0..12 {
            let mut b = board(n, &views);
            b.tables[6].as_mut().unwrap().table.t ^= 1 << bit;
            let (t, bytes) = ((f + 1) ^ (1 << bit), sealed(&b, 7));
            count(t <= f && bytes.as_ref().is_some_and(|s| read(table, f, s, t)), &bytes, &mut threshold);
        }
        println!(
            "play:   threshold: of 12 flips, {} open beside f slots, {} with two boards",
            threshold.0, threshold.1
        );

        let mut b = board(n, &views);
        b.views[4] ^= 2;
        let (bytes, mut view) = (sealed(&b, 7), (0, 0));
        let shown: Vec<_> = (0..n).map(|j| good.field(j, &root(j), Vote::Finalize, 2, 5)).collect();
        let opens =
            |s: &Vec<u8>| good.open(2, 5, b"l", &shown, s, Reading::Plain) == Some(Verdict::Accept(M));
        count(bytes.as_ref().is_some_and(opens), &bytes, &mut view);
        println!(
            "play:   a sender's view 5 read as 7: {} opens on the releases of view 5, {} with two boards",
            view.0, view.1
        );

        let shows = |b: &Board, vote, at, of| {
            let (x, y) = (b.field(f, &root(f), vote, 2, at), good.field(f, &root(f), vote, 2, at));
            let early = x == good.field(f, &root(f), Vote::Finalize, 2, of);
            (early, early && x == y)
        };
        let mut b = board(n, &views);
        b.rule = Rule::InView;
        let rule = shows(&b, Vote::Notarize, 7, 7);
        println!(
            "play:   a voter's rule: a notarize vote of view 7 shows its release: {}, with two boards {}",
            rule.0, rule.1
        );
        let mut b = board(n, &views);
        b.views[7] ^= 4;
        let ahead = shows(&b, Vote::Finalize, 8, 12);
        println!(
            "play:   a voter's view 12 read as 8: a vote of view 8 shows the release of 12: {}, with two boards {}",
            ahead.0, ahead.1
        );
    }
}
