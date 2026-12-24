//! The rules for lists of keys, stated again over entire lists and compared on lists whose times lie at the bounds.
use sylvanite_core::params::REF_LEN;
use sylvanite_tokens::directory::*;
use sylvanite_tokens::issuer::keys_ok;
use sylvanite_tokens::mirror::{self, MAX_SEEN, Mirror};

struct Coins(u64);

impl Coins {
    fn below(&mut self, n: u64) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) % n
    }
    fn time(&mut self) -> u64 {
        self.below(8) + [0, 0, 0, MAX_AGE, TAIL, HORIZON][self.below(6) as usize]
    }
    /// Usually an entry of the pool, sometimes with one field changed.
    fn list(&mut self, pool: &[Entry], most: u64) -> Vec<Entry> {
        let pick = |c: &mut Self| {
            let mut e = pool[c.below(pool.len() as u64) as usize].clone();
            match c.below(24) {
                0 => e.kind ^= 7,
                1 => e.not_before ^= 1,
                2 => e.not_after ^= 1,
                3 => e.key[1] ^= 1,
                _ => (),
            }
            e
        };
        let mut list: Vec<Entry> = (0..self.below(most + 1)).map(|_| pick(self)).collect();
        if self.below(4) > 0 {
            list.sort_by_key(|e| u64::MAX - e.not_before);
            list.dedup_by_key(|e| e.key.clone());
        }
        list
    }
    fn pool(&mut self) -> Vec<Entry> {
        (0..5).map(|i| entry(3 + self.below(2) as u8, i, self.time(), self.time())).collect()
    }
}

fn entry(suite: u8, id: u16, from: u64, to: u64) -> Entry {
    let mut key = vec![suite; REF_LEN];
    key[1..3].copy_from_slice(&id.to_le_bytes());
    Entry { kind: 0x5300 + suite as u16, key, not_before: from.min(to), not_after: from.max(to) }
}

fn flat(list: &[Entry]) -> Vec<(u16, &[u8], u64, u64)> {
    list.iter().map(|e| (e.kind, &e.key[..], e.not_before, e.not_after)).collect()
}

fn has(list: &[Entry], e: &Entry) -> bool {
    flat(list).contains(&(e.kind, &e.key[..], e.not_before, e.not_after))
}

fn pairs(list: &[Entry]) -> impl Iterator<Item = (&Entry, &Entry)> {
    (0..list.len()).flat_map(move |j| (0..j).map(move |i| (&list[i], &list[j])))
}

fn live(e: &Entry, t: u64) -> bool {
    (e.not_before..e.not_after).contains(&t)
}

fn is_spaced(l: &[Entry], window: u64) -> bool {
    let (w, kin) = (window.max(1), |e: &Entry| l.iter().filter(|k| k.kind == e.kind).cloned().collect::<Vec<_>>());
    pairs(l).all(|(a, b)| a.key != b.key && (a.kind != b.kind || a.not_before.abs_diff(b.not_before) >= w))
        && l.iter().all(|e| e.not_after >= e.not_before + w && kin(e).iter().filter(|k| live(k, e.not_before)).count() <= 2)
        && l.iter().all(|e| kin(e).iter().all(|k| k.not_before <= e.not_before || e.not_after <= k.not_before + TAIL))
}

fn is_ordered(l: &[Entry]) -> bool {
    pairs(l).all(|(a, b)| a.kind != b.kind || a.not_before > b.not_before)
}

fn is_far(l: &[Entry], now: u64) -> bool {
    l.iter().any(|e| e.not_after > now + HORIZON)
}

fn is_early(l: &[Entry], seen: &[Entry], before: &[Entry], edge: u64, now: u64) -> bool {
    l.iter().any(|e| seen.iter().chain(before).any(|k| k.kind == e.kind) && !has(before, e) && e.not_before < edge && now < e.not_after)
}

fn missing(before: &[Entry], l: &[Entry], t: u64) -> Vec<Entry> {
    before.iter().filter(|e| !has(l, e) && e.not_after > t).cloned().collect()
}

fn dir(keys: &[Entry]) -> Directory {
    Directory { uri: b"/r".to_vec(), keys: keys.to_vec() }
}

#[test]
fn one_list() {
    let c = &mut Coins(1);
    for _ in 0..100_000 {
        let pool = c.pool();
        let (l, a, b, window, t, u) = (c.list(&pool, 4), c.list(&pool, 3), c.list(&pool, 3), c.below(4), c.time(), c.time());
        assert_eq!((spaced(&l, window), ordered(&l), far(&l, t % 8)), (is_spaced(&l, window), is_ordered(&l), is_far(&l, t % 8)));
        assert_eq!(repeats(&l), pairs(&l).any(|(x, y)| x.key == y.key));
        assert_eq!(early(&l, &a, &b, t, u), is_early(&l, &a, &b, t, u));
        assert_eq!(flat(&gone(&a, &l, t)), flat(&missing(&a, &l, t)));
        assert_eq!(has_kind(&l, 0x5303), l.iter().any(|e| e.kind == 0x5303));
        if let Ok(list) = shipped(dir(&l), window) {
            let newest = l.iter().filter(|e| e.kind == 0x5303 && e.not_before <= t).max_by_key(|e| e.not_before);
            assert_eq!(current(&list, 0x5303, t).map(|e| e.key), newest.filter(|e| live(e, t)).map(|e| e.key.clone()));
        }
    }
}

#[test]
fn versions_at_a_mirror() {
    let (c, mut taken) = (&mut Coins(2), 0);
    for _ in 0..300_000 {
        let pool = c.pool();
        let (l, served, dropped, window, now) = (c.list(&pool, 3), c.list(&pool, 2), c.list(&pool, 3), c.below(3), c.below(8));
        let first = is_ordered(&l) && is_spaced(&l, window) && !is_far(&l, now);
        assert_eq!(mirror::first(dir(&l), now, window).is_ok(), first);
        let m = Mirror { seen: c.list(&pool, 3), served: dir(&served), dropped, at: c.below(3) };
        let with = |old: &[Entry], new: &[Entry]| [old, &new.iter().filter(|e| !has(old, e)).cloned().collect::<Vec<_>>()].concat();
        let (seen, dropped) = (with(&m.seen, &l), with(&m.dropped, &missing(&served, &l, 0)));
        let ok = m.at <= now
            && l.iter().all(|e| now < e.not_after || has(&m.seen, e))
            && missing(&served, &l, now).is_empty()
            && is_ordered(&l)
            && is_spaced(&seen, window)
            && !is_far(&l, now)
            && !is_early(&l, &m.seen, &served, now + window + MAX_AGE, 0)
            && !l.iter().any(|e| dropped.iter().any(|x| e.kind == x.kind && e.not_before < x.not_before && x.not_before < e.not_after));
        let got = mirror::next(&m, dir(&l), now, window);
        assert_eq!(got.as_ref().ok().map(|n| (flat(&n.seen), flat(&n.dropped), n.at)), ok.then(|| (flat(&seen), flat(&dropped), now)));
        taken += (ok && !l.is_empty()) as u32;
    }
    assert!(taken > 1000);
}

/// Keys of one type that follow each other, newest first.
fn chain(ids: std::ops::Range<u16>) -> Vec<Entry> {
    ids.rev().map(|i| entry(3, i, 10 * i as u64 + 1, 10 * i as u64 + 11)).collect()
}

#[test]
fn limits_of_a_mirror() {
    let (keys, seen) = (MAX_KEYS as u16, MAX_SEEN as u16);
    assert_eq!((keys, seen, [MAX_AGE, TAIL, HORIZON]), (1024, 4096, [1, 30, 800].map(|days| days * 86400)));
    assert!(mirror::first(dir(&chain(0..keys)), 0, 1).is_ok() && mirror::first(dir(&chain(0..keys + 1)), 0, 1).is_err());
    assert!(shipped(dir(&chain(0..keys)), 1).is_ok() && shipped(dir(&chain(0..keys + 1)), 1).is_err());
    let next = |served: &[Entry], seen: &[Entry], dropped: &[Entry], new: &[Entry], now| {
        mirror::next(&Mirror { served: dir(served), at: 0, seen: seen.to_vec(), dropped: dropped.to_vec() }, dir(new), now, 1).is_ok()
    };
    assert!(next(&[], &[], &[], &chain(0..keys), 0) && !next(&[], &[], &[], &chain(0..keys + 1), 0));
    assert!(next(&chain(0..keys), &[], &[], &[], 50_000) && !next(&chain(0..keys + 1), &[], &[], &[], 50_000));
    // One more entry, of another type, to remember as served and as dropped.
    let one = [entry(4, 0, 1, 2)];
    assert!(next(&[], &chain(0..seen), &[], &[], 0) && !next(&[], &chain(0..seen + 1), &[], &[], 0));
    assert!(next(&[], &chain(1..seen), &[], &one, 0) && !next(&[], &chain(0..seen), &[], &one, 0));
    assert!(next(&[], &[], &chain(0..seen), &[], 0) && !next(&[], &[], &chain(0..seen + 1), &[], 0));
    assert!(next(&one, &[], &chain(1..seen), &[], 2) && !next(&one, &[], &chain(0..seen), &[], 2));
}

#[test]
fn times_that_would_overflow() {
    let next = |now, window| mirror::next(&mirror::first(dir(&[]), 0, 1).unwrap(), dir(&[]), now, window).is_ok();
    let top = u64::MAX - MAX_AGE;
    for window in [0, 1, 2, 1000, top - 1, top] {
        assert!(next(top - window, window) && !next(top - window + 1, window));
    }
    assert!(!next(0, top + 1));
}

#[test]
fn keys_of_an_issuer() {
    assert!(!entry_ok(&Entry { kind: 0x5313, ..entry(3, 0, 1, 2) }));
    // Keys of both types with one truncated id, and some with another.
    let last = |suite, id| key_id(&entry(suite, id, 0, 1))[31];
    let ids = |suite| (0..).filter(move |&id| last(suite, id) == 0).take(4).chain([1]).collect::<Vec<_>>();
    let (ids, c) = ([ids(3), ids(4)], &mut Coins(3));
    for _ in 0..20_000 {
        let one = |c: &mut Coins, s: usize| entry(3 + s as u8, ids[s][c.below(5) as usize], c.below(12), c.below(12));
        let l: Vec<Entry> = (0..c.below(5))
            .map(|_| {
                let s = c.below(2) as usize;
                one(c, s)
            })
            .collect();
        let apart = |a: &Entry, b: &Entry| {
            a.kind != b.kind || a.not_after <= b.not_before || b.not_after <= a.not_before || key_id(a)[31] != key_id(b)[31]
        };
        assert_eq!(keys_ok(&l), l.iter().all(|e| e.not_before < e.not_after) && pairs(&l).all(|(a, b)| a.key != b.key && apart(a, b)));
    }
}
