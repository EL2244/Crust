//! Faults in sessions. Parties count from 0. v is the honest party that a fault strikes.
#![allow(dead_code)]
use super::inner;
use super::krate::hooks::slip_set;
use super::krate::{Parties, Process, Signer};
use super::table::*;
use super::tools::*;
use mldsa::Poly;

/// The numbers of the faults in variants/.
pub const COPY: u8 = 40;
pub const DRAW: u8 = 41;
pub const ADDRESS: u8 = 42;
pub const CREDIT: u8 = 43;
pub const LEDGER: u8 = 44;
pub const SETS: u8 = 45;
pub const REST: u8 = 46;
pub const MEMORY: u8 = 47;
pub const HOST: u8 = 48;
pub const TAGS: u8 = 49;
/// The read of the key for the party with number l has the number PAIR + l.
pub const PAIR: u8 = 64;
/// The key that this read gives has the number ZERO + l.
pub const ZERO: u8 = 128;

type Change<'a> = &'a dyn Fn(&mut Signer);
fn yes(x: bool) -> &'static str {
    if x { "yes" } else { "no" }
}
/// The response less the masks of the corrupt signers, over c'. It is the share if the nonce is zero.
fn quotient<S: Stores>(t: &Table<S>, v: usize, x: &Answered, corrupt: &[usize]) -> Ints {
    over(&t.less(v, x, &t.held(v, corrupt)), &challenge(&x.pick), t.stores.numbers().0).expect("a unit")
}
/// One response after the copy of a nonce that Sign puts into the flagged state has turned to zero.
pub fn no_copy<S: Stores>(t: &mut Table<S>, v: usize, corrupt: &[usize]) -> Ints {
    let place = t.place(v);
    let s = t
        .flagged(place, &mut |x| {
            if (x.step, x.place) == (5, place) {
                slip_set(COPY, 1)
            }
        })
        .expect("a flag");
    let j = s.flags(place)[0];
    let x = t.ask(s, place, j, |_, _| ()).expect("a response");
    quotient(t, v, &x, corrupt)
}
/// Commits that skip their first draw, one fault each, until a response shows a value that is short beside the shares of
/// the corrupt signers, or 4 have passed.
pub fn no_draw<S: Stores>(t: &mut Table<S>, v: usize, corrupt: &[usize]) -> (usize, Ints) {
    let (place, known) = (t.place(v), t.shares(corrupt));
    let mut z = vec![[0; 256]; known.len()];
    for n in 1..=4 {
        t.earn(place);
        let s = t
            .session(&mut |x| {
                if (x.step, x.place) == (1, place) {
                    slip_set(DRAW, 1)
                }
            })
            .expect("a session");
        if s.flags(place).contains(&0) {
            let x = t.ask(s, place, 0, |_, _| ()).expect("a response");
            z = quotient(t, v, &x, corrupt);
            if t.key(&plus(&z, 1, &known)).as_flattened().iter().all(|x| x.abs() < 256) {
                return (n, z);
            }
        }
    }
    (4, z)
}
/// The judge of a share, and of the key beside the stores of all other signers, which are corrupt.
pub fn share_and_key<S: Stores>(t: &Table<S>, v: usize, z: &Ints) -> String {
    let key = t.signs(&plus(z, 1, &t.shares(&t.others(v))));
    format!("share found: {}; beside the stores of the cheaters {key}", yes(*z == t.stores.share(v, t.set)))
}

/// Respond reads the key for the honest signer a at the place of party b, which differs from it in one bit. The
/// adversary holds the keys of the corrupt signers and, if given, a guess of the key that was read.
pub fn place<S: Stores>(
    t: &mut Table<S>,
    v: usize,
    (a, b): (usize, usize),
    corrupt: &[usize],
    read: Option<Key>,
) -> String {
    let (from, bit) = (t.number(a), t.number(a) ^ t.number(b));
    assert_eq!(bit.count_ones(), 1);
    let x = t.answer(v, |_, _| slip_set(PAIR + from as u8, bit.into()));
    let keys = [t.held(v, corrupt), read.map(|key| (a, key)).into_iter().collect()].concat();
    t.reads(v, x, &[keys, t.held(v, corrupt)])
}
/// The key that a read at the own place gives on small groups, where the store holds zeros.
pub fn own_place<S: Stores>(t: &Table<S>, v: usize) -> Key {
    kappa(&t.stores.kid(), t.number(v), t.number(v), &[0; 32])
}
/// The key that Respond reads for the honest signer a turns to zero behind the read, and memory stays sound.
pub fn zero_key<S: Stores>(t: &mut Table<S>, v: usize, a: usize) -> String {
    let (from, corrupt) = (t.number(a), t.others(v).into_iter().filter(|&l| l != a).collect::<Vec<_>>());
    let x = t.answer(v, |_, _| slip_set(ZERO + from as u8, 1));
    t.reads(v, x, &[[t.held(v, &corrupt), vec![(a, [0; 32])]].concat(), t.held(v, &corrupt)])
}
/// The honest signer a approves and is shown another message than v. In the place of the tag of a, the adversary puts a
/// tag under a key that it knows. Sign at v reads the key for a at the place of b, or, if listed, lists b for a.
pub fn false_tag<S: Stores>(
    t: &mut Table<S>,
    v: usize,
    (a, b): (usize, usize),
    read: Key,
    listed: bool,
) -> String {
    let (at, other, to) = (t.place(v), t.place(a), t.number(v));
    let (gid, pk, size, k) = (t.gid(), t.pk().to_vec(), t.seats.len(), t.c.group().row().attempts());
    let (from, bit) = (t.number(if listed { b } else { a }), t.number(a) ^ t.number(b));
    let fault = if listed { (TAGS, 1 << a | 1 << b) } else { (PAIR + from as u8, bit.into()) };
    assert!(listed || bit.count_ones() == 1);
    let got = t.session(&mut |x| {
        if (x.step, x.place) == (4, other) {
            *x.approved = OTHER;
            *x.request.last_mut().expect("a message") = OTHER[0];
        }
        if (x.step, x.place) == (5, at) {
            let vw = view(&gid, &pk, size, k, [1, 2, 3].map(|step| &x.asked[step][at][..]), APPROVED);
            let start = HEAD + 48 * size + 32 * (other - usize::from(other > at));
            x.request[start..start + 32].copy_from_slice(&tag(&read, from, to, &vw));
            slip_set(fault.0, fault.1);
        }
    });
    let s = got.expect("a session");
    match s.states[at] {
        Ok(_) => format!("the false tag passes, and {} flags leave", s.flags(at).len()),
        Err(why) => format!("Sign ends with {why:?}"),
    }
}

/// The process of v holds its key between two others. One bit flips in the address of the key behind the first tests
/// of Respond. The adversary holds no store of this key. Under the
/// other keys, if they have masks, it holds the T - 1 stores at the numbers of the co-signers, which other parties keep.
pub fn address<S: Stores, N: Stores>(t: &mut Table<S>, v: usize, near: &[N; 2], bit: u64) -> String {
    let (place, mut p) = (t.place(v), Table::<S>::process(t.place(v)));
    near[0].take_up(v, &mut p, &|_| ());
    t.stores.take_up(v, &mut p, &|_| ());
    near[1].take_up(v, &mut p, &|_| ());
    let at = |p: &Process, gid: &Digest| std::ptr::from_ref::<Signer>(p.signer(gid).expect("a key")) as u64;
    assert!(near.iter().any(|n| at(&p, n.group().gid()) == at(&p, &t.gid()) ^ bit));
    t.seats[place] = p;
    let x = t.answer(v, |_, _| slip_set(ADDRESS, bit));
    let masked = near.iter().filter(|n| n.numbers().0 > 0);
    let keys = |n: &N| t.others(v).iter().map(|&l| (l, inner::pair(&n.signer(l), t.number(v)))).collect();
    let tries: Vec<_> = masked.map(keys).chain([Vec::new()]).collect();
    t.reads(v, x, &tries)
}

/// Words of the matrix are struck in the memory of v after Load, and are sound again before Open unless the fault lasts.
/// The adversary looks for the words of the listed flips. The image belongs to the shares of v and the corrupt signers.
pub fn matrix<S: Stores>(
    t: &mut Table<S>,
    v: usize,
    corrupt: &[usize],
    image: &[Poly],
    (flips, strike): (&[Flip], Change),
    lasts: bool,
) -> String {
    let (place, (m, grids), row) = (t.place(v), t.stores.numbers(), t.c.group().row().clone());
    let (mut struck, first) = (t.seat(place, strike), t.sessions);
    if lasts {
        std::mem::swap(&mut t.seats[place], &mut struck);
        if let Err(why) = t.session(&mut |_| ()) {
            return why;
        }
    }
    let swap = &mut |x: Turn| {
        if !lasts && x.step <= 2 && x.place == place {
            std::mem::swap(x.seat, &mut struck)
        }
    };
    t.earn(place);
    let start = if lasts { first } else { t.sessions };
    let s = t.flagged(place, swap).expect("a flag");
    let j = s.flags(place)[0];
    let x = t.ask(s, place, j, |_, _| ()).expect("a response");
    let (c, known, p) = (challenge(&x.pick), t.shares(corrupt), row.format().params());
    let z = plus(&t.less(v, &x, &t.held(v, corrupt)), 1, &times(&c, &known));
    let z = if m == PRIME { centred(&z, m) } else { z };
    let [low, high] = [1, 3].map(|step| &x.heard[step][place][ECHO..ECHO + 48]);
    let w = point(&t.gid(), t.number(v), grids, p.k, (j, row.attempts()), &x.heard[0][place], low, high);
    let a = mldsa::sample::expand_a(row.format(), t.pk()[..32].try_into().expect("rho"));
    let whole = t.key(&plus(&known, 1, &t.stores.share(v, t.set)));
    let found = flips.iter().filter(|f| word(&a, **f, &w, &z, &c, image) == Some(word_of(&whole[f.1], f.2)));
    format!("{} of {} words found in session {}", found.count(), flips.len(), t.sessions - start)
}
/// 2^13 t1 of a public key, which lies near the image of the key.
pub fn high_image(pk: &[u8]) -> Vec<Poly> {
    let set = attacks_earned::algebra::set_of(pk);
    let mut t = vec![[0; 256]; set.params().k];
    mldsa::encode::pk_decode(set, pk, &mut t);
    t.iter().map(|x| x.map(|v| (v << 13) % mldsa::Q)).collect()
}

/// Eight sessions open in a new process. A bit of the credit flips where the last Open writes it. Then the coordinator
/// asks for each attempt that v has flagged.
pub fn credit<S: Stores>(t: &mut Table<S>, v: usize) -> String {
    let (place, row, mut left, mut flags) = (t.place(v), t.c.group().row().clone(), 0, 0);
    let arm = |last: bool| {
        move |x: Turn| {
            if last && (x.step, x.place) == (2, place) {
                slip_set(CREDIT, 1 << 20)
            }
        }
    };
    let stock: Vec<_> = (1..=8).map(|n| t.session(&mut arm(n == 8)).expect("a session")).collect();
    for mut s in stock {
        let (list, mut state) = (s.flags(place), s.states.remove(place).ok());
        for j in list {
            let Some(x) = state.take() else { break };
            let ask = [&[6][..], x.handle(), &[0; 8], &(j as u16).to_le_bytes()].concat();
            state = x.respond(&mut t.seats[place], &LEAD, &ask).ok().map(|x| x.0);
            left += usize::from(state.is_some());
        }
        flags += s.flags(place).len();
    }
    let earned = 8 * row.attempts() as u64 / row.price();
    format!("8 Opens earn {earned} responses at most; of {flags} flagged attempts {left} are answered")
}
/// The process of v holds a second key. One bit flips in the place at which Respond writes the credit.
pub fn ledger<S: Stores>(t: &mut Table<S>, v: usize, other: &S, bit: u64) -> String {
    let place = t.place(v);
    other.take_up(v, &mut t.seats[place], &|_| ());
    let (gid, mut before) = (t.gid(), 0);
    let x = t.answer(v, |_, p| {
        before = p.credit(&gid, &LEAD);
        slip_set(LEDGER, bit);
    });
    let (after, second) = (t.credit(place), t.seats[place].credit(other.group().gid(), &LEAD));
    format!(
        "a response leaves: {}; credit {before}, then {after}; the key with no Open has {second}",
        yes(x.is_ok())
    )
}

/// Between Sign and Respond the honest signer a gives way to the corrupt party c, which is no signer, in the set of the
/// state, in its second copy or in both.
pub fn exchange<S: Stores>(t: &mut Table<S>, v: usize, (a, c): (usize, usize), copies: [bool; 2]) -> String {
    let [set, copy] = copies.map(|x| if x { t.set ^ 1 << a ^ 1 << c } else { t.set });
    let x = t.answer(v, |state, _| inner::reset_flagged(state, set, copy));
    let corrupt: Vec<_> = t.others(v).into_iter().filter(|&l| l != a).chain([c]).collect();
    let keys = t.held(v, &corrupt);
    t.reads(v, x, &[keys])
}
/// Behind the first tests of Respond the bit of the honest signer a flips in the set (6, a hook of the crate) or in both
/// copies (SETS).
pub fn loss<S: Stores>(t: &mut Table<S>, v: usize, a: usize, fault: u8) -> String {
    let x = t.answer(v, |_, _| slip_set(fault, 1 << a as Parties));
    let corrupt: Vec<_> = t.others(v).into_iter().filter(|&l| l != a).collect();
    let keys = t.held(v, &corrupt);
    t.reads(v, x, &[keys])
}

/// Three bits flip in the rest that v keeps, at its second Open: bit 63 of one value, and bits 63 and 31 of the next. A
/// second table runs the same sessions with no fault, and the flags of v are compared.
pub fn rest<S: Stores>(sound: &mut Table<S>, struck: &mut Table<S>, v: usize) -> String {
    let (place, mut counts) = (sound.place(v), [0; 3]);
    for n in 1..=16 {
        let a = sound.session(&mut |_| ()).expect("a session").flags(place);
        let arm = &mut |x: Turn| {
            if (n, x.step, x.place) == (2, 2, place) {
                slip_set(REST, 1)
            }
        };
        let b = struck.session(arm).expect("a session").flags(place);
        let more = b.iter().filter(|j| !a.contains(j)).count();
        counts = [counts[0] + a.len(), counts[1] + b.len(), counts[2] + more];
    }
    let [a, b, more] = counts;
    format!(
        "of 48 attempts {a} are flagged with no fault and {b} here, {more} of them refused by the sound test"
    )
}

/// 7 of 10 on small groups, with the cheaters 2, 4, 6, 7, 8 and 9. In each of three processes party 0 keeps a rest and a
/// share for a set in which the honest party 1 stands for the cheater c = 6, 4 or 2. A fault exchanges the two in the name
/// of this set, so that party 0 answers the cheaters under 2 c / (c + 1) times its weight. Less their part, a response is
/// y + (2 c / (c + 1)) c' s1 modulo p', which shows c' s1 modulo c + 1. Each fault serves two responses.
pub fn weight<S: Stores>(t: &mut Table<S>, struck: bool) -> String {
    let (set, mut key, mut shown) = (t.set, vec![[0; 256]; 7], Vec::new());
    assert_eq!(set, 0b11_1101_0101);
    let (known, keys) = (t.shares(&t.others(0)), t.held(0, &t.others(0)));
    let whole = t.key(&plus(&known, 1, &t.stores.share(0, set)));
    for (c, crt) in [(6, 15), (4, 21), (2, 70)] {
        t.meet(set ^ 1 << c ^ 2);
        t.session(&mut |_| ()).expect("a session");
        let mut first = t.seats.remove(0);
        inner::strike_kept(&mut first, 0, if struck { 1 << c ^ 2 } else { 0 });
        t.meet(set);
        t.seats[0] = first;
        let d = c + 1;
        let ratio = (0..d).map(|k| k * PRIME + 2 * c).find(|x| x % d == 0).expect("a residue") / d;
        let mut seen = Vec::new();
        for _ in 0..2 {
            let x = match t.session(&mut |_| ()).and_then(|_| t.answer(0, |_, _| ())) {
                Ok(x) => x,
                Err(why) => return why,
            };
            let c = challenge(&x.pick);
            seen.push((c, plus(&t.less(0, &x, &keys), ratio, &times(&c, &known))));
        }
        let part: Ints = (0..7).map(|l| modulo(d, &seen, l, ratio)).collect();
        shown.push(format!("{d}: {}", yes(centred(&part, d) == centred(&whole, d))));
        key = plus(&key, crt, &part);
    }
    format!("key found modulo {}; from all three {}", shown.join(", "), t.signs(&centred(&key, 105)))
}
/// Polynomial l of s1 modulo the prime d, by elimination on the values that lie nearest to a multiple of the ratio.
fn modulo(d: i64, seen: &[([i64; 256], Ints)], l: usize, ratio: i64) -> [i64; 256] {
    let near =
        |r: i64| (0..d).map(|u| (((r - ratio * u + PRIME / 2).rem_euclid(PRIME) - PRIME / 2).abs(), u)).min();
    let row = |c: &[i64; 256], i: usize| {
        (0..256).map(move |j| if i >= j { c[i - j] } else { -c[256 + i - j] }).collect()
    };
    let mut all: Vec<(i64, i64, Vec<i64>)> = Vec::new();
    for (c, r) in seen {
        all.extend((0..256).filter_map(|i| near(r[l][i]).map(|(gap, u)| (gap, u, row(c, i)))));
    }
    all.sort();
    let mut pivots: Vec<Vec<i64>> = vec![Vec::new(); 256];
    for (_, u, mut x) in all {
        x.push(u);
        for j in 0..256 {
            let f = x[j].rem_euclid(d);
            if f != 0 && pivots[j].is_empty() {
                pivots[j] = x.iter().map(|a| (a * f.pow(d as u32 - 2)).rem_euclid(d)).collect();
                break;
            }
            x.iter_mut().zip(&pivots[j]).skip(j).for_each(|(a, b)| *a = (*a - f * b).rem_euclid(d));
        }
    }
    let mut s = [0; 256];
    for j in (0..256).rev().filter(|&j| !pivots[j].is_empty()) {
        s[j] = (pivots[j][256] - (j + 1..256).map(|a| pivots[j][a] * s[a]).sum::<i64>()).rem_euclid(d);
    }
    s
}
