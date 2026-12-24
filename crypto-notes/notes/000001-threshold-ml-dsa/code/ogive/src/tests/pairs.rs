//! Two pairs: moves of a cheater at place 2 that work with one rule dropped, on rows 13 and 15, and refusals beside
//! twins.
use super::{World, on_both_rows, row};
use crate::chain::{begin, body_pad, key, next, show, slot_pad};
use crate::coordinator::Opened;
use crate::frame::h;
use crate::params::{HALF_Z, P, PART};
use crate::switch::{Rule, without};
use crate::wipe::{Wiped, xor};
use crate::{Abort, Coordinator, Digest, Form, Keeper, Key, Name, Next, Plan, lab, list, response};
use crate::{Group, KeyGen, Made, Party, PoolRelay, Signer};
use mldsa::ring;
use rime::parts::Vector;

const FORMS: [(Form, usize); 2] = [(Form::Pairs, 0), (Form::Slots, 3)];

fn world(form: Form, label: &str, stock: usize) -> World {
    let mut w = World::new(form, row(form), 4, 15, label);
    w.stock(stock);
    w
}
fn plan(places: usize, slots: usize) -> Plan {
    Plan { places, first: places, later: places, slots }
}
/// The attack works with the rule dropped, and fails with the rule kept.
fn needs(rule: Rule, attack: impl Fn() -> bool) {
    on_both_rows(|| {
        let row = row(Form::Pairs);
        assert!(without(rule, &attack), "the move fails without the rule {rule:?} on row {row}");
        assert!(!attack(), "the move works under the rule {rule:?} on row {row}");
    });
}
fn sum(parts: &[&[u8]]) -> Vec<u8> {
    let mut out = parts[0].to_vec();
    parts[1..].iter().for_each(|x| xor(&mut out, x));
    out
}
fn link(w: &World, at: usize) -> Key {
    *w.ks[at].pools[0].link.as_ref().unwrap().0
}
/// The true flags of a place's open list.
fn flags(k: &Keeper) -> Vec<u8> {
    k.lists.last().unwrap().chain.places.iter().map(|x| x.marks.0[0]).collect()
}
fn request(name: &Name, byte: usize, tail: &[u8]) -> Vec<u8> {
    [name, &[byte as u8][..], tail].concat()
}

/// The first Flags request, on n places.
fn first(name: &Name, n: usize, coin: &[u8]) -> Vec<u8> {
    [name, &[0, n as u8][..], coin].concat()
}

/// A list on which all four have sent List.
struct Listed {
    name: Name,
    d1: Digest,
    places: usize,
    coin: Vec<u8>,
}
fn listing(w: &mut World, places: usize, slots: usize, msg: &[u8]) -> Listed {
    let (s, ask) = w.c.list(&w.pool, 15, plan(places, slots), b"", msg).unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, 15, b"", msg).unwrap()).collect();
    let piece = |a: usize, b: usize| sum(&[&r[a][..32], &r[a + 1][..32], &r[b][32..], &r[b + 1][32..]]);
    let d1 = w.ks[0].lists.last().unwrap().d1;
    Listed { name: s.name(), d1, places, coin: [piece(0, 2), piece(2, 0)].concat() }
}
/// The replies to one stage on all places of a list.
struct View {
    form: Form,
    name: Name,
    d: Digest,
    /// The numbers of the places with a pick.
    at: Vec<usize>,
    r: Vec<Vec<u8>>,
    /// The public strings from which the places took their link keys.
    taken: Vec<Key>,
}
fn taken(w: &World) -> Vec<Key> {
    w.ks.iter().map(|k| k.pools[0].taken).collect()
}
fn view(w: &mut World, places: usize, slots: usize) -> View {
    if w.c.free() < places {
        w.stock(32);
    }
    let x = listing(w, places, slots, b"m");
    let r = w.each(&vec![first(&x.name, places, &x.coin); 4], Keeper::flags);
    let at = w.ks[0].lists.last().unwrap().chain.places.iter().map(|p| p.k).collect();
    let d = list::opened(w.c.group(), &x.d1, &x.coin);
    View { form: w.c.group().form(), name: x.name, d, at, r, taken: taken(w) }
}
/// What a place shows: the flags of both groups, the four keys and both chain values.
struct Shown {
    bits: [u8; 2],
    keys: Vec<u8>,
    ch: [Digest; 2],
}
/// The flag and the key in body m of the reply of place j, under a chain value.
fn body(v: &View, m: usize, ch: &Digest, j: usize) -> (u8, Vec<u8>) {
    let (reply, from) = (&v.r[j], 64 + v.at.len().div_ceil(8) + 32 * m);
    let pad = body_pad(v.form, ch, j as u16 + 1, &v.taken[j]);
    ((pad.0[0] ^ (reply[64 + m / 8] >> (m % 8))) & 1, sum(&[&pad.0[1..], &reply[from..from + 32]]))
}
impl View {
    fn slot(&self, j: usize, t: usize) -> &[u8] {
        let from = 64 + self.at.len().div_ceil(8) + 32 * self.at.len() + PART * t;
        &self.r[j][from..from + PART]
    }
    /// All that opens to the coordinator, up to the first pass.
    fn walk(&self) -> Vec<Shown> {
        let values = |a: usize, b: usize| {
            [&self.r[a][..32], &self.r[a + 1][..32], &self.r[b][32..64], &self.r[b + 1][32..64]].concat()
        };
        let mut ch =
            [*begin(self.form, &self.d, 3, &values(0, 2)).0, *begin(self.form, &self.d, 12, &values(2, 0)).0];
        let mut out = Vec::new();
        for m in 0..self.at.len() {
            let x: Vec<_> = (0..4).map(|j| body(self, m, &ch[j / 2], j)).collect();
            let (bits, keys) = ([x[0].0, x[2].0], x.iter().flat_map(|y| y.1.clone()).collect::<Vec<u8>>());
            let far =
                |g: usize| if bits[g] == 1 { keys[64 - 64 * g..128 - 64 * g].to_vec() } else { vec![0; 64] };
            let later = [0, 1].map(|g| *next(self.form, &ch[g], bits[g], &far(g)).0);
            out.push(Shown { bits, keys, ch });
            if bits == [1, 1] {
                break;
            }
            ch = later;
        }
        out
    }
    /// Whether body m of place j opens under ch to its true flag and key.
    fn opens(&self, w: &World, j: usize, m: usize, ch: &Digest) -> bool {
        let (b, k) = body(self, m, ch, j);
        b == flags(&w.ks[j])[m] && k == key(self.form, &link(w, j), &self.d, self.at[m], b).0[..]
    }
}
/// Runs lists until one fits the move, and gives its result.
fn until(
    form: Form,
    slots: usize,
    places: usize,
    mut play: impl FnMut(&mut World, &View) -> Option<bool>,
) -> bool {
    let mut w = world(form, "until", 32);
    for _ in 0..60 {
        let v = view(&mut w, places, slots);
        if let Some(x) = play(&mut w, &v) {
            return x;
        }
        w.ks.iter_mut().for_each(|k| k.close(&v.name));
    }
    panic!("no list fits the move");
}
fn passes(w: &World) -> Vec<usize> {
    let (a, b) = (flags(&w.ks[0]), flags(&w.ks[2]));
    (0..a.len()).filter(|&m| a[m] & b[m] == 1).collect()
}
/// The true part of the response of place j at body m.
fn part(w: &World, j: usize, m: usize) -> Vec<u8> {
    let (l, share) = (w.ks[j].lists.last().unwrap(), &w.ks[j].pools[0].shares[0]);
    let x = &l.chain.places[m];
    let z = response::respond(&l.attempts[x.k].drawn[0].y, &rime::parts::times(65, &x.pick.c, share), 1);
    response::packed(&z.0[HALF_Z * (j % 2)..HALF_Z * (j % 2 + 1)]).0.to_vec()
}

#[test]
fn a_chain_needs_both_keys_for_a_miss() {
    for (form, slots) in FORMS {
        needs(Rule::Both, || {
            until(form, slots, 6, |w, v| {
                let first = *passes(w).first().filter(|&&m| m == 0 && v.at.len() > 1)?;
                let last = v.walk().pop().unwrap();
                let own = key(form, &link(w, 2), &v.d, v.at[first], 0);
                let ch = next(form, &last.ch[0], 1, &[&own.0[..], &last.keys[96..]].concat());
                Some(v.opens(w, 0, first + 1, &ch.0))
            })
        });
    }
}

#[test]
fn a_chain_starts_on_one_view() {
    for (form, slots) in FORMS {
        needs(Rule::Start, || {
            let mut w = world(form, "views", 4);
            let x = listing(&mut w, 4, slots, b"m");
            let other = [&x.coin[..32], &[0; 32]].concat();
            let mut asks = vec![first(&x.name, 4, &x.coin); 4];
            asks[0] = first(&x.name, 4, &other);
            let r = w.each(&asks, Keeper::flags);
            let picks = |j: usize| w.ks[j].lists[0].chain.places.iter().map(|p| p.k).collect::<Vec<_>>();
            let hash = |j: usize| w.ks[j].lists[0].chain.places[0].pick.ctilde;
            assert!(picks(0)[0] == picks(1)[0] && hash(0) != hash(1));
            [&other, &x.coin].into_iter().enumerate().all(|(j, coin)| {
                let d = list::opened(w.c.group(), &x.d1, coin);
                let own: Key = h(form, b"start").part(&link(&w, 2)).part(&d).public();
                let ch = begin(form, &d, 3, &[&r[0][..32], &r[1][..32], &own[..], &r[3][32..64]].concat());
                View { form, name: x.name, d, at: picks(j), r: r.clone(), taken: taken(&w) }
                    .opens(&w, j, 0, &ch.0)
            })
        });
    }
}

#[test]
fn the_length_of_answer_reads_no_flag() {
    on_both_rows(lengths);
}
fn lengths() {
    let (mut w, mut counts) = (world(Form::Slots, "lengths", 32), Vec::new());
    for _ in 0..12 {
        let v = view(&mut w, 5, 3);
        let s = v.at.len();
        assert!(v.r.iter().all(|x| x.len() == 64 + s.div_ceil(8) + 32 * s + 3 * PART));
        counts.push(flags(&w.ks[0]).iter().sum::<u8>().min(3));
        w.ks.iter_mut().for_each(|k| k.close(&v.name));
    }
    assert!(counts.iter().any(|&x| x != counts[0]));
}

#[test]
fn the_fill_has_a_key() {
    needs(Rule::Fill, || {
        until(Form::Slots, 3, 3, |w, v| {
            let count = Some(usize::from(flags(&w.ks[0]).iter().sum::<u8>())).filter(|&x| x < 3)?;
            let fill = h(Form::Slots, b"fill").part(&v.d).word(1).part(&v.taken[0]).stream(v.r[0].len() - 64);
            let tail = &fill.0[fill.0.len() - 3 * PART..];
            Some((0..3).filter(|&t| v.slot(0, t) != &tail[PART * t..PART * (t + 1)]).count() == count)
        })
    });
}

#[test]
fn a_slot_needs_both_keys_for_a_pass() {
    needs(Rule::Lock, || {
        until(Form::Slots, 3, 4, |w, v| {
            let x = v.walk().into_iter().next().filter(|x| x.bits == [1, 0])?;
            let own = key(Form::Slots, &link(w, 2), &v.d, v.at[0], 1);
            let value = show(Form::Slots, &x.ch[0], &[&own.0[..], &x.keys[96..]].concat());
            let pad = slot_pad(Form::Slots, &x.ch[0], &value.0, 1, &v.taken[0]);
            Some(sum(&[v.slot(0, 0), &pad.0]) == part(w, 0, 0))
        })
    });
}

/// The cheater reads all bodies of its pair, and calls the second pass with the last chain value that it knows.
fn behind(form: Form, slots: usize) -> bool {
    until(form, slots, 4, |w, v| {
        let m = *passes(w).get(1).filter(|&&m| m < 3)?;
        let keys = [2, 3].map(|j| *key(form, &link(w, j), &v.d, v.at[m], 1).0).concat();
        let value = show(form, &v.walk().pop().unwrap().ch[0], &keys);
        Some(w.ks[0].call(&request(&v.name, v.at[m], &value.0[..])).is_ok())
    })
}
#[test]
fn a_call_behind_the_first_pass_is_refused() {
    for (form, slots) in FORMS {
        needs(Rule::Live, || behind(form, slots));
        needs(Rule::Showing, || behind(form, slots));
    }
}

#[test]
fn a_call_needs_the_own_flag() {
    for (form, slots) in FORMS {
        needs(Rule::Flag, || {
            until(form, slots, 4, |w, v| {
                let x = v.walk().into_iter().next().filter(|x| x.bits == [0, 1])?;
                let (value, before) = (show(form, &x.ch[0], &x.keys[64..]), w.ks[0].free());
                let rejected = part(w, 0, 0);
                let out = w.ks[0].call(&request(&v.name, v.at[0], &value.0[..]));
                Some(out.is_ok_and(|z| slots > 0 || z == rejected) && w.ks[0].free() > before)
            })
        });
    }
}

#[test]
fn the_coin_needs_each_honest_party() {
    for (form, slots) in FORMS {
        needs(Rule::Across, || {
            let mut w = world(form, "unasked", 2);
            let (s, ask) = w.c.list(&w.pool, 15, plan(2, slots), b"", b"m").unwrap();
            let r: Vec<_> = w.ks[..3].iter_mut().map(|k| k.approve(&ask, 15, b"", b"m").unwrap()).collect();
            let coin = [sum(&[&r[0][..32], &r[1][..32], &r[2][32..]]), vec![0; 32]].concat();
            w.ks[0].flags(&first(&s.name(), 2, &coin)).is_ok()
        });
    }
}

/// (z - z') / (c - c') in R_q, for responses mod p' on one nonce.
fn solve(c: [[i32; 256]; 2], z: [Vec<u32>; 2]) -> Vec<[i32; 256]> {
    let power =
        |x: u32| (0..23).rev().fold(1, |a, b| ring::mul(ring::mul(a, a), [1, x][(8_380_415 >> b) & 1]));
    let mut d = ring::lifted(&core::array::from_fn(|i| c[0][i] - c[1][i]));
    ring::ntt(&mut d);
    let centred = |p: usize| ((z[0][p] + P + P / 2 - z[1][p]) % P) as i32 - (P / 2) as i32;
    let poly = |l: usize| {
        let mut x = ring::lifted(&core::array::from_fn(|i| centred(256 * l + i)));
        ring::ntt(&mut x);
        (0..256).for_each(|i| x[i] = ring::mul(x[i], power(d[i])));
        ring::intt(&mut x);
        ring::centred(&x)
    };
    (0..5).map(poly).collect()
}
#[test]
fn a_called_attempt_is_spent() {
    needs(Rule::Mark, || {
        let (mut w, mut seen) = (world(Form::Pairs, "again", 32), Vec::new());
        for t in 0..32u8 {
            let x = &w.c.free[0];
            let again = Opened { pool: x.pool, j: x.j, ct: x.ct, w: x.w.clone() };
            let (s, ask) = w.c.list(&w.pool, 15, plan(1, 0), b"", &[t]).unwrap();
            let r: Result<Vec<_>, _> = w.ks.iter_mut().map(|k| k.approve(&ask, 15, b"", &[t])).collect();
            let Ok(r) = r else { return false };
            let Next::Test(s, asks) = s.step(&mut w.c, &r).unwrap() else { continue };
            let r = w.each(&asks, Keeper::flags);
            let (c, name) = (w.ks[0].lists.last().unwrap().chain.places[0].pick.c, s.name());
            let Next::Call(_, asks) = s.step(&mut w.c, &r).unwrap() else {
                w.ks.iter_mut().for_each(|k| k.close(&name));
                seen.clear();
                continue;
            };
            let r = w.each(&asks, Keeper::call);
            seen.push((c, [0, 1].map(|j| response::unpacked(&r[j]).unwrap()).concat()));
            w.c.free.insert(0, again);
            if let [a, b] = &seen[..] {
                return solve([a.0, b.0], [a.1.clone(), b.1.clone()]) == w.ks[0].s.pieces[0].one();
            }
        }
        panic!("no attempt passes twice");
    });
}

/// A second world on the same label is a copy of all states.
#[test]
fn a_copy_cannot_be_asked_for_other_slots() {
    needs(Rule::Number, || {
        let (mut w, mut twin) = (world(Form::Slots, "numbers", 60), world(Form::Slots, "numbers", 60));
        for _ in 0..10 {
            let (x, y) = (listing(&mut w, 6, 3, b"m"), listing(&mut twin, 6, 2, b"m"));
            let own = w.ks[0].flags(&first(&x.name, 6, &x.coin)).unwrap();
            let Ok(other) = twin.ks[0].flags(&first(&y.name, 6, &x.coin)) else { return false };
            let b = flags(&w.ks[0]);
            let at = |m: usize| 64 + b.len().div_ceil(8) + 32 * m;
            if let Some(cut) = (0..b.len()).find(|&m| own[at(m)..at(m + 1)] != other[at(m)..at(m + 1)]) {
                return b[..cut].iter().sum::<u8>() == 2 && b[cut - 1] == 1;
            }
        }
        panic!("no list has two passes");
    });
}

/// One block, in which the cheater gives place 0 the link key x in the Open request. It says whether place 0 answers.
fn relink(w: &mut World, x: &Key) -> bool {
    let (b, ask) = w.c.commit(&w.pool, 6).unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
    let (b, mut asks) = b.committed(&w.c, &r).unwrap();
    let (k, mate) = (&w.ks[0], w.ks[2].s.i);
    let pad = crate::frame::f::<32>(k.s.key(mate), crate::frame::LINK, mate.into(), &k.pools[0].pid);
    asks[0].truncate(19 + 4 * 64 + 12 * crate::halves::half_len(k.s.g.row()));
    asks[0].extend(sum(&[&pad.0[..], x]));
    let mut r: Vec<_> = (1..4).map(|at| w.ks[at].open(&asks[at]).unwrap()).collect();
    match w.ks[0].open(&asks[0]) {
        Ok(own) => r.insert(0, own),
        Err(e) => {
            assert_eq!(e, Abort::Refused);
            return false;
        }
    }
    assert!(link(w, 0) == *x);
    let take = b.opened(&mut w.c, &r).unwrap();
    w.ks.iter_mut().for_each(|k| k.take(&take).unwrap());
    true
}
/// Two states of place 0 hold two link keys that the cheater knows. It reads all flags from the sum of their bodies.
fn two_links(mut w: World, mut twin: World) -> bool {
    if !relink(&mut w, &[1; 32]) || !relink(&mut twin, &[2; 32]) {
        return false;
    }
    let (x, y) = (listing(&mut w, 6, 0, b"m"), listing(&mut twin, 6, 0, b"m"));
    let ask = first(&x.name, x.places, &x.coin);
    let (own, other) = (w.ks[0].flags(&ask).unwrap(), twin.ks[0].flags(&ask).unwrap());
    let (d, b) = (list::opened(w.c.group(), &y.d1, &x.coin), flags(&w.ks[0]));
    (0..b.len()).all(|m| {
        let (at, k) = (64 + b.len().div_ceil(8) + 32 * m, w.ks[0].lists[0].chain.places[m].k);
        let guess = |bit| {
            sum(&[
                &key(Form::Pairs, &[1; 32], &d, k, bit).0[..],
                &key(Form::Pairs, &[2; 32], &d, k, bit).0[..],
            ])
        };
        let seen = sum(&[&own[at..at + 32], &other[at..at + 32]]);
        seen == guess(b[m]) && seen != guess(1 - b[m])
    })
}
#[test]
fn a_link_key_is_taken_once() {
    let linked = || {
        let mut w = world(Form::Pairs, "links", 1);
        w.c.free.clear();
        w
    };
    without(Rule::Owned, || needs(Rule::Once, || two_links(linked(), linked())));
    on_both_rows(|| assert!(!without(Rule::Once, || two_links(linked(), linked()))));
}
#[test]
fn a_copy_from_before_the_link_key_shows_no_flag() {
    let fresh = || World::new(Form::Pairs, row(Form::Pairs), 4, 15, "links");
    needs(Rule::Owned, || two_links(fresh(), fresh()));
}

/// With no party corrupt, the coordinator shares a key with party 3 in the name of party 2, plays the three other
/// places on public data, and asks party 3 as a helper. One part of a response shows two polynomials of the piece.
fn planted() -> bool {
    let Ok((victim, known)) = KeyGen::planted(row(Form::Pairs)) else { return false };
    let group = || {
        let g = &victim.g;
        let rho = g.pk[..32].try_into().unwrap();
        Group::new(&g.terms, &g.did, &g.gid, rho, &g.sid, g.ids.clone(), g.images.clone()).unwrap()
    };
    let played = |i: Party| Signer {
        g: group(),
        i,
        keys: (1..6).map(|l| Wiped::new(if (i, l) == (2, 3) { known } else { [1; 32] })).collect(),
        held: Vec::new(),
        seeds: Wiped::new(Vec::new()),
        pieces: vec![Vector::zero(65)],
        _fill: [0; _],
    };
    let (set, mut c) = (0b11110, Coordinator::new(group(), 0b11110).unwrap());
    let (mut relay, ask) = PoolRelay::begin(c.group(), set, 64, 0).unwrap();
    let (two, four, five) = (played(2), played(4), played(5));
    let mut ks = Vec::from([two, victim, four, five].map(Keeper::new));
    let toss = |k: &Keeper| k.s.toss(&ask, &[k.s.i as u8; 96]).unwrap();
    let (runs, strings): (Vec<_>, Vec<_>) = ks.iter().map(toss).unzip();
    for ((k, run), x) in ks.iter_mut().zip(runs).zip(relay.round(&strings).unwrap()) {
        let Ok(Made::Kept(pool)) = run.step(&k.s, &x) else { panic!() };
        k.keep(*pool).unwrap();
    }
    let mut w = World { pool: c.keep(relay.seen().unwrap()).unwrap(), c, ks, set };
    w.stock(32);
    w.ks[3].pools[0].link = Some(w.ks[0].pools[0].links[0].stream(b"link").word(5).secret());
    for _ in 0..32 {
        let (s, ask) = w.c.list(&w.pool, 0b01010, plan(1, 0), b"", b"m").unwrap();
        let list = |k: &mut Keeper| if k.s.i == 3 { k.help(&ask) } else { k.approve(&ask, set, b"", b"m") };
        let r: Vec<_> = w.ks.iter_mut().map(|k| list(k).unwrap()).collect();
        let name = s.name();
        if let Next::Test(_, asks) = s.step(&mut w.c, &r).unwrap() {
            (0..2).for_each(|at| drop(w.ks[at].flags(&asks[at]).unwrap()));
            let own = &w.ks[0].lists[0];
            let (x, y) = (&own.chain.places[0], &own.attempts[0].drawn[0].y);
            let (c, y, ask) = (x.pick.c, response::respond(y, y, 0), request(&name, 0, &x.show.0[..]));
            if let Ok(part) = w.ks[1].call(&ask) {
                let z = [&y.0[..HALF_Z], &response::unpacked(&part).unwrap()].concat();
                return solve([c, [0; 256]], [z, y.0.to_vec()])[3..] == w.ks[1].s.pieces[0].one()[3..];
            }
        }
        w.ks.iter_mut().for_each(|k| k.close(&name));
    }
    panic!("no flag in 32 lists");
}
#[test]
fn identifiers_stop_a_pair_key_that_no_tag_has_stopped() {
    needs(Rule::Identifier, planted);
}

/// A List request with some of its bytes changed, at place 0.
fn changed(form: Form, slots: usize, change: impl Fn(&mut Vec<u8>)) -> Result<Vec<u8>, Abort> {
    let mut w = world(form, "refusals", 2);
    let (_, mut ask) = w.c.list(&w.pool, 15, plan(2, slots), b"", b"m").unwrap();
    change(&mut ask);
    let x = list::read_list(&ask)?;
    let out = w.ks[0].approve(&ask, x.set, &x.ctx, &x.msg);
    assert_eq!(w.ks[0].free(), if out.is_ok() { 0 } else { 2 });
    out
}
#[test]
fn list_tests_set_approvers_and_slots() {
    for (form, slots) in FORMS {
        assert!(changed(form, slots, |_| ()).is_ok());
        assert_eq!(changed(form, slots, |x| x[0] ^= 1), Err(Abort::Refused));
        assert_eq!(changed(form, slots, |x| x[16] = 7), Err(Abort::Refused));
        assert_eq!(changed(form, slots, |x| x[18] = 7), Err(Abort::Refused));
        assert_eq!(changed(form, slots, |x| x[18] = 23), Err(Abort::Refused));
        assert_eq!(changed(form, slots, |x| x[20] = 9), Err(Abort::Refused));
        assert_eq!(changed(form, slots, |x| x[20] = 8).is_ok(), slots > 0);
        assert_eq!(changed(form, slots, |x| x[20] = 0).is_ok(), slots == 0);
        assert_eq!(changed(form, slots, |x| x[27] = x[24]), Err(Abort::Refused));
    }
}

#[test]
fn a_list_needs_the_link_key_of_its_pool() {
    let mut w = world(Form::Pairs, "second", 4);
    let (_, signers) = lab::deal(&lab::description(Form::Pairs, 13, 4, 4, 3), "second");
    let (pools, seen) = lab::ideal(&signers, 15, 16, 0, "another");
    w.ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
    w.pool = w.c.keep(seen).unwrap();
    assert!(w.c.list(&w.pool, 15, plan(2, 0), b"", b"m").is_err());
    w.c.pools[1].taken = vec![0; 128];
    let (_, ask) = w.c.list(&w.pool, 15, plan(2, 0), b"", b"m").unwrap();
    assert_eq!(w.ks[0].approve(&ask, 15, b"", b"m"), Err(Abort::Refused));
    w.stock(8);
    assert!(w.ks[0].approve(&ask, 15, b"", b"m").is_ok());
}

#[test]
fn a_later_open_takes_no_link_key() {
    type Change = fn(&mut Vec<u8>);
    let changes: [(Change, _); 5] = [
        (|_| (), None),
        (|x| *x.last_mut().unwrap() ^= 1, Some(Abort::Refused)),
        (|x| *x.iter_mut().rev().nth(31).unwrap() ^= 128, Some(Abort::Refused)),
        (|x| x.truncate(x.len() - 32), Some(Abort::Malformed)),
        (|x| x.extend([7; 32]), Some(Abort::Malformed)),
    ];
    for ((form, _), (change, due)) in FORMS.into_iter().flat_map(|x| changes.map(|y| (x, y))) {
        let mut w = world(form, "later", 1);
        let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
        let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
        let (before, asks) = (link(&w, 0), b.committed(&w.c, &r).unwrap().1);
        let mut changed = asks[0].clone();
        change(&mut changed);
        assert_eq!(w.ks[0].open(&changed).err(), due);
        assert!(link(&w, 0) == before);
        assert_eq!(w.ks[0].open(&asks[0]), Err(Abort::Refused));
    }
}

/// The first block is lost once the places below commits have sent Commit and those below opens have sent Open.
#[test]
fn a_lost_first_block_leaves_the_pool() {
    for (form, slots) in FORMS {
        for (commits, opens) in [(0, 0), (1, 0), (3, 0), (4, 0), (4, 1), (4, 3), (4, 4)] {
            let mut w = World::new(form, 13, 4, 15, "lost");
            let (b, ask) = w.c.commit(&w.pool, 2).unwrap();
            let r: Vec<_> = w.ks[..commits].iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
            if commits == 4 {
                let asks = b.committed(&w.c, &r).unwrap().1;
                (0..opens).for_each(|at| drop(w.ks[at].open(&asks[at]).unwrap()));
            }
            assert!(w.c.list(&w.pool, 15, plan(2, slots), b"", b"m").is_err());
            let (sig, _) = w.sign(plan(6, slots), b"m");
            harness::stock::assert_verifies(w.c.group().public_key(), b"", b"m", &sig);
        }
    }
}
#[test]
fn the_first_two_blocks_of_a_pool_run_side_by_side() {
    let mut w = World::new(Form::Pairs, 13, 4, 15, "both");
    let blocks = [w.c.commit(&w.pool, 8).unwrap(), w.c.commit(&w.pool, 8).unwrap()];
    let opens = blocks.map(|(b, ask)| {
        let r = w.each(&vec![ask; 4], Keeper::commit);
        b.committed(&w.c, &r).unwrap()
    });
    for (b, asks) in opens.into_iter().rev() {
        let r = w.each(&asks, Keeper::open);
        let take = b.opened(&mut w.c, &r).unwrap();
        w.ks.iter_mut().for_each(|k| k.take(&take).unwrap());
    }
    assert_eq!(w.c.pools[0].taken, taken(&w).concat());
    let (sig, _) = w.sign(plan(16, 0), b"m");
    harness::stock::assert_verifies(w.c.group().public_key(), b"", b"m", &sig);
}

#[test]
fn a_false_piece_closes_the_list() {
    for (form, slots) in FORMS {
        for (byte, passes) in [(0, false), (31, false), (32, true)] {
            let mut w = world(form, "coin", 2);
            let x = listing(&mut w, 2, slots, b"m");
            let (ask, mut coin) = (first(&x.name, 2, &x.coin), x.coin.clone());
            coin[byte] ^= 1;
            assert_eq!(w.ks[0].flags(&first(&x.name, 2, &coin)).err(), (!passes).then_some(Abort::Nobody));
            assert!(w.ks[0].flags(&ask).is_err() && w.ks[0].lists.is_empty() && w.ks[0].free() == 0);
            assert!(w.ks[1].flags(&ask).is_ok());
        }
    }
}

#[test]
fn a_call_needs_its_value_once() {
    for (form, slots) in FORMS {
        assert!(until(form, slots, 4, |w, v| {
            let x = v.walk().pop().filter(|x| x.bits == [1, 1] && passes(w)[0] == 0)?;
            let (value, before) = (show(form, &x.ch[0], &x.keys[64..]), w.ks[0].free());
            let ask = request(&v.name, v.at[0], &value.0[..]);
            let mut other = ask.clone();
            other[48] ^= 1;
            assert_eq!(w.ks[1].call(&other), Err(Abort::Nobody));
            assert_eq!(w.ks[1].call(&ask), Err(Abort::Refused));
            assert_eq!(w.ks[2].call(&request(&v.name, 9, &value.0[..])), Err(Abort::Refused));
            assert_eq!(w.ks[3].call(&ask[..48]), Err(Abort::Malformed));
            assert!(w.ks[1..].iter().all(|k| k.free() == before && k.lists.is_empty()));
            let sent = w.ks[0].call(&ask).unwrap().len();
            assert_eq!(w.ks[0].call(&ask), Err(Abort::Refused));
            Some(sent == if slots == 0 { PART } else { 0 } && w.ks[0].free() == before + 3 - v.at[0])
        }));
    }
}

#[test]
fn a_filled_body_counts_as_not_sent() {
    assert!(until(Form::Slots, 1, 4, |w, v| {
        let b = flags(&w.ks[0]);
        let at: Vec<_> = (0..b.len()).filter(|&m| b[m] == 1).collect();
        let ask = |m: usize| request(&v.name, v.at[m], &w.ks[0].lists[0].chain.places[m].show.0[..]);
        let (first, second) = (ask(*at.first()?), ask(*at.get(1)?));
        Some(w.ks[0].call(&second) == Err(Abort::Nobody) && w.ks[1].call(&first).is_ok())
    }));
}

#[test]
fn answer_serves_once_and_names_all_places() {
    let mut w = world(Form::Slots, "answer", 4);
    let x = listing(&mut w, 4, 3, b"m");
    let ask = first(&x.name, 4, &x.coin);
    assert_eq!(w.ks[1].flags(&first(&x.name, 3, &x.coin)), Err(Abort::Refused));
    assert!(w.ks[0].flags(&ask).is_ok() && w.ks[2].flags(&ask).is_ok());
    assert_eq!(w.ks[0].flags(&ask), Err(Abort::Malformed));
    assert_eq!(w.ks[2].flags(&request(&x.name, 4, &[4])), Err(Abort::Refused));
    assert!(w.ks[..3].iter().all(|k| k.lists.is_empty() && k.free() == 0));
}

#[test]
fn the_coordinator_refuses_unused_bits() {
    for bit in [0, 128] {
        let mut w = world(Form::Pairs, "unused", 2);
        let (s, ask) = w.c.list(&w.pool, 15, plan(2, 0), b"", b"m").unwrap();
        let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, 15, b"", b"m").unwrap()).collect();
        let Next::Test(s, asks) = s.step(&mut w.c, &r).unwrap() else { panic!("no pick") };
        let mut r = w.each(&asks, Keeper::flags);
        r[1][64] ^= bit;
        assert_eq!(s.step(&mut w.c, &r).err(), (bit > 0).then_some(Abort::Malformed));
    }
}

#[test]
fn steps_of_three_signers_close_a_list_of_pairs() {
    let mut w = world(Form::Pairs, "forms", 2);
    let x = listing(&mut w, 2, 0, b"m");
    assert_eq!(w.ks[0].score(&[&x.name[..], &[1, 0, 0], &[0; 96]].concat()), Err(Abort::Refused));
    assert_eq!(w.ks[1].release(&request(&x.name, 1, &[])), Err(Abort::Refused));
    assert_eq!(w.ks[2].reclaim(&[&x.name[..], &[0; 32]].concat()), Err(Abort::Refused));
    assert!(w.ks[..3].iter().all(|k| k.lists.is_empty() && k.free() == 0));
    assert!(w.ks[3].flags(&first(&x.name, 2, &x.coin)).is_ok());
}

#[test]
fn a_helper_answers_only_where_it_is_no_approver() {
    let (g, signers) = lab::deal(&lab::description(Form::Pairs, 13, 3, 4, 3), "helper");
    let (pools, seen) = lab::ideal(&signers, 15, 16, 0, "helper");
    let (mut c, mut ks) =
        (Coordinator::new(g, 15).unwrap(), signers.into_iter().map(Keeper::new).collect::<Vec<_>>());
    ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
    let pool = c.keep(seen).unwrap();
    let mut w = World { c, ks, set: 15, pool };
    w.stock(2);
    let (_, ask) = w.c.list(&pool, 7, plan(2, 0), b"", b"m").unwrap();
    assert_eq!(w.ks[0].help(&ask), Err(Abort::Refused));
    assert_eq!(w.ks[0].approve(&ask, 15, b"", b"n"), Err(Abort::Refused));
    assert_eq!(w.ks[0].approve(&ask, 15, b"m", b""), Err(Abort::Refused));
    assert!(w.ks[0].approve(&ask, 15, b"", b"m").is_ok() && w.ks[3].help(&ask).is_ok());
}

#[test]
fn a_set_holds_two_of_each_team() {
    let group = || lab::deal(&lab::description(Form::Pairs, 13, 4, 5, 3), "teams").0;
    for (set, fits) in
        [(0b01111, true), (0b11011, true), (0b11101, false), (0b00111, false), (0b100111, false)]
    {
        assert_eq!(group().serves(set), fits);
        assert_eq!(Coordinator::new(group(), set).is_ok(), fits);
    }
}

#[test]
fn flags_fall_at_the_rate_of_the_row() {
    for row in [13, 14] {
        let (mut w, mut seen, mut set) = (World::new(Form::Pairs, row, 4, 15, "rate"), 0.0, 0.0);
        for _ in 0..20 {
            w.stock(64);
            let v = view(&mut w, 64, 0);
            assert!(flags(&w.ks[0]) == flags(&w.ks[1]) && flags(&w.ks[2]) == flags(&w.ks[3]));
            seen += 2.0 * v.at.len() as f64;
            set += [0, 2].iter().flat_map(|&j| flags(&w.ks[j])).map(f64::from).sum::<f64>();
            w.ks.iter_mut().for_each(|k| k.close(&v.name));
        }
        let r = w.c.group().row();
        let (p, spread) = ((-(r.ln_mz as f64) / (64.0 * r.v as f64)).exp(), 2.0 / seen.sqrt());
        assert!((set / seen - p).abs() < spread && (set / seen - p / 1.2).abs() > spread, "{set} of {seen}");
    }
}

#[test]
fn flags_names_its_first_place() {
    for (from, fine) in [(2, true), (0, false), (3, false)] {
        let mut w = world(Form::Pairs, "from", 6);
        let x = listing(&mut w, 6, 0, b"m");
        assert!(w.ks[0].flags(&first(&x.name, 2, &x.coin)).is_ok());
        assert_eq!(w.ks[0].flags(&request(&x.name, from, &[1])).is_ok(), fine);
    }
}

#[test]
fn the_coordinator_tests_the_slots_of_its_plan() {
    for (form, slots, fine) in [
        (Form::Pairs, 0, true),
        (Form::Pairs, 1, false),
        (Form::Slots, 0, false),
        (Form::Slots, 8, true),
        (Form::Slots, 9, false),
    ] {
        let mut w = world(form, "plans", 2);
        assert_eq!(w.c.list(&w.pool, 15, plan(2, slots), b"", b"m").is_ok(), fine);
        assert_eq!(w.c.free(), 2 * usize::from(!fine));
    }
}
