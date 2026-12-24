//! Two pairs in three rounds. Group 0 holds the places 0 and 1, and group 1 the places 2 and 3.
use crate::chain::{begin, body_pad, key, next, show};
use crate::halves::add;
use crate::params::{Form::Pairs, HALF_Z, P};
use crate::solve::{Shown, first_part, from_flags, right, sparse, whole};
use crate::switch::{Rule, without};
use crate::wipe::xor;
use crate::{
    Coordinator, Digest, Keeper, Key, Made, Name, Opened, Tape, fresh, generated, keys, lifted, listing,
};
use crate::{forges_with, list, piece, quotient, response, stock, toss};
use attacks_pingo::{expect, forges, say};
use mldsa::ring;
use rayon::prelude::*;
use std::collections::HashMap;

/// The processes of parties 1 to 4 and a coordinator, whose stock the adversary orders at will.
struct Net {
    c: Coordinator,
    ks: Vec<Keeper>,
    approvers: u16,
    lists: usize,
}

/// An open list after List and one Flags request on all places, as the coordinator knows it.
struct Open {
    name: Name,
    asks: [Vec<u8>; 2],
    listed: Vec<Vec<u8>>,
    d: Digest,
    at: Vec<Opened>,
    /// The places with a pick, and the replies to Flags.
    picks: Vec<(usize, [i32; 256])>,
    r: Vec<Vec<u8>>,
    /// The flags of both groups up to the first pass, and the values show of this place.
    flags: Vec<[u8; 2]>,
    shows: Option<[Key; 2]>,
    /// The value show of group 0 at the first place, which is true if group 1 passes there.
    early: Key,
}

type Response = ([i32; 256], [[i32; 256]; 5]);

fn bytes(label: &str, toss: u64) -> [[u8; 96]; 4] {
    [0, 1, 2, 3].map(|i| fresh(label, i, toss))
}

/// List at one process: on an approval, or as a helper.
fn listed(k: &mut Keeper, ask: &[u8], approvers: u16, msg: &[u8]) -> Option<Vec<u8>> {
    if approvers >> (k.s.i - 1) & 1 == 1 { k.approve(ask, 15, b"", msg) } else { k.help(ask) }.ok()
}

/// The coin from the four replies to List.
fn coin(r: &[Vec<u8>]) -> Vec<u8> {
    let mut coin = vec![0; 64];
    for at in 0..4 {
        xor(&mut coin[32 * (at / 2)..][..32], &r[at][..32]);
        xor(&mut coin[32 * (1 - at / 2)..][..32], &r[at][32..]);
    }
    coin
}

/// A new process that takes these bytes at the toss and is sent the recorded list of strings.
fn again(key: &keys::World, i: usize, tape: &Tape, bytes: &[u8; 96]) -> Option<Keeper> {
    let mut k = key.process(i);
    let Made::Kept(pool) = k.s.toss(&tape.first, bytes).unwrap().0.step(&k.s, &tape.asked[0][i]).ok()? else {
        unreachable!()
    };
    k.keep(*pool).unwrap();
    Some(k)
}

impl Net {
    fn new(key: &keys::World) -> Net {
        let approvers = if key.group.approvers() == 4 { 15 } else { 0b1110 };
        Net { c: key.coordinator(15), ks: (0..4).map(|i| key.process(i)).collect(), approvers, lists: 0 }
    }

    fn attempts(&mut self, pool: &Name, count: usize) -> Vec<Opened> {
        stock(&mut self.c, &mut self.ks, pool, count);
        std::mem::take(&mut self.c.free)
    }

    /// List and Flags on all places, and the walk to the first pass. The picks are public, and place 2 holds them.
    fn run(&mut self, pool: &Name, at: Vec<Opened>, msg: &[u8]) -> Option<Open> {
        let ((ask, d1, _), approvers) = (listing(&self.c, pool, self.approvers, &at, msg), self.approvers);
        let listed: Vec<_> =
            self.ks.iter_mut().map(|k| listed(k, &ask, approvers, msg)).collect::<Option<_>>()?;
        self.lists += 1;
        let (name, coin) = (list::name_of(&d1), coin(&listed));
        let flags = [&name[..], &[0, at.len() as u8], &coin].concat();
        let r: Vec<_> = self.ks.iter_mut().map(|k| k.flags(&flags).unwrap()).collect();
        let picks =
            Vec::from_iter(self.ks[2].lists.last().unwrap().chain.places.iter().map(|p| (p.k, p.pick.c)));
        let (d, taken) =
            (list::opened(&self.c.g, &d1, &coin), &self.c.pools[self.c.pool(pool).unwrap()].taken);
        let values = |a: usize| [&r[a][..32], &r[a + 1][..32], &r[2 - a][32..64], &r[3 - a][32..64]].concat();
        let mut ch = [0, 1].map(|g| *begin(Pairs, &d, 3 << (2 * g), &values(2 * g)).0);
        let (mut seen, mut shows, mut early, keys) =
            (Vec::new(), None, [0; 32], 64 + picks.len().div_ceil(8));
        for m in 0..picks.len() {
            let body = |j: usize| {
                let mut pad = *body_pad(Pairs, &ch[j / 2], j as u16 + 1, &taken[32 * j..32 * j + 32]).0;
                xor(&mut pad[1..], &r[j][keys + 32 * m..][..32]);
                ((pad[0] ^ (r[j][64 + m / 8] >> (m % 8))) & 1, pad[1..].to_vec())
            };
            let b = [0, 1, 2, 3].map(body);
            let far = |g: usize| [&b[2 - 2 * g].1[..], &b[3 - 2 * g].1].concat();
            seen.push([b[0].0, b[2].0]);
            if m == 0 {
                early = *show(Pairs, &ch[0], &far(0)).0;
            }
            if b[0].0 & b[2].0 == 1 {
                shows = Some([0, 1].map(|g| *show(Pairs, &ch[g], &far(g)).0));
                break;
            }
            let keys = |g: usize| if b[2 * g].0 == 1 { far(g) } else { vec![0; 64] };
            ch = [0, 1].map(|g| *next(Pairs, &ch[g], b[2 * g].0, &keys(g)).0);
        }
        Some(Open { name, asks: [ask, flags], listed, d, at, picks, r, flags: seen, shows, early })
    }

    /// Call at both parties of a group on place k. It gives the response of the group, modulo p'.
    fn call(&mut self, x: &Open, g: usize, k: usize, value: &Key) -> Vec<u32> {
        let ask = [&x.name[..], &[k as u8], value].concat();
        let part = |k: &mut Keeper| response::unpacked(&k.call(&ask).unwrap()).unwrap();
        self.ks[2 * g..2 * g + 2].iter_mut().flat_map(part).collect()
    }

    fn close(&mut self, x: &Open) {
        self.ks.iter_mut().for_each(|k| k.close(&x.name));
    }

    /// A list of one attempt. It gives challenge and summed response if the attempt passes.
    fn alone(&mut self, pool: &Name, x: Opened, msg: &[u8]) -> Option<Response> {
        let x = self.run(pool, vec![x], msg)?;
        let out = x.shows.map(|s| {
            let (a, b) = (self.call(&x, 0, 0, &s[0]), self.call(&x, 1, 0, &s[1]));
            (x.picks[0].1, lifted(&Vec::from_iter(a.iter().zip(&b).map(|(u, v)| add(*u, *v, P)))))
        });
        self.close(&x);
        out
    }
}

/// All processes start again on the bytes of their first toss, and the block is committed, opened and taken again.
pub fn restart() {
    let key = generated(Pairs, 13, 4, 4, 0);
    let life = |msg: &[u8], number: u64| {
        let mut net = Net::new(&key);
        let pool = toss(&mut net.c, &mut net.ks, (32, 0), &bytes("restart", number)).0;
        let at = net.attempts(&pool, 32);
        (Vec::from_iter(at.into_iter().map(|x| net.alone(&pool, x, msg))), pool)
    };
    let first = life(b"one", 0);
    for (number, what) in [(0, "all repeat"), (1, "control, new bytes")] {
        let second = life(b"two", number);
        let both =
            Vec::from_iter(first.0.iter().zip(&second.0).filter_map(|(x, y)| x.as_ref().zip(y.as_ref())));
        let forged =
            both.iter().filter(|p| quotient(p.0, p.1).is_some_and(|s| forges(&key.group.pk, &s))).count();
        let same = first.1 == second.1;
        say!(
            "{what}: the same pool: {same}; {} indices of 32 are released in both lives, {forged} forge",
            both.len()
        );
        expect(!both.is_empty() && same == (number == 0) && forged == if same { both.len() } else { 0 });
    }
}

/// The cheater stands at place 0, and its partner is sound. Both parties of group 1 repeat their strings in second
/// processes, or in the control only the one at place 2. Group 1 is called on the second place of a list, and group 0
/// on the first, with a value that the cheater holds. So the sound partner frees the attempt that group 1 answered.
pub fn copied_pair() {
    let key = generated(Pairs, 13, 4, 4, 0);
    for both in [true, false] {
        let mut net = Net::new(&key);
        let (pool, tape) = toss(&mut net.c, &mut net.ks, (256, 0), &bytes("copied", 0));
        let copy = |i: usize| again(&key, i, &tape, &fresh("copied", i, 0)).unwrap();
        let mut copies = Vec::from_iter((2..3 + usize::from(both)).map(copy));
        let (mut freed, mut second, mut forged) = (0, 0, 0);
        for _ in 0..4 {
            let (commit, open, take) = stock(&mut net.c, &mut net.ks, &pool, 64);
            for (k, open) in copies.iter_mut().zip(&open[2..]) {
                k.commit(&commit).and_then(|_| k.open(open)).and_then(|_| k.take(&take)).unwrap();
            }
            while net.c.free() > 0 {
                let at = net.c.free.split_off(net.c.free() - 2);
                let mut x = net.run(&pool, at, b"one").unwrap();
                let (Some(shows), true) = (x.shows, x.flags == [[1, 0], [1, 1]]) else {
                    net.close(&x);
                    continue;
                };
                let one = (x.picks[1].1, lifted(&net.call(&x, 1, 1, &shows[1])));
                let own = *net.ks[0].lists.last().unwrap().chain.places[0].show.0;
                net.call(&x, 0, 0, &own);
                freed += 1;
                net.ks[2..].iter_mut().zip(&mut copies).for_each(|(a, b)| std::mem::swap(a, b));
                let again = x.at.pop().unwrap();
                if both {
                    let y = net.run(&pool, vec![again], b"two").unwrap();
                    if let Some(shows) = y.shows {
                        let two = (y.picks[0].1, lifted(&net.call(&y, 1, 0, &shows[1])));
                        second += 1;
                        forged +=
                            usize::from(quotient(&one, &two).is_some_and(|s| forges_with(&net.ks[0], &s)));
                    }
                    net.close(&y);
                } else {
                    // Place 3 refuses the list, so the coordinator sends its old values in the coin.
                    let (ask, d1, _) = listing(&net.c, &pool, 15, &[again], b"two");
                    let r = Vec::from_iter(net.ks.iter_mut().map(|k| listed(k, &ask, 15, b"two")));
                    assert!(r[3].is_none());
                    let r = Vec::from_iter(r.into_iter().map(|y| y.unwrap_or(x.listed[3].clone())));
                    let name = list::name_of(&d1);
                    second += usize::from(net.ks[2].flags(&[&name[..], &[0, 1], &coin(&r)].concat()).is_ok());
                    net.ks.iter_mut().for_each(|k| k.close(&name));
                }
                net.ks[2..].iter_mut().zip(&mut copies).for_each(|(a, b)| std::mem::swap(a, b));
            }
        }
        let what = if both { "both parties of a pair repeat" } else { "control, one of them repeats" };
        say!(
            "{what}: {freed} answered attempts freed at the other pair, {second} second answers, {forged} forge"
        );
        expect(freed > 3 && forged == second && (second > 0) == both);
    }
}

/// After the flags up to the first pass have shown, the coordinator calls both parties of group 0 at a first place that
/// they rejected. For this it needs no cheater. Group 1 is called there on the value of the cheater at place 2, and then
/// the attempt that passed is listed again.
pub fn rejected_call() {
    let key = generated(Pairs, 13, 4, 4, 0);
    let play = || {
        let mut net = Net::new(&key);
        let (pool, mut counts) = (toss(&mut net.c, &mut net.ks, (256, 0), &bytes("rejected", 0)).0, [0; 3]);
        for _ in 0..32 {
            let at = net.attempts(&pool, 8);
            let mut x = net.run(&pool, at, b"m").unwrap();
            if x.flags[0] == [0, 1] && x.shows.is_some() {
                let (k, c) = x.picks[0];
                // The judge: the flag is 0 at this party, and the bytes are its half of the response.
                let leaves = |p: usize| {
                    let (own, open) = (&net.ks[p], net.ks[p].lists.last().unwrap());
                    let w = rime::parts::times(65, &c, &own.pools[0].shares[0]);
                    let z = response::respond(&open.attempts[k].drawn[0].y, &w, 1);
                    let (rejected, half) =
                        (open.chain.places[0].marks.0[0] == 0, z.0[HALF_Z * p..HALF_Z * (p + 1)].to_vec());
                    let part = net.ks[p].call(&[&x.name[..], &[k as u8], &x.early].concat());
                    rejected && part.is_ok_and(|x| response::unpacked(&x).unwrap() == half)
                };
                let left = [0, 1].map(leaves) == [true; 2];
                let own = *net.ks[2].lists.last().unwrap().chain.places[0].show.0;
                net.call(&x, 1, k, &own);
                let passed = x.at.swap_remove(x.picks[x.flags.len() - 1].0);
                let again = net.run(&pool, vec![passed], b"two").map(|y| net.close(&y));
                let now = [true, left, again.is_some()];
                (0..3).for_each(|j| counts[j] += usize::from(now[j]));
            }
            net.close(&x);
        }
        counts
    };
    let (dropped, kept) = (without(Rule::Flag, play), play());
    for (c, what) in [(dropped, "no test of the own flag"), (kept, "control, all rules")] {
        say!(
            "{what}: {} calls, {} rejected responses leave, {} first passes are listed again",
            c[0],
            c[1],
            c[2]
        );
    }
    expect(dropped[0] > 3 && dropped[1..] == [dropped[0]; 2] && kept[1..] == [0, 0]);
}

/// A host joins the stocks of two keys of one description. Lists under the first key name attempts of the second.
pub fn foreign_pool() {
    let keys = [0, 1].map(|run| generated(Pairs, 13, 4, 4, run));
    let (mut own, mut other) = (Net::new(&keys[0]), Net::new(&keys[1]));
    let pool = toss(&mut own.c, &mut own.ks, (24, 0), &bytes("own", 0)).0;
    let (far, at) =
        (toss(&mut other.c, &mut other.ks, (48, 0), &bytes("other", 0)).0, own.attempts(&pool, 24));
    let run = |own: &mut Net, at: Vec<Opened>| {
        Vec::from_iter(at.into_iter().filter_map(|x| Some((x.w.clone(), own.alone(&pool, x, b"m")?))))
    };
    let apart = other.attempts(&far, 24);
    let refused = (run(&mut own, apart).len(), own.lists);
    let joined = other.attempts(&far, 24);
    own.ks.iter_mut().zip(&mut other.ks).for_each(|(a, b)| a.free.append(&mut b.free));
    let foreign = run(&mut own, joined);
    crate::foreign(&keys, refused, &foreign, &run(&mut own, at));
}

/// Party 1, a helper at place 0, repeats its string in a second process. The cheater is its mate at place 2.
struct Twins {
    net: Net,
    twin: Keeper,
    pool: Name,
    /// The true link key of place 0, from the cheater's stream, and the one that the twin takes.
    links: [Key; 2],
}

impl Twins {
    fn new(key: &keys::World, label: &str) -> Twins {
        let mut net = Net::new(key);
        let (pool, tape) = toss(&mut net.c, &mut net.ks, (4096, 0), &bytes(label, 0));
        let link: Key = *net.ks[2].pools[0].links[0].stream(b"link").word(1).secret().0;
        let mut other = link;
        other[31] ^= 1;
        Twins { twin: again(key, 0, &tape, &fresh(label, 0, 0)).unwrap(), net, pool, links: [link, other] }
    }

    /// A block, in which the twin is sent a link string with one bit changed.
    fn attempts(&mut self) -> Vec<Opened> {
        let (commit, mut open, take) = stock(&mut self.net.c, &mut self.net.ks, &self.pool, 64);
        *open[0].last_mut().unwrap() ^= 1;
        let k = &mut self.twin;
        k.commit(&commit).and_then(|_| k.open(&open[0])).and_then(|_| k.take(&take)).unwrap();
        std::mem::take(&mut self.net.c.free)
    }

    /// A list at all processes, with the flag of group 0 that the two bodies of place 0 show at each place, if any.
    fn run(&mut self, at: Vec<Opened>) -> (Open, Vec<Option<u8>>) {
        let x = self.net.run(&self.pool, at, &self.net.lists.to_le_bytes()).unwrap();
        let other = self.twin.help(&x.asks[0]).and_then(|_| self.twin.flags(&x.asks[1])).unwrap();
        let read = |(m, p): (usize, &(usize, [i32; 256]))| {
            let at = 64 + x.picks.len().div_ceil(8) + 32 * m;
            (0..2).find(|&b| {
                let mut sum = *key(Pairs, &self.links[0], &x.d, p.0, b).0;
                xor(&mut sum, &key(Pairs, &self.links[1], &x.d, p.0, b).0[..]);
                xor(&mut sum, &x.r[0][at..at + 32]);
                sum == other[at..at + 32]
            })
        };
        let flags = x.picks.iter().enumerate().map(read).collect();
        (x, flags)
    }

    /// Calls the first pass at all processes, or closes the list. It gives the place and z of group 0.
    fn end(&mut self, x: &Open) -> Option<(usize, [[i32; 256]; 11])> {
        let Some(shows) = x.shows else {
            self.net.close(x);
            self.twin.close(&x.name);
            return None;
        };
        let ((k, c), own, g) = (x.picks[x.flags.len() - 1], &self.net.ks[2], &self.net.c.g);
        let (known, mut image) =
            (piece::image(&g.a, &own.lists.last().unwrap().attempts[k].drawn[0].y), x.at[k].w.clone());
        (0..6).for_each(|l| ring::sub_assign(&mut image[l], &known.0[l]));
        let z = lifted(&self.net.call(x, 0, k, &shows[0]));
        self.net.call(x, 1, k, &shows[1]);
        self.twin.call(&[&x.name[..], &[k as u8], &shows[0]].concat()).unwrap();
        Some((k, whole(&self.net.c.g, &z, &image, &c, &self.net.c.g.images[1])))
    }
}

/// Flags read on twelve lists, with the link string out of the pads and under all rules.
pub fn flags() {
    let key = generated(Pairs, 13, 3, 4, 0);
    let play = || {
        let (mut t, mut counts) = (Twins::new(&key, "flags"), [0; 4]);
        let mut free = t.attempts();
        for _ in 0..12 {
            let (mut x, read) = t.run(free);
            let places = &t.net.ks[1].lists.last().unwrap().chain.places;
            for (m, p) in places.iter().enumerate() {
                let (dead, true_flag) =
                    (usize::from(m >= x.flags.len()), usize::from(read[m] == Some(p.marks.0[0])));
                counts =
                    [counts[0] + 1, counts[1] + true_flag, counts[2] + dead, counts[3] + dead * true_flag];
            }
            free = x.at.split_off(t.end(&x).unwrap().0 + 1);
        }
        counts
    };
    let (dropped, kept) = (without(Rule::Owned, play), play());
    for (c, what) in [(dropped, "pads without the link string"), (kept, "control, all rules")] {
        say!("{what}: {} of {} flags read, {} of {} at dead places", c[1], c[0], c[3], c[2]);
    }
    expect(dropped[0] == dropped[1] && dropped[2] > 500 && kept[1] == 0);
}

/// The flags that a released attempt has shown.
const FLAGS: usize = 600;

/// One pool. The cheater keeps attempts on which its own pair always passes. Six flags sort out those that always pass,
/// which lead lists, and those that never do. Of the others it takes 62 that pass at a rate near 0.37, as where the coin
/// of bit 31 alone fails, reads more flags on them, and then has them tested. It lists the rest on a message that the
/// honest parties decline, which spends them.
fn gather(key: &keys::World, label: &str) -> (Vec<Shown>, [usize; 2]) {
    let (mut t, mut out, mut taken, mut declined) = (Twins::new(key, label), Vec::new(), 0, 0);
    let mut seen: HashMap<u16, Vec<([u16; 49], f64)>> = HashMap::new();
    let [mut new, mut sure, mut tried, mut kept, mut ripe, mut junk] = [(); 6].map(|()| Vec::<Opened>::new());
    while taken < 62 || kept.len() + ripe.len() > 0 {
        if new.len() < 32 {
            for x in t.attempts() {
                let (own, trials) = (&t.net.ks[2], &t.net.c.g.trials);
                let coins = &own.free.iter().find(|y| y.j == x.j).unwrap().drawn[0].coins.0;
                if (0..33).all(|b| coins[b] < trials[b]) { new.push(x) } else { junk.push(x) }
            }
        }
        if junk.len() >= 64 {
            let ask = listing(&t.net.c, &t.pool, 0b1011, &junk.split_off(junk.len() - 64), b"").0;
            t.net.ks.iter_mut().chain([&mut t.twin]).for_each(|k| k.decline(&ask).unwrap());
            declined += 1;
        }
        let lead = if taken < 62 { None } else { ripe.pop().or_else(|| new.pop()) };
        let mut at = Vec::from_iter(lead.into_iter().chain(sure.pop()));
        if taken < 62 {
            let later = tried.split_off(tried.len().min(48));
            let first = new.split_off(new.len().min(64 - at.len() - tried.len()));
            at.extend(
                std::mem::replace(&mut new, first).into_iter().chain(std::mem::replace(&mut tried, later)),
            );
        } else {
            at.append(&mut kept);
        }
        let (mut x, read) = t.run(at);
        for (m, (k, c)) in x.picks.iter().enumerate().skip(x.flags.len()) {
            seen.entry(x.at[*k].j).or_default().extend(read[m].map(|b| (sparse(c), f64::from(b))));
        }
        let Some((k, z)) = t.end(&x) else { continue };
        out.extend(seen.remove(&x.at[k].j).filter(|s| s.len() == FLAGS).map(|seen| Shown { z, seen }));
        for y in x.at.drain(k + 1..) {
            let flags = seen.get(&y.j).map_or(&[][..], |s| s);
            let (n, ones) = (flags.len(), flags.iter().map(|f| f.1).sum::<f64>());
            let near = |low: f64, high: f64| (low..high).contains(&(ones / n as f64));
            let to = match n {
                ..6 => &mut new,
                _ if ones == n as f64 && sure.len() < 400 => &mut sure,
                _ if ones == 0.0 || ones == n as f64 => &mut junk,
                48 if !near(0.2, 0.52) => &mut junk,
                6..128 => &mut tried,
                128 if taken == 62 || !near(0.27, 0.45) => &mut junk,
                128..FLAGS => &mut kept,
                _ if near(0.3, 0.44) => &mut ripe,
                _ => &mut junk,
            };
            taken += usize::from(n == 128 && taken < 62 && near(0.27, 0.45));
            to.push(y);
        }
    }
    (out, [t.net.lists, declined])
}

/// From flags to a forgery, on row 15. The second process runs beside the first on each list.
pub fn flags_to_key() {
    let key = generated(Pairs, 15, 3, 4, 0);
    let one = |i| without(Rule::Owned, || gather(&key, &format!("gather {i}")));
    let parts: Vec<_> = (0..8).into_par_iter().map(one).collect();
    let fit = |what: &str, parts: &[(Vec<Shown>, [usize; 2])], turn: usize| {
        let shown = Vec::from_iter(parts.iter().flat_map(|p| &p.0));
        let moved = |j: usize| Shown { z: shown[(j + turn) % shown.len()].z, seen: shown[j].seen.clone() };
        let moved = Vec::from_iter((0..shown.len()).map(moved));
        let found = from_flags(&Vec::from_iter(&moved), key.group.row().v as f64);
        let forged = first_part(&key.group, &key.group.images[1], &found)
            .is_some_and(|s| forges_with(&key.process(2), &s));
        let ([lists, declined], right) =
            ([0, 1].map(|j| parts.iter().map(|p| p.1[j]).sum::<usize>()), right(&found, &key.lacked(2)));
        say!(
            "{what}: {lists} lists and {declined} declined ones, {FLAGS} flags on each of {} released attempts: {right} \
             of 1536 right, forged: {forged}",
            shown.len()
        );
        forged
    };
    let forged = [4, 6, 8].map(|n| fit("pads without the link string", &parts[..n], 0));
    expect(forged[2] && !fit("control, flags beside the response of another attempt", &parts, 1));
}
