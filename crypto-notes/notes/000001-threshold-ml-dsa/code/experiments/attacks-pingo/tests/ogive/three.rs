//! Three signers. Where a play has a cheater, it stands at place 2, and group 0 with the piece of party 3 is hidden.
use crate::circuit::{Op, Program};
use crate::frame::h;
use crate::group::Pick;
use crate::halves::{add, sub};
use crate::pack::{Bits, bits_at};
use crate::params::{Form::Three, HALF_Z, P, PART};
use crate::solve::{Shown, autocorrelation, first_part, from_counts, right, sparse, whole};
use crate::switch::{Rule, without};
use crate::wipe::xor;
use crate::{Coordinator, Digest, Keeper, Made, Name, Opened, Tape, fresh, generated, keys, lifted, listing};
use crate::{forges_with, lab, list, piece, quotient, response, score, stage, stock, toss};
use attacks_pingo::{expect, forges, say};
use mldsa::ring;
use rayon::prelude::*;
use rime::parts::times;
use std::collections::HashMap;

/// The circle and lo of the rows 1, 2 and 7, on which lists run.
const G: usize = 64;
const LO: usize = 16;

/// The processes of parties 1 to 3 and a coordinator, whose stock the adversary orders at will.
struct Net {
    c: Coordinator,
    ks: Vec<Keeper>,
    lists: usize,
    /// The value o of group 0 on each list of one attempt, with the true count for the judge.
    alone: Vec<(u8, i64)>,
}

/// An open list, as the coordinator knows it.
struct Open {
    name: Name,
    d1: Digest,
    mu: Digest,
    coin: Vec<u8>,
    at: Vec<Opened>,
    pb: [Digest; 3],
}

/// What a stage shows: the bare values o by group, the word and the replies.
struct Scored {
    o: [Vec<u8>; 3],
    word: u64,
    replies: Vec<Vec<u8>>,
}

impl Scored {
    fn told(&self, i: usize) -> Vec<u8> {
        let mut b = Bits::new(6 * self.o[0].len());
        self.o[(i + 1) % 3].iter().for_each(|&x| b.put(x.into(), 6));
        b.bytes.0.to_vec()
    }
}

impl Net {
    fn new(key: &keys::World) -> Net {
        Net {
            c: key.coordinator(7),
            ks: (0..3).map(|i| key.process(i)).collect(),
            lists: 0,
            alone: Vec::new(),
        }
    }

    fn toss(&mut self, counts: (u16, u16), bytes: [[u8; 96]; 3]) -> (Name, Tape) {
        toss(&mut self.c, &mut self.ks, counts, &bytes)
    }

    /// A pool with ideal kits.
    fn ideal(&mut self, key: &keys::World, kits: u16, label: &str) -> Name {
        let signers: Vec<_> = (0..3).map(|i| key.process(i).s).collect();
        let (pools, seen) = lab::ideal(&signers, 7, kits, kits, label);
        self.ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
        self.c.keep(seen).unwrap()
    }

    /// New attempts, taken out of the coordinator's stock.
    fn attempts(&mut self, pool: &Name, count: usize) -> Vec<Opened> {
        stock(&mut self.c, &mut self.ks, pool, count);
        std::mem::take(&mut self.c.free)
    }

    /// List, which all approve, or the attempts again if a party refuses.
    fn list(&mut self, pool: &Name, at: Vec<Opened>, msg: &[u8]) -> Result<Open, Vec<Opened>> {
        let (ask, d1, mu) = listing(&self.c, pool, 7, &at, msg);
        let r: Result<Vec<_>, _> = self.ks.iter_mut().map(|k| k.approve(&ask, 7, b"", msg)).collect();
        let Ok(r) = r else { return Err(at) };
        let mut coin = vec![0; 96];
        for g in 0..3 {
            xor(&mut coin[32 * g..32 * g + 32], &r[g][..32]);
            xor(&mut coin[32 * g..32 * g + 32], &r[(g + 1) % 3][32..]);
        }
        self.lists += 1;
        Ok(Open { name: list::name_of(&d1), d1, mu, coin, at, pb: [d1; 3] })
    }

    fn pick(&self, x: &Open, k: usize) -> Option<Pick> {
        Some(list::pick(&self.c.g, &x.mu, &x.at[k].w, &x.coin, &x.d1, k)?.0)
    }

    /// Score on the next n places, after the stage last if there is one.
    fn score(&mut self, x: &mut Open, n: usize, kit: usize, last: Option<&Scored>) -> Option<Scored> {
        let mut r = Vec::new();
        for i in 0..3 {
            let tail = last.map_or(x.coin.clone(), |s| s.told(i));
            let ask = [&x.name[..], &[n as u8], &(kit as u16).to_le_bytes(), &tail].concat();
            x.pb[i] = stage::asked(&x.pb[i], &ask);
            r.push(self.ks[i].score(&ask).ok()?);
        }
        let s = (0..65).find(|&s| stage::reply_bits(self.c.g.row(), s).div_ceil(8) == r[0].len()).unwrap();
        let bare =
            |g: usize, k: usize| bits_at(&r[g], 6 * k, 6) + 64 - bits_at(&r[(g + 1) % 3], 6 * (s + k), 6);
        let o = [0, 1, 2].map(|g| Vec::from_iter((0..s).map(|k| (bare(g, k) % 64) as u8)));
        let (mut word, mut from) = (0, 12 * s);
        for k in 0..s {
            for i in 0..3 {
                let entry = |v: usize| bits_at(&r[i], from + (s - k) * v, s - k) << k;
                word ^= entry(o[(i + 1) % 3][k].into()) ^ entry(G);
            }
            from += (s - k) * (G + 1);
        }
        Some(Scored { o, word, replies: r })
    }

    /// Release on place k of the stage. It gives the three halves without their seals, and the Reclaim requests.
    fn release(&mut self, x: &mut Open, k: usize, last: &Scored) -> ([Vec<u32>; 3], [Vec<u8>; 3]) {
        let r = [0, 1, 2].map(|i| {
            let ask = [&x.name[..], &[k as u8 + 1], &last.told(i)].concat();
            x.pb[i] = stage::asked(&x.pb[i], &ask);
            self.ks[i].release(&ask).unwrap()
        });
        let from = |l: usize, i: usize| &r[l][PART + 32 * (i - usize::from(i > l))..][..32];
        let seals = [0, 1, 2].map(|i| {
            Vec::from_iter(from((i + 1) % 3, i).iter().zip(from((i + 2) % 3, i)).map(|x| x.0 ^ x.1))
        });
        let half = |i: usize| {
            let (sent, mask) = (
                response::unpacked(&r[i][..PART]).unwrap(),
                stage::sealing(&x.pb[i], i as u16 + 1, &seals[i]),
            );
            Vec::from_iter((0..HALF_Z).map(|p| sub(sent[p], mask.0[p], P)))
        };
        ([0, 1, 2].map(half), seals.each_ref().map(|s| [&x.name[..], s].concat()))
    }

    fn reclaim(&mut self, showings: &[Vec<u8>; 3]) {
        self.ks.iter_mut().zip(showings).for_each(|(k, x)| k.reclaim(x).unwrap());
    }

    fn close(&mut self, x: &Open) {
        self.ks.iter_mut().for_each(|k| k.close(&x.name));
    }

    /// The places of the last stage with their challenges, which are public, as the cheater holds them.
    fn stage(&self) -> Vec<(usize, [i32; 256])> {
        let x = &self.ks[2].lists.last().unwrap().stage;
        x.places.iter().zip(&x.picks).map(|(&k, p)| (k, p.c)).collect()
    }

    /// Releases place k of the stage and reclaims. It gives z of the hidden group, which the cheater forms from the sum,
    /// the opened image and its own nonces and shares.
    fn hidden(&mut self, x: &mut Open, k: usize, last: &Scored) -> [[i32; 256]; 11] {
        let ((place, c), (m, showings)) = (self.stage()[k], self.release(x, k, last));
        let (own, mut z, mut image) = (&self.ks[2], summed(&m), x.at[place].w.clone());
        let open = own.lists.last().unwrap();
        for side in 0..2 {
            let (y, share) =
                (&open.attempts[place].drawn[side].y, &own.pools[own.pool(&open.pool).unwrap()].shares[side]);
            let known = response::respond(y, &times(65, &c, share), response::THIRD);
            (0..2 * HALF_Z).for_each(|p| z[p] = sub(z[p], known.0[p], P));
            (0..6).for_each(|l| ring::sub_assign(&mut image[l], &piece::image(&own.s.g.a, y).0[l]));
        }
        let out = whole(&self.c.g, &lifted(&z), &image, &c, &self.c.g.images[2]);
        self.reclaim(&showings);
        out
    }

    /// A list of one attempt under a kit. It gives challenge and summed response if the attempt passes.
    fn alone(
        &mut self,
        pool: &Name,
        x: Opened,
        kit: usize,
        msg: &[u8],
    ) -> Option<([i32; 256], [[i32; 256]; 5])> {
        let mut x = self.list(pool, vec![x], msg).ok()?;
        let scored = self.score(&mut x, 1, kit, None).unwrap();
        self.alone.push((scored.o[0][0], truth(self, 0)));
        let out = (scored.word == 1)
            .then(|| (self.pick(&x, 0).unwrap().c, lifted(&summed(&self.release(&mut x, 0, &scored).0))));
        self.close(&x);
        out
    }
}

/// The sum of the three responses, modulo p'.
fn summed(m: &[Vec<u32>; 3]) -> Vec<u32> {
    (0..2 * HALF_Z).map(|p| add(m[p / HALF_Z][p % HALF_Z], m[2][p % HALF_Z], P)).collect()
}

fn bytes(label: &str, toss: u64) -> [[u8; 96]; 3] {
    [0, 1, 2].map(|i| fresh(label, i, toss))
}

/// After a release at place k of a list, in stages of two places, the coordinator alone tries all labels on the common
/// mask R of place 2. Three times the half without R is short, also where shares lie in thirds.
pub fn labels() {
    let cases = [
        (1, 3, false, "N = 3"),
        (2, 4, false, "control, N = 4"),
        (2, 4, true, "N = 4, with k_S from a judge"),
    ];
    for (row, n, handed, what) in cases {
        let mut net = Net::new(&generated(Three, row, 3, n, 0));
        let (pool, mut kit, mut found, mut called) =
            (net.toss((128, 256), bytes("labels", 0)).0, 0, [0; 4], [0; 4]);
        let (public, mut wrong) = (h(Three, b"common").part(&net.c.pools[0].seen.pid).public(), 0);
        let key: [u8; 32] = if handed { *net.ks[0].pools[0].common.0 } else { public };
        for _ in 0..32 {
            let at = net.attempts(&pool, 4);
            let (mut x, mut stages) =
                (net.list(&pool, at, b"m").ok().unwrap(), Vec::<(Scored, usize, Vec<u8>)>::new());
            while stages.len() < 2 && stages.last().is_none_or(|s| s.0.word == 0) {
                let (from, scored) =
                    (2 * stages.len(), net.score(&mut x, 2, kit, stages.last().map(|s| &s.0)).unwrap());
                let hashes =
                    Vec::from_iter((from..from + 2).filter_map(|k| net.pick(&x, k)).flat_map(|p| p.ctilde));
                kit += scored.o[0].len();
                stages.push((scored, kit, hashes));
            }
            let last = &stages.last().unwrap().0;
            if last.word != 0 {
                let (k, opened) =
                    (last.word.trailing_zeros() as usize, list::opened(&net.c.g, &x.d1, &x.coin));
                let (place, half) = (2 * stages.len() - 2 + k, net.release(&mut x, k, last).0[2].clone());
                let label = |mut guess: u64| {
                    let mut d = opened;
                    for (scored, end, hashes) in &stages {
                        let (s, hit) = (scored.o[0].len(), scored.word != 0);
                        let (count, claimed) = if hit { (k + 1, 1u64 << k) } else { (s, 0) };
                        let (a, b) = (guess % (1 << count), (guess >> count) % (1 << count));
                        guess >>= 2 * count;
                        d = h(Three, b"stage").part(&d).word(2).word((end - s) as u16).part(hashes).public();
                        let x = scored
                            .o
                            .iter()
                            .fold(h(Three, b"claim").part(&d), |x, o| x.part(o))
                            .word(count as u16);
                        d = [claimed, a, b, a ^ b ^ claimed]
                            .iter()
                            .fold(x, |x, y| x.part(&y.to_le_bytes()))
                            .public();
                    }
                    h(Three, b"call").part(&d).word(k as u16 + 1).public::<64>()
                };
                let short = |lb: &Digest| {
                    let r = response::mask(h(Three, b"blind").part(&key).part(lb));
                    let thrice = |p: usize| 3 * add(half[p], r.0[p], P) % P;
                    (0..HALF_Z).filter(|&p| (P / 4..P - P / 4).contains(&thrice(p))).count() < 265
                };
                let fits = Vec::from_iter((0..4u64 << (2 * place)).map(label).filter(short));
                let truth = *net.ks[0].lists.last().unwrap().stage.d.0;
                (called[place], found[place]) =
                    (called[place] + 1, found[place] + usize::from(fits.contains(&truth)));
                wrong += fits.iter().filter(|&&lb| lb != truth).count();
            }
            net.close(&x);
        }
        say!(
            "{what}: releases at the places 1 to 4: {called:?}; label found among 4^k: {found:?}; false labels that fit: {wrong}"
        );
        expect(wrong == 0 && found == if n == 3 || handed { called } else { [0; 4] } && !called.contains(&0));
    }
}

/// The coordinator alone scores two places in two stages, releases the second, reclaims and lists it again.
pub fn called_place() {
    let mut net = Net::new(&generated(Three, 1, 3, 3, 0));
    let (pool, mut kit) = (net.toss((512, 512), bytes("called", 0)).0, 0);
    let (mut kept, mut released, mut refused, mut forged) = (None, 0, 0, false);
    while net.lists < 200 && !forged {
        let (msg, mut at) = ([net.lists as u8], net.attempts(&pool, 2));
        let old = kept.take().and_then(|(again, old)| {
            let other = std::mem::replace(&mut at[1], again);
            let listed = net.list(&pool, std::mem::take(&mut at), &msg);
            listed.map(|x| (x, old)).map_err(|back| (at = back, at[1] = other, refused += 1)).ok()
        });
        let (mut x, old) = match old {
            Some((x, old)) => (x, Some(old)),
            None => (net.list(&pool, at, &msg).ok().unwrap(), None),
        };
        let first = net.score(&mut x, 1, kit, None).unwrap();
        if first.word == 0 {
            let second = net.score(&mut x, 1, kit + 1, Some(&first)).unwrap();
            if second.word == 1 {
                let (c, (m, showings)) = (net.pick(&x, 1).unwrap().c, net.release(&mut x, 0, &second));
                net.reclaim(&showings);
                let new = (c, lifted(&summed(&m)));
                forged = old.and_then(|old| quotient(&old, &new)).is_some_and(|s| forges(&net.c.g.pk, &s));
                (kept, released) = (Some((x.at.pop().unwrap(), new)), released + 1);
                kit += 2;
                continue;
            }
        } else if let Some(old) = old {
            // A pass at the first place frees the second by the rule, and the old response stays of use.
            let showings = net.release(&mut x, 0, &first).1;
            net.reclaim(&showings);
            kept = Some((x.at.pop().unwrap(), old));
        }
        net.close(&x);
        kit += 2;
    }
    say!(
        "{} lists, {released} releases in a second stage, listed again and refused: {refused}, forged: {forged}",
        net.lists
    );
    expect(!forged && refused + 1 >= released && released > 20);
}

/// The cheater adds the first entries of the rows of both honest signers, less what its streams give. If the table of a
/// kit shows, up to a flip of all bits, an end of its arc gives the sum of the masks, and so the hidden count. Counts lie
/// in a narrow band, so the cheater takes the end that gives a count under 12. A table of equal bits has no end.
pub fn tables() {
    let key = generated(Three, 1, 3, 3, 0);
    let play = || {
        let (mut counts, mut seen) = ([0; 6], [0; G]);
        for toss in 0..8 {
            let mut net = Net::new(&key);
            let pool = net.toss((64, 64), bytes("tables", toss)).0;
            let at = net.attempts(&pool, 48);
            let mut x = net.list(&pool, at, b"m").ok().unwrap();
            let scored = net.score(&mut x, 48, 0, None).unwrap();
            let (own, s, mut from) = (&net.ks[2].lists[0].stage, scored.o[0].len(), 12 * scored.o[0].len());
            let words = |side: usize, tag: &[u8], n| {
                stage::words(net.ks[2].pools[0].links[side].stream(tag).part(&own.d.0[..]), s * n)
            };
            let (zero, pad) = ([words(0, b"zero", G + 1), words(1, b"zero", G + 1)], words(1, b"row", G));
            for k in 0..s {
                let o = [0, 1, 2].map(|g| usize::from(scored.o[g][k]));
                let row = |i: usize, x: usize| bits_at(&scored.replies[i], from + (s - k) * x, 1);
                let table = |padded: u64| {
                    (0..G).fold(0u64, |t, x| {
                        let known = (zero[0].0[(G + 1) * k + x] ^ zero[1].0[(G + 1) * k + x]) >> k & 1;
                        let one = row(1, x) ^ (pad.0[G * k + x] >> k & padded);
                        t ^ row(0, x) << ((o[0] + o[2] + x + LO) % G)
                            ^ one << ((o[1] + o[0] + x + LO) % G)
                            ^ known << x
                    })
                };
                let (read, masks) =
                    ([0, 1].map(table), usize::from(own.kits.0[k].mask[0] + own.kits.0[k].mask[1]));
                let ends = read.map(|t| t ^ t.rotate_left(1)).into_iter().find(|e| e.count_ones() == 2);
                let fits = (0..G)
                    .filter(|v| ends.unwrap_or(0) >> v & 1 == 1)
                    .map(|v| (o[0] + masks + 2 * G - v) % G);
                let fits = Vec::from_iter(fits.filter(|&n| n < 12));
                // The judge: the sum of the three pieces, and the count.
                let whole = net.ks.iter().fold(0, |b, p| b ^ p.lists[0].stage.kits.0[k].bits[0]) as u64;
                let count = truth(&net, k) as usize;
                let shown = read.iter().any(|&t| t == whole || t == !whole);
                let now = [true, shown, fits.len() == 1, fits == [count], whole == !0, fits.len() == 2];
                (0..6).for_each(|j| counts[j] += usize::from(now[j]));
                seen[count % G] += 1;
                from += (s - k) * (G + 1);
            }
        }
        (counts, seen.into_iter().max().unwrap())
    };
    let ((dropped, guess), (kept, _)) = (without(Rule::Rows, play), play());
    let [all, shown, read, right, full, both] = dropped;
    say!(
        "no pads on rows, {all} kits: {shown} tables show up to a flip; {read} hidden counts read, {right} true"
    );
    say!(
        "not read: {full} tables of ones, {both} with two ends in the band; the best fixed guess is true at {guess}"
    );
    say!("control, all rules, {} kits: {} tables show, {} counts read", kept[0], kept[1], kept[2]);
    expect(
        shown == all
            && read == right
            && read + full + both == all
            && 10 * read > 9 * all
            && kept[1..3] == [0, 0],
    );
}

/// The coordinator alone claims misses on a stage that holds a pass, and reads the first pass of the next stage. At a
/// pass rate p, the lowest set bit of a uniform word names it with chance p / (1 + p).
pub fn stage_behind_a_pass() {
    let key = generated(Three, 1, 3, 3, 0);
    let play = || {
        let mut net = Net::new(&key);
        let (pool, mut counts) = (net.toss((512, 512), bytes("behind", 0)).0, [0; 4]);
        for kit in (0..512).step_by(16) {
            let at = net.attempts(&pool, 16);
            let mut x = net.list(&pool, at, b"m").ok().unwrap();
            let first = net.score(&mut x, 8, kit, None).unwrap();
            if first.word != 0 {
                let second = net.score(&mut x, 8, kit + 8, Some(&first)).unwrap();
                let table = |k: usize| net.ks.iter().fold(0, |b, p| b ^ p.lists[0].stage.kits.0[k].bits[0]);
                let at = |k: usize| (second.o.iter().map(|o| usize::from(o[k])).sum::<usize>() + LO) % G;
                let passes = Vec::from_iter((0..second.o[0].len()).filter(|&k| table(k) >> at(k) & 1 == 1));
                let named = second.word.trailing_zeros() as usize == passes.first().copied().unwrap_or(64);
                let now = [1, usize::from(named), passes.len(), second.o[0].len()];
                (0..4).for_each(|j| counts[j] += now[j]);
            }
            net.close(&x);
        }
        counts
    };
    let (dropped, kept) = (without(Rule::Pieces, play), play());
    let chance = (kept[0] * kept[2]) as f64 / (kept[2] + kept[3]) as f64;
    say!(
        "no pieces in Claim: the word names the first pass in {} of {} stages behind a pass",
        dropped[1],
        dropped[0]
    );
    say!("control, all rules: in {} of {}, where chance gives {chance:.1}", kept[1], kept[0]);
    expect(dropped[0] > 10 && dropped[0] == dropped[1] && (kept[1] as f64) < chance + 2.0 * chance.sqrt());
}

/// The coordinator alone has attempts of one pool released, takes a block with the same indices in a second pool, and
/// lists the released attempts again.
pub fn marks_by_index() {
    let mut net = Net::new(&generated(Three, 1, 3, 3, 0));
    let pools = [0, 1].map(|toss| net.toss((48, 128), bytes("marks", toss)).0);
    let (mut old, mut kit) = (Vec::new(), 0..);
    for x in net.attempts(&pools[0], 48) {
        let mut x = net.list(&pools[0], vec![x], b"one").ok().unwrap();
        let scored = net.score(&mut x, 1, kit.next().unwrap(), None).unwrap();
        if scored.word == 1 {
            let (c, (m, showings)) = (net.pick(&x, 0).unwrap().c, net.release(&mut x, 0, &scored));
            net.reclaim(&showings);
            old.push((x.at.pop().unwrap(), (c, lifted(&summed(&m)))));
        }
        net.close(&x);
    }
    let (released, before) = (old.len(), (net.attempts(&pools[1], 48), net.lists).1);
    let again = |(x, one)| Some((one, net.alone(&pools[0], x, kit.next().unwrap(), b"two")?));
    let both = Vec::from_iter(old.into_iter().filter_map(again));
    let forged =
        both.iter().filter(|p| quotient(&p.0, &p.1).is_some_and(|s| forges(&net.c.g.pk, &s))).count();
    say!(
        "{released} attempts released, {} listed again, {} released again, {forged} forge",
        net.lists - before,
        both.len()
    );
    expect(released > 5 && net.lists == before && forged == 0);
}

/// All processes start again on the bytes of their first toss, and list the same attempts under the same kits. In the
/// control place 1 takes new bytes, which name a new pool.
pub fn restart() {
    let key = generated(Three, 1, 3, 3, 0);
    let life = |msg: &[u8], other: Option<usize>| {
        let (mut net, mut own) = (Net::new(&key), bytes("restart", 0));
        other.iter().for_each(|&i| own[i] = fresh("restart", i, 1));
        let pool = net.toss((48, 48), own).0;
        let at = net.attempts(&pool, 48);
        (Vec::from_iter(at.into_iter().enumerate().map(|(kit, x)| net.alone(&pool, x, kit, msg))), net.alone)
    };
    let first = life(b"one", None);
    for (other, what) in [(None, "all repeat"), (Some(1), "control, place 1 takes new bytes")] {
        let second = life(b"two", other);
        let both =
            Vec::from_iter(first.0.iter().zip(&second.0).filter_map(|(x, y)| x.as_ref().zip(y.as_ref())));
        let forged =
            both.iter().filter(|p| quotient(p.0, p.1).is_some_and(|s| forges(&key.group.pk, &s))).count();
        let apart =
            |(x, y): &(&(u8, i64), &(u8, i64))| (i64::from(x.0) - i64::from(y.0) - x.1 + y.1) % 64 == 0;
        let shown = first.1.iter().zip(&second.1).filter(apart).count();
        say!(
            "{what}: the difference of two counts is true at {shown} of 48 indices, {} are released twice, {forged} forge",
            both.len()
        );
        expect(
            !both.is_empty()
                && if other.is_none() {
                    (forged, shown) == (both.len(), 48)
                } else {
                    forged == 0 && shown < 5
                },
        );
    }
}

/// Place 0 alone is copied with its pool and blocks, beside the cheater. A replay of the unchanged requests rebuilds the
/// kept state, and so stands for a copy made after Keep. A copy scores under the kit that place 0 has used: on the same
/// list with one bit changed in the piece of the coin that it does not test, or on a list of another attempt, which
/// place 1 takes too. The coordinator subtracts the value o of the true run from the value that the copy sends. Last, a
/// released attempt is listed again, and a copy of the cheater's own state forms its halves of the coin.
pub fn one_copied_holder() {
    let key = generated(Three, 1, 3, 3, 0);
    let play = || {
        let mut net = Net::new(&key);
        let (pool, tape) = net.toss((96, 96), bytes("one copy", 0));
        let blocks = [0, 1].map(|_| stock(&mut net.c, &mut net.ks, &pool, 48));
        let copy = |i: usize| {
            let mut k = key.process(i);
            let mut run = k.s.toss(&tape.first, &fresh("one copy", i, 0)).unwrap().0;
            for asked in &tape.asked {
                match run.step(&k.s, &asked[i]).unwrap() {
                    Made::Round(next, _) => run = *next,
                    Made::Kept(own) => {
                        k.keep(*own).unwrap();
                        break;
                    }
                }
            }
            for (commit, open, take) in &blocks {
                k.commit(commit).and_then(|_| k.open(&open[i])).and_then(|_| k.take(take)).unwrap();
            }
            k
        };
        // Whether the copy scores, and whether its value less o is the difference of the two true counts.
        let second = |k: &mut Keeper, name: &Name, kit: usize, coin: &[u8], (o, count): (u8, i64)| {
            let Ok(reply) = k.score(&[&name[..], &[1], &(kit as u16).to_le_bytes(), coin].concat()) else {
                return [1, 0, 0];
            };
            let apart = bits_at(&reply, 0, 6) as i64 - i64::from(o) - counted(k, 0, 0) + count;
            [1, 1, usize::from(apart % 64 == 0)]
        };
        let (mut twin, mut late) = (copy(0), [copy(0), copy(2)]);
        let (mut at, mut counts) = (std::mem::take(&mut net.c.free).into_iter(), [[0; 3]; 3]);
        let mut add = |row: usize, now: [usize; 3]| (0..3).for_each(|j| counts[row][j] += now[j]);
        for kit in 0..72 {
            let mut x = net.list(&pool, vec![at.next().unwrap()], b"one").ok().unwrap();
            let scored = net.score(&mut x, 1, kit, None).unwrap();
            let first = (scored.o[0][0], truth(&net, 0));
            if kit >= 48 {
                std::mem::swap(&mut net.ks[0], &mut twin);
                let y = net.list(&pool, vec![at.next().unwrap()], b"two").ok().unwrap();
                add(1, second(&mut net.ks[0], &y.name, kit, &y.coin, first));
                net.close(&y);
                std::mem::swap(&mut net.ks[0], &mut twin);
            } else {
                twin.approve(&listing(&net.c, &pool, 7, &x.at, b"one").0, 7, b"", b"one").unwrap();
                let mut coin = x.coin.clone();
                coin[32] ^= 1;
                add(0, second(&mut twin, &x.name, kit, &coin, first));
                twin.close(&x.name);
            }
            if kit < 48 && scored.word == 1 {
                let showings = net.release(&mut x, 0, &scored).1;
                net.reclaim(&showings);
                let (ask, d1, _) = listing(&net.c, &pool, 7, &x.at, b"two");
                let [zero, two] = late.each_mut().map(|k| k.approve(&ask, 7, b"", b"two").unwrap());
                let (name, one) = (list::name_of(&d1), net.ks[1].approve(&ask, 7, b"", b"two").ok());
                let mut coin = [&zero[..32], &[0; 32], &two[..32]].concat();
                xor(&mut coin[64..], &zero[32..]);
                one.iter().for_each(|r| xor(&mut coin[..32], &r[32..]));
                let scores = second(&mut late[0], &name, kit, &coin, first)[1];
                add(2, [1, usize::from(one.is_some()), scores]);
                late.iter_mut().chain([&mut net.ks[1]]).for_each(|k| k.close(&name));
            }
            net.close(&x);
        }
        counts
    };
    let (kept, bare, unmarked) = (play(), without(Rule::Veil, play), without(Rule::Mark, play));
    for (row, what) in ["one nonce under a second challenge", "another nonce"].into_iter().enumerate() {
        let ([tried, scored, shown], [_, _, open]) = (kept[row], bare[row]);
        say!(
            "{what}, the same kit: the copy scores on {scored} of {tried} lists; the difference of two counts is true at {shown}, and with no veils at {open}"
        );
        expect(scored == tried && shown < 4 && bare[row] == [tried; 3]);
    }
    let ([tried, taken, scored], [then, freed, again]) = (kept[2], unmarked[2]);
    say!(
        "a released attempt again: place 1 takes {taken} of {tried} lists, and the copy scores on {scored}; with no mark on the called place {freed} and {again} of {then}"
    );
    expect(tried > 5 && (taken, scored) == (0, 0) && unmarked[2] == [then; 3]);
}

/// A host joins the stocks of two keys of one description. Lists under the first key name attempts of the second.
pub fn foreign_pool() {
    let keys = [0, 1].map(|run| generated(Three, 1, 3, 3, run));
    let (mut own, mut other) = (Net::new(&keys[0]), Net::new(&keys[1]));
    let pools = [own.toss((32, 128), bytes("own", 0)).0, other.toss((64, 64), bytes("other", 0)).0];
    let mut kit = 0..;
    let mut run = |own: &mut Net, at: Vec<Opened>| {
        let one = |x: Opened| Some((x.w.clone(), own.alone(&pools[0], x, kit.next().unwrap(), b"m")?));
        Vec::from_iter(at.into_iter().filter_map(one))
    };
    let apart = other.attempts(&pools[1], 32);
    let refused = (run(&mut own, apart).len(), own.lists);
    let joined = other.attempts(&pools[1], 32);
    own.ks.iter_mut().zip(&mut other.ks).for_each(|(a, b)| a.free.append(&mut b.free));
    let (foreign, at) = (run(&mut own, joined), own.attempts(&pools[0], 32));
    crate::foreign(&keys, refused, &foreign, &run(&mut own, at));
}

/// A set of numbers, as bits.
#[derive(Clone, PartialEq)]
struct Set(Vec<u64>);

impl Set {
    fn has(&self, x: usize) -> bool {
        self.0[x / 64] >> (x % 64) & 1 == 1
    }
    fn flip(&mut self, x: usize) {
        self.0[x / 64] ^= 1 << (x % 64);
    }
    fn add(&mut self, y: &Set) {
        self.0.iter_mut().zip(&y.0).for_each(|(a, b)| *a ^= b);
    }
    fn first(&self) -> Option<usize> {
        self.0.iter().position(|&w| w != 0).map(|at| 64 * at + self.0[at].trailing_zeros() as usize)
    }
}

/// What replays at place 0 show, from the circuit alone. A replay flips one gate that place 2 sent, in all kits. In the
/// first layer that reads it, each gate that place 0 sends moves by a sum of its pieces of group 0.
struct Flips {
    p: Program,
    /// The wires of the mask and of E + lo.
    wanted: Vec<usize>,
    /// Each move: the flipped gate and the gate that moves, by number.
    moves: Vec<(usize, usize)>,
    /// For each wanted wire, the moves whose sum is its piece of group 0 and whether all ones are added, if any is.
    sums: Vec<Option<(Set, bool)>>,
}

impl Flips {
    fn new(row: &crate::Row) -> Flips {
        let p = Program::new(row);
        // Variables: the random wires, the gates by wire, and the constant last.
        let (one, words) = (p.fresh + p.ops.len(), (p.fresh + p.ops.len()) / 64 + 1);
        let forms = |group: usize| {
            let mut f: Vec<Set> = Vec::new();
            for (w, op) in p.ops.iter().enumerate() {
                let mut v = Set(vec![0; words]);
                match op {
                    Op::Fresh(x) => v.flip(*x),
                    Op::One if group == 0 => v.flip(one),
                    Op::Only(x, g) if *g == group => v = f[*x].clone(),
                    Op::Sum(x) => x.iter().for_each(|&x| v.add(&f[x])),
                    Op::Dot(_) => v.flip(p.fresh + w),
                    _ => (),
                }
                f.push(v);
            }
            f
        };
        let (led, held) = (forms(0), forms(2));
        // The adder of from and E + lo starts at the first gate on the low bit of the mask, and repeats in five steps.
        let start =
            *p.gates.iter().find(|&&w| matches!(&p.ops[w], Op::Dot(x) if x[0][0] == p.masks[0])).unwrap();
        let number = |j: usize| match (&p.ops[start], &p.ops[start + 5 * j.max(1) - 4]) {
            (Op::Dot(x), _) if j == 0 => x[0][1],
            (_, Op::Sum(x)) => x[1],
            _ => unreachable!(),
        };
        let wanted = Vec::from_iter(p.masks.iter().copied().chain((0..p.masks.len()).map(number)));
        let (mut moves, mut basis) = (Vec::new(), Vec::<(usize, Set, Set)>::new());
        let reduce = |basis: &[(usize, Set, Set)], v: &mut Set, by: &mut Set| {
            basis.iter().for_each(|b| {
                if v.has(b.0) {
                    (v.add(&b.1), by.add(&b.2)).0
                }
            })
        };
        for (g, &wire) in p.gates.iter().enumerate().rev() {
            let reads = |x: usize| held[x].has(p.fresh + wire);
            let read = |t: &usize| p.products(*t).iter().flatten().any(|&x| reads(x));
            let Some(layer) = (0..p.gates.len()).filter(read).map(|t| p.layer[p.gates[t]]).min() else {
                continue;
            };
            for t in (0..p.gates.len()).filter(|&t| p.layer[p.gates[t]] == layer) {
                let (mut v, mut by) = (Set(vec![0; words]), Set(vec![0; 8]));
                for q in p.products(t) {
                    (0..2).filter(|&a| reads(q[a])).for_each(|a| v.add(&led[q[1 - a]]));
                }
                by.flip(moves.len());
                reduce(&basis, &mut v, &mut by);
                if let Some(at) = v.first().filter(|&at| at < one) {
                    basis.push((at, v, by));
                    moves.push((g, t));
                }
            }
        }
        let sum = |&w: &usize| {
            let (mut v, mut by) = (led[w].clone(), Set(vec![0; 8]));
            reduce(&basis, &mut v, &mut by);
            v.first().is_none_or(|at| at == one).then(|| (by, v.has(one)))
        };
        let sums = wanted.iter().map(sum).collect();
        Flips { p, wanted, moves, sums }
    }

    /// The layer of gate t, and its number in the layer.
    fn spot(&self, t: usize) -> (usize, usize) {
        let layer = |t: usize| self.p.layer[self.p.gates[t]];
        (layer(t), (0..t).filter(|&x| layer(x) == layer(t)).count())
    }

    /// The gates that replays must flip.
    fn needed(&self) -> Vec<usize> {
        let used = |m: &usize| self.sums.iter().flatten().any(|s| s.0.has(*m));
        let mut out = Vec::from_iter((0..self.moves.len()).filter(used).map(|m| self.moves[m].0));
        out.dedup();
        out
    }

    /// The pieces of group 0 of the wanted wires, from replays at place 0 on the bytes that each new process takes.
    fn replay(
        &self,
        zero: &Keeper,
        tape: &Tape,
        bytes: &dyn Fn(u64) -> [u8; 96],
        w: usize,
    ) -> Vec<Option<Vec<u8>>> {
        let mut seen = HashMap::new();
        for (start, g) in self.needed().into_iter().enumerate() {
            let bytes = &bytes(start as u64 + 1);
            let until = self.spot(self.moves.iter().find(|m| m.0 == g).unwrap().1).0;
            let (mut run, mut said) = zero.s.toss(&tape.first, bytes).unwrap();
            for round in 0..until + 1 {
                let mut ask = tape.asked[round][0].clone();
                if round < 2 {
                    ask[..said.len()].copy_from_slice(&said);
                }
                if let ((layer, at), true) = (self.spot(g), round == self.spot(g).0 + 1) {
                    debug_assert!(layer < until);
                    ask[w * at..w * (at + 1)].iter_mut().for_each(|b| *b ^= 255);
                }
                let Made::Round(next, x) = run.step(&zero.s, &ask).unwrap() else { unreachable!() };
                (run, said) = (*next, x);
            }
            xor(&mut said, &tape.said[until + 1][0]);
            seen.insert(g, said);
        }
        let piece = |(by, ones): &(Set, bool)| {
            let mut out = vec![if *ones { 255 } else { 0 }; w];
            for &(g, t) in (0..self.moves.len()).filter(|&m| by.has(m)).map(|m| &self.moves[m]) {
                xor(&mut out, &seen[&g][w * self.spot(t).1..][..w]);
            }
            out
        };
        self.sums.iter().map(|s| s.as_ref().map(piece)).collect()
    }

    /// The sum of the cheater's two pieces of each wire, from its streams and the messages on its links.
    fn own(&self, two: &Keeper, pool: &Name, tape: &Tape, w: usize) -> Vec<Vec<u8>> {
        let links = &two.pools[two.pool(pool).unwrap()].links;
        let side = |side: usize| {
            let (group, bits) = (2 - side, links[side].stream(b"pool/bit").stream(self.p.fresh * w));
            let open = |layer: usize| {
                let sent = &tape.said[layer + 1][group];
                let pad = links[side].stream(b"pool/pad").word(layer as u16 + 2).word(group as u16 + 1);
                let mut x = pad.stream(sent.len()).0.to_vec();
                xor(&mut x, sent);
                x
            };
            let (layers, mut gate, mut f) =
                (Vec::from_iter((1..=self.p.layers).map(open)), 0, Vec::<Vec<u8>>::new());
            for op in &self.p.ops {
                let mut v = vec![0; w];
                match op {
                    Op::Fresh(x) => v.copy_from_slice(&bits.0[w * x..w * (x + 1)]),
                    Op::Only(x, g) if *g == group => v = f[*x].clone(),
                    Op::Sum(x) => x.iter().for_each(|&x| xor(&mut v, &f[x])),
                    Op::Dot(_) => {
                        let (layer, at) = self.spot(gate);
                        v.copy_from_slice(&layers[layer - 1][w * at..w * (at + 1)]);
                        gate += 1;
                    }
                    _ => (),
                }
                f.push(v);
            }
            f
        };
        let (mut sum, other) = (side(0), side(1));
        sum.iter_mut().zip(&other).for_each(|(a, b)| xor(a, b));
        sum
    }
}

/// A pool by the circuit, with what the adversary has read of each kit: the mask of group 0 but for its top bit, and
/// E + lo.
struct Read {
    pool: Name,
    kits: Vec<(u8, u8)>,
    next: usize,
}

impl Net {
    /// Place 0 takes the same bytes at each toss. In the replays it takes them again if replays is 0, and new ones if it
    /// is 1. Larger values name a hedge of HEDGES.
    fn read(&mut self, flips: &Flips, label: &str, toss: u64, kits: usize, replays: u64) -> Read {
        let ask = crate::relay::PoolRelay::begin(&self.c.g, self.c.set, kits as u16, kits as u16).unwrap().1;
        let id = label.bytes().fold(0u64, |a, b| (a * 31 + u64::from(b)) % 1000) * 100 + toss;
        let zero = |start: u64| match replays {
            0 | 1 => fresh(label, 0, if start == 0 { 0 } else { replays }),
            2 => hedged(0, id, &ask),
            3 => hedged(0, id + start * 1_000_000, &ask),
            _ => hedged(start, id, &ask),
        };
        let own = [zero(0), fresh(label, 1, toss), fresh(label, 2, toss)];
        let ((pool, tape), w, bits) =
            (self.toss((kits as u16, kits as u16), own), kits / 8, flips.p.masks.len());
        let hidden = flips.replay(&self.ks[0], &tape, &zero, w);
        let own = flips.own(&self.ks[2], &pool, &tape, w);
        let bit = |x: &[u8], n: usize| x[n / 8] >> (n % 8) & 1;
        let read = |j: usize, n: usize| bit(hidden[j].as_ref().unwrap(), n);
        let number = |n: usize| {
            (0..bits).map(|j| (read(bits + j, n) ^ bit(&own[flips.wanted[bits + j]], n)) << j).sum()
        };
        let kit = |n: usize| ((0..bits - 1).map(|j| read(j, n) << j).sum(), number(n));
        Read { pool, kits: (0..kits).map(kit).collect(), next: 0 }
    }

    /// One stage on all places of a list, from a kit on under which place 0 passes if the hidden count is at most 10.
    fn sure(&mut self, r: &mut Read, x: &mut Open) -> Option<(usize, Scored)> {
        let (own, c) = (&self.ks[2], self.pick(x, 0)?.c);
        let (drawn, pool) =
            (&own.lists.last().unwrap().attempts[0].drawn, &own.pools[own.pool(&r.pool).unwrap()]);
        let count = |m: usize| {
            score::count(&own.s.g.scale, &drawn[m].y, &times(65, &c, &pool.shares[m]), &drawn[m].noise)
        };
        let wanted = count(0) + count(1) + 10 + LO as i64;
        let kit = (r.next..r.kits.len() + 1 - x.at.len()).find(|&n| i64::from(r.kits[n].1) >= wanted)?;
        let scored = self.score(x, x.at.len(), kit, None).unwrap();
        r.next = kit + scored.o[0].len();
        Some((kit, scored))
    }
}

/// What one set of processes gives: the released nonces with their counts and with their masked values, the numbers of
/// lists, pools and replays (or refused stages), and for the judge the counts read and those that are true.
#[derive(Default)]
struct Gathered {
    bare: Vec<Shown>,
    masked: Vec<Shown>,
    counts: [usize; 5],
}

/// The count of the group that a process leads (side 0) or holds (side 1), at place k of its last stage.
fn counted(p: &Keeper, side: usize, k: usize) -> i64 {
    let x = p.lists.last().unwrap();
    let (drawn, share) =
        (&x.attempts[x.stage.places[k]].drawn[side], &p.pools[p.pool(&x.pool).unwrap()].shares[side]);
    score::count(&p.s.g.scale, &drawn.y, &times(65, &x.stage.picks[k].c, share), &drawn.noise)
}

/// The true count of group 0 at place k of the stage, as place 1 holds it. This is the judge's value.
fn truth(net: &Net, k: usize) -> i64 {
    counted(&net.ks[1], 1, k)
}

type Seen = HashMap<(Name, u16), [Vec<([u16; 49], f64)>; 2]>;

/// The source of place 0 is stuck. Each list holds one new attempt, which passes, and 63 that stay.
fn repeats(key: &keys::World, flips: &Flips, label: &str, lists: usize, replays: u64) -> Gathered {
    let (mut net, mut out, mut seen) = (Net::new(key), Gathered::default(), Seen::new());
    let (home, mut front, mut r) = (net.toss((64, 64), bytes(label, 0)).0, Vec::new(), None::<Read>);
    let mut kept = net.attempts(&home, 63);
    out.counts[1] = 1;
    while !kept.is_empty() {
        let ends = net.lists >= lists;
        if r.as_ref().is_none_or(|r| r.next + 192 > r.kits.len()) {
            r.iter()
                .for_each(|r| (net.ks.iter_mut().for_each(|k| k.forget(&r.pool)), net.c.forget(&r.pool)).0);
            out.counts[1] += 1;
            out.counts[2] += flips.needed().len();
            r = Some(net.read(flips, label, out.counts[1] as u64, 4096, replays));
            front.clear();
        }
        let r = r.as_mut().unwrap();
        if front.is_empty() && !ends {
            front = net.attempts(&r.pool, 32);
        }
        let at = if ends {
            vec![kept.pop().unwrap()]
        } else {
            front.pop().into_iter().chain(kept.drain(..)).collect()
        };
        let mut x = net.list(&r.pool, at, &net.lists.to_le_bytes()).ok().unwrap();
        let Some((kit, scored)) = net.sure(r, &mut x).filter(|s| s.1.word != 0) else {
            net.close(&x);
            continue;
        };
        let first = scored.word.trailing_zeros() as usize;
        for (k, (place, c)) in net.stage().into_iter().enumerate().skip(first + 1) {
            let count = i64::from(scored.o[0][k].wrapping_sub(r.kits[kit + k].0).wrapping_add(8) % 32) - 8;
            let own = seen.entry((x.at[place].pool, x.at[place].j)).or_default();
            own[0].push((sparse(&c), count as f64));
            own[1].push((sparse(&c), scored.o[0][k].into()));
            out.counts[3] += 1;
            out.counts[4] += usize::from(count == truth(&net, k));
        }
        let place = net.stage()[first].0;
        let z = net.hidden(&mut x, first, &scored);
        if let Some([bare, masked]) = seen.remove(&(x.at[place].pool, x.at[place].j)) {
            out.bare.push(Shown { z, seen: bare });
            out.masked.push(Shown { z, seen: masked });
        }
        kept.extend(x.at.drain(place + 1..));
    }
    out.counts[0] = net.lists;
    out
}

/// Fits the counts of the first parts, and tries the key.
fn fit(key: &keys::World, what: &str, parts: &[Gathered], masked: bool) -> bool {
    let shown = Vec::from_iter(parts.iter().flat_map(|p| if masked { &p.masked } else { &p.bare }));
    let (data, lists) =
        (shown.iter().map(|x| x.seen.len()).sum::<usize>(), parts.iter().map(|p| p.counts[0]).sum::<usize>());
    if shown.is_empty() {
        say!("{what}: {lists} lists, no count of a released nonce");
        return false;
    }
    let found = from_counts(&shown, key.group.row().v as f64);
    let forged = first_part(&key.group, &key.group.images[2], &found)
        .is_some_and(|s| forges_with(&key.process(2), &s));
    let right = right(&found, &key.lacked(2));
    say!(
        "{what}: {lists} lists, {data} values on {} released nonces: {right} of 1536 right, forged: {forged}",
        shown.len()
    );
    forged
}

/// The first steps on one pool: what the replays read, against the kits that the parties keep.
pub fn replays() {
    for (row, other, what) in
        [(7, 0, "row 7"), (10, 0, "row 10"), (7, 1, "control, row 7, new bytes in the replays")]
    {
        let key = generated(Three, row, 3, 3, 0);
        let (flips, mut net) = (Flips::new(key.group.row()), Net::new(&key));
        let (r, bits) = (net.read(&flips, "replays", 0, 256, other), flips.p.masks.len());
        let kit = |p: usize, n: usize| &net.ks[p].pools[0].kits.0[n];
        let masks = (0..256).filter(|&n| r.kits[n].0 == kit(1, n).mask[1] % (1 << (bits - 1))).count();
        let number = |n: usize| (0..3).fold(0, |b, p| b ^ kit(p, n).bits[0]).count_ones() - 1;
        let numbers = (0..256).filter(|&n| u32::from(r.kits[n].1) == number(n)).count();
        let reached = |from: usize| (0..bits).filter(|j| flips.sums[from + j].is_some()).count();
        say!(
            "{what}: {} replays aim at {} of {bits} bits of the hidden mask and {} of E + lo; of 256 kits, {masks} masks \
             and {numbers} numbers are true",
            flips.needed().len(),
            reached(0),
            reached(bits)
        );
        expect(if other == 0 { (masks, numbers) == (256, 256) } else { masks < 24 && numbers < 24 });
    }
}

/// All steps in one run, on row 7.
pub fn repeated_toss() {
    let key = generated(Three, 7, 3, 3, 0);
    let flips = Flips::new(key.group.row());
    let run = |replays| -> Vec<Gathered> {
        (0..12).into_par_iter().map(|i| repeats(&key, &flips, &format!("repeat {i}"), 100, replays)).collect()
    };
    let parts = run(0);
    let sum = |j: usize, n: usize| parts[..n].iter().map(|p| p.counts[j]).sum::<usize>();
    say!("{} counts at dead places, of which {} are true", sum(3, 12), sum(4, 12));
    let what = |n| format!("{} pools, {} replays", sum(1, n), sum(2, n));
    let forged = [3, 6, 9, 12].map(|n| fit(&key, &what(n), &parts[..n], false));
    let control = fit(&key, "control, the values o under their masks", &parts, true);
    let sound = fit(&key, "control, new bytes in the replays", &run(1), false);
    let near = |masked: bool, lacked_by: usize| {
        let shown = Vec::from_iter(parts.iter().flat_map(|p| if masked { &p.masked } else { &p.bare }));
        autocorrelation(&shown, &key.lacked(lacked_by))
    };
    let (bare, masked, other) = (near(false, 2), near(true, 2), near(false, 0));
    say!(
        "100 counts on each of 756 nonces, with no response read: cosine {bare:.2} with the autocorrelation of the \
         piece; controls, under masks: {masked:.2}; another piece: {other:.2}"
    );
    expect(forged[3] && !control && !sound && sum(3, 12) == sum(4, 12));
    expect(bare > 0.8 && masked.abs() < 0.3 && other.abs() < 0.3);
}

/// The coordinator skips to the last kits of a pool, and then names them again behind 20 new ones. Kits are ideal.
fn skips(key: &keys::World, label: &str, pools: usize) -> Gathered {
    let (mut net, mut out) = (Net::new(key), Gathered::default());
    for number in 0..pools {
        let (pool, mut seen) = (net.ideal(key, 4096, &format!("{label}/{number}")), Seen::new());
        let (mut kept, mut front, mut top, mut used) =
            (net.attempts(&pool, 44), net.attempts(&pool, 64), 4096, 0);
        while top - used >= 128 && !kept.is_empty() {
            let new = if top == 4096 { 64 } else { 20 };
            if front.len() < new {
                front.extend(net.attempts(&pool, 64));
            }
            let at = Vec::from_iter(front.drain(..new).chain(kept.drain(..(64 - new).min(44))));
            let mut x = net.list(&pool, at, &net.lists.to_le_bytes()).ok().unwrap();
            let scored = net.score(&mut x, 64, top - new, None);
            out.counts[2] += usize::from(scored.is_none());
            let Some(scored) = scored.filter(|s| s.word != 0) else {
                net.close(&x);
                break;
            };
            for (k, (place, c)) in net.stage().into_iter().enumerate().skip(new) {
                let count = i64::from(scored.o[0][k].wrapping_add(8) % 64) - 8;
                seen.entry((pool, x.at[place].j)).or_default()[0].push((sparse(&c), count as f64));
                out.counts[3] += 1;
                out.counts[4] += usize::from(count == truth(&net, k));
            }
            let first = scored.word.trailing_zeros() as usize;
            let place = net.stage()[first].0;
            net.hidden(&mut x, first, &scored);
            kept.extend(x.at.drain(new..));
            front.splice(..0, x.at.drain(place + 1..));
            (top, used) = (top - new, used + 64);
        }
        // The attempts that stayed are now tested in turn under new kits, and about one in four is released.
        let (other, mut kit) = (net.ideal(key, 512, &format!("{label}/{number}/last")), 0);
        while !kept.is_empty() {
            let (later, msg) = (kept.split_off(kept.len().min(8)), net.lists.to_le_bytes());
            let mut x = net.list(&other, std::mem::replace(&mut kept, later), &msg).ok().unwrap();
            let n = x.at.len();
            let scored = net.score(&mut x, n, kit, None).unwrap();
            kit += n;
            if scored.word == 0 {
                net.close(&x);
                continue;
            }
            let first = scored.word.trailing_zeros() as usize;
            let place = net.stage()[first].0;
            let z = net.hidden(&mut x, first, &scored);
            out.bare.extend(seen.remove(&(pool, x.at[place].j)).map(|[seen, _]| Shown { z, seen }));
            kept.extend(x.at.drain(place + 1..));
        }
        for name in [pool, other] {
            net.ks.iter_mut().for_each(|k| k.forget(&name));
            net.c.forget(&name);
        }
    }
    out.counts[0] = net.lists;
    out
}

/// The whole move, on row 7.
pub fn skipped_kits() {
    let key = generated(Three, 7, 3, 3, 0);
    let parts: Vec<_> = (0..12).into_par_iter().map(|i| skips(&key, &format!("skip {i}"), 8)).collect();
    let sum = |j: usize| parts.iter().map(|p| p.counts[j]).sum::<usize>();
    say!(
        "stages refused: {}; values o at kits named again: {}, of which {} are true counts",
        sum(2),
        sum(3),
        sum(4)
    );
    let forged = [4, 8, 12].map(|n| fit(&key, "kits named again", &parts[..n], false));
    expect(forged == [false; 3] && sum(3) == 0 && sum(2) == 96);
}

/// The hedged bytes of a toss on a source that is stuck at zero, from the number of the process, its count of tosses
/// and the request.
fn hedged(start: u64, n: u64, ask: &[u8]) -> [u8; 96] {
    let mut out = [0; 96];
    let input = [&start.to_le_bytes()[..], &n.to_le_bytes(), ask, &[0; 32]].concat();
    mldsa::keccak::Xof::kmac256(&[7; 32], b"ogive/toss").with(&input).finish_kmac_xof().squeeze(&mut out);
    out
}

/// How place 0 hedges its bytes, by the value of replays.
const HEDGES: [(u64, &str); 3] = [
    (2, "a count in memory alone, each replay in a new process"),
    (3, "control, a stored count of tosses"),
    (4, "control, a stored number of the process and a count in memory"),
];

/// The replays against a hedged source: the masks and numbers of one pool.
pub fn hedged_replays() {
    let found = HEDGES.map(|(mode, what)| {
        let key = generated(Three, 7, 3, 3, 0);
        let (flips, mut net) = (Flips::new(key.group.row()), Net::new(&key));
        let (r, bits) = (net.read(&flips, "hedge", 0, 256, mode), flips.p.masks.len());
        let kit = |p: usize, n: usize| &net.ks[p].pools[0].kits.0[n];
        let masks = (0..256).filter(|&n| r.kits[n].0 == kit(1, n).mask[1] % (1 << (bits - 1))).count();
        let number = |n: usize| (0..3).fold(0, |b, p| b ^ kit(p, n).bits[0]).count_ones() - 1;
        let numbers = (0..256).filter(|&n| u32::from(r.kits[n].1) == number(n)).count();
        say!(
            "{what}: {} processes; of 256 kits, {masks} masks and {numbers} numbers are true",
            flips.needed().len()
        );
        (masks, numbers)
    });
    expect(found[0] == (256, 256) && found[1..].iter().all(|x| x.0 < 32 && x.1 < 32));
}

/// The whole attack of repeated_toss against a hedged source.
pub fn hedged_toss() {
    let key = generated(Three, 7, 3, 3, 0);
    let flips = Flips::new(key.group.row());
    let forged = HEDGES.map(|(mode, what)| {
        let parts: Vec<Gathered> =
            (0..8).into_par_iter().map(|i| repeats(&key, &flips, &format!("hedge {i}"), 100, mode)).collect();
        let pools = parts.iter().map(|p| p.counts[1]).sum::<usize>();
        fit(&key, &format!("{what}, {pools} pools, {} processes", flips.needed().len()), &parts, false)
    });
    expect(forged == [true, false, false]);
}
