//! Moves of a cheater at place 2 beside the coordinator, against three signers on rows 1 and 7. Group 0 is hidden.
//! Each move works with one rule dropped and fails with the rule kept. A copy of a party is a second world on the same
//! requests.
use super::{World, on_both_rows, row};
use crate::frame::{SEAL, f, h};
use crate::halves::{add, sub};
use crate::pack::{Bits, bits_at, join};
use crate::params::{HALF_Z, P, PART};
use crate::stage::{Stage, cancelling, sealing, words};
use crate::switch::{Rule, without};
use crate::wipe::xor;
use crate::{Digest, Form::Three, Keeper, Name, lab, response};
use mldsa::ring;
use std::collections::HashMap;

const G: usize = 64;
const LO: usize = 16;

/// A reply to Score, with each vector at the place of its entries.
pub(super) struct Reply {
    veiled: Vec<usize>,
    veils: Vec<usize>,
    rows: Vec<Vec<u64>>,
    pads: Vec<u64>,
}
fn parse(b: &[u8]) -> Reply {
    let s = (0..65).find(|s| ((G + 1) * s * (s + 1) / 2 + 12 * s).div_ceil(8) == b.len()).unwrap();
    let small = |from: usize| (0..s).map(|k| bits_at(b, 6 * (from + k), 6) as usize).collect();
    let at = |k: usize| 12 * s + (G + 1) * (0..k).map(|j| s - j).sum::<usize>();
    let entry = |k: usize, x: usize| bits_at(b, at(k) + (s - k) * x, s - k) << k;
    let rows = (0..s).map(|k| (0..G).map(|x| entry(k, x)).collect()).collect();
    Reply { veiled: small(0), veils: small(s), rows, pads: (0..s).map(|k| entry(k, G)).collect() }
}
/// The values o of group g, with the veils off.
fn bare(r: &[Reply], g: usize) -> Vec<usize> {
    r[g].veiled.iter().zip(&r[(g + 1) % 3].veils).map(|(x, y)| (x + G - y) % G).collect()
}
fn pack(o: &[usize]) -> Vec<u8> {
    let mut b = Bits::new(6 * o.len());
    o.iter().for_each(|&x| b.put(x as u64, 6));
    b.bytes.0.to_vec()
}
/// The sum of the terms of place k.
fn terms(r: &[Reply], k: usize) -> u64 {
    (0..3).fold(0, |u, i| u ^ r[i].rows[k][bare(r, (i + 1) % 3)[k]] ^ r[i].pads[k])
}
fn word(r: &[Reply]) -> u64 {
    (0..r[0].pads.len()).fold(0, |u, k| u ^ terms(r, k))
}
pub(super) fn world(label: &str) -> World {
    World::new(Three, row(Three), 3, 7, label)
}
/// A List request under the first pool, on attempts named by the number of a pool and an index.
pub(super) fn ask_list(pools: &[Name], approvers: u16, at: &[(u8, u16)], msg: &[u8]) -> Vec<u8> {
    let mut out = [&pools[0][..], &[7, 0], &approvers.to_le_bytes(), &[0, pools.len() as u8 - 1]].concat();
    out.extend(pools[1..].concat());
    out.push(at.len() as u8);
    at.iter().for_each(|x| out.extend([x.0, x.1 as u8, (x.1 >> 8) as u8]));
    [&out[..], &[0], msg].concat()
}
/// Lists at all places, and gives the name and the coin.
pub(super) fn list(w: &mut World, ask: &[u8], msg: &[u8]) -> (Name, Vec<u8>) {
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(ask, 7, b"", msg).unwrap()).collect();
    let mut coin = vec![0; 96];
    for g in 0..3 {
        xor(&mut coin[32 * g..32 * g + 32], &r[g][..32]);
        xor(&mut coin[32 * g..32 * g + 32], &r[(g + 1) % 3][32..]);
    }
    (w.ks[0].lists.last().unwrap().name, coin)
}
/// Lists count new attempts.
pub(super) fn fresh(w: &mut World, count: usize) -> (Name, Vec<u8>) {
    w.stock(count);
    let at: Vec<_> = w.ks[0].free.iter().rev().take(count).rev().map(|x| (0, x.j)).collect();
    list(w, &ask_list(&[w.pool], 7, &at, b"m"), b"m")
}
pub(super) fn ask_score(name: &Name, n: usize, kit: u16, tail: &[u8]) -> Vec<u8> {
    [&name[..], &[n as u8], &kit.to_le_bytes(), tail].concat()
}
pub(super) fn counter(w: &World) -> u16 {
    w.ks.iter().map(|k| k.pools[0].counter).max().unwrap()
}
fn first(w: &mut World, name: &Name, n: usize, kit: u16, coin: &[u8]) -> Vec<Reply> {
    w.ks.iter_mut().map(|k| parse(&k.score(&ask_score(name, n, kit, coin)).unwrap())).collect()
}
fn more(w: &mut World, name: &Name, n: usize, r: &[Reply]) -> Vec<Reply> {
    let kit = counter(w);
    let ask = |i: usize| ask_score(name, n, kit, &pack(&bare(r, (i + 1) % 3)));
    (0..3).map(|i| parse(&w.ks[i].score(&ask(i)).unwrap())).collect()
}
fn release(k: &mut Keeper, name: &Name, at: usize, told: &[usize]) -> Vec<u8> {
    k.release(&[&name[..], &[at as u8 + 1], &pack(told)].concat()).unwrap()
}
fn call(w: &mut World, name: &Name, at: usize, r: &[Reply]) -> Vec<Vec<u8>> {
    (0..3).map(|i| release(&mut w.ks[i], name, at, &bare(r, (i + 1) % 3))).collect()
}
fn stage(k: &Keeper) -> &Stage {
    &k.lists.last().unwrap().stage
}
fn close(w: &mut World, name: &Name) {
    w.ks.iter_mut().for_each(|k| k.close(name));
}
/// The true table of the kit at place k, the true bits of a stage, and the count of a group that a party leads or holds.
fn table(w: &World, k: usize) -> u128 {
    w.ks.iter().fold(0, |b, p| b ^ stage(p).kits.0[k].bits[0])
}
fn at(w: &World, k: usize) -> usize {
    (w.ks.iter().map(|p| usize::from(stage(p).o.0[k][0])).sum::<usize>() + LO) % G
}
fn passes(w: &World) -> Vec<u64> {
    (0..stage(&w.ks[0]).places.len()).map(|k| (table(w, k) >> at(w, k)) as u64 & 1).collect()
}
fn count(p: &Keeper, k: usize, m: usize) -> usize {
    (usize::from(stage(p).o.0[k][m]) + G - usize::from(stage(p).kits.0[k].mask[m])) % G
}
/// Runs a move on fresh lists of n places in one stage, until it gives a verdict.
fn lists(
    label: &str,
    n: usize,
    mut f: impl FnMut(&mut World, &Name, &[Reply], &[u64]) -> Option<bool>,
) -> bool {
    let mut w = world(label);
    for _ in 0..60 {
        let (name, coin) = fresh(&mut w, n);
        let kit = counter(&w);
        let r = first(&mut w, &name, n, kit, &coin);
        let b = passes(&w);
        if let (true, Some(x)) = (b.len() == n, if b.len() == n { f(&mut w, &name, &r, &b) } else { None }) {
            return x;
        }
        close(&mut w, &name);
    }
    panic!("no list fits the move");
}
fn both(rule: Rule, attack: impl Fn() -> bool) {
    on_both_rows(|| {
        assert!(without(rule, &attack), "the move fails with {rule:?} dropped on row {}", row(Three));
        assert!(!attack(), "the move works with {rule:?} kept on row {}", row(Three));
    });
}

/// Whether the word, or the terms of single places, show all bits behind the first pass.
fn later_bits(by_word: bool) -> bool {
    let (mut right, mut total) = (0, 0);
    lists("later", 6, |w, _, r, b| {
        let (c, d) = (&w.ks[2].pools[0].links, &stage(&w.ks[2]).d.0);
        let (two, one) = (cancelling(&c[0], d, 6), cancelling(&c[1], d, 6));
        for j in b.iter().position(|&x| x == 1).map_or(6, |x| x + 1)..6 {
            let guess = if by_word { word(r) } else { terms(r, j) ^ two.0[j] ^ one.0[j] };
            (right, total) = (right + usize::from(guess >> j & 1 == b[j]), total + 1);
        }
        (total >= 24).then_some(right == total)
    })
}
#[test]
fn hiding_bits_and_cancelling_masks_cover_later_places() {
    both(Rule::Hide, || later_bits(true));
    both(Rule::Cancel, || later_bits(false));
}

#[test]
fn pads_hide_the_table_of_a_kit() {
    both(Rule::Rows, || {
        lists("table", 6, |w, _, r, _| {
            let (c, d) = (&w.ks[2].pools[0].links, &*stage(&w.ks[2]).d.0);
            let zero = |m: usize, v| words(c[m].stream(b"zero").part(d), 6 * (G + 1)).0[(G + 1) * 5 + v];
            let (pad, o) = (words(c[1].stream(b"row").part(d), 6 * G), [0, 1, 2].map(|g| bare(r, g)[5]));
            // The cheater tries the view with the pad that it knows, and the view without it.
            let shows = |padded: bool| {
                let mut seen = 0u128;
                for x in 0..G {
                    seen ^= u128::from(r[0].rows[5][x] >> 5 & 1) << ((o[0] + o[2] + x + LO) % G);
                    let one = r[1].rows[5][x] ^ if padded { pad.0[G * 5 + x] } else { 0 };
                    seen ^= u128::from(one >> 5 & 1) << ((o[1] + o[0] + x + LO) % G);
                    seen ^= u128::from((zero(0, x) ^ zero(1, x)) >> 5 & 1) << x;
                }
                seen == table(w, 5) || seen ^ u128::from(u64::MAX) == table(w, 5)
            };
            Some(shows(true) || shows(false))
        })
    });
}

/// The seal of honest place i as the cheater forms it, from the key that the other honest place sent. It is given
/// both labels.
fn formed(w: &World, i: usize, sent: &[u8]) -> Vec<u8> {
    let (c, other) = (&w.ks[2], stage(&w.ks[1 - i]));
    let mut seal = sent[PART..PART + 32].to_vec();
    xor(&mut seal, &c.pools[0].links[1 - i].stream(b"cover").part(&other.d.0[..]).secret::<32>().0[..]);
    xor(&mut seal, &f::<32>(c.s.key(i as u16 + 1), SEAL, i as u32 + 1, &stage(&w.ks[i]).d.0).0[..]);
    seal
}
fn opens(w: &World, sent: &[u8]) -> bool {
    formed(w, 0, sent) == stage(&w.ks[0]).seal.0[..]
}
/// A call of a place with the bit want that is not the first pass.
fn false_call(want: u64) -> bool {
    lists("call", 6, |w, name, r, b| {
        let spot = (0..6).find(|&j| b[j] == want && (want == 0 || b[..j].contains(&1)))?;
        let rel = call(w, name, spot, r);
        Some(opens(w, &rel[1]))
    })
}
#[test]
fn a_false_claim_opens_nothing() {
    both(Rule::Pieces, || false_call(0));
    both(Rule::Earlier, || false_call(1));
    on_both_rows(|| {
        assert!(lists("true", 6, |w, name, r, b| {
            let rel = call(w, name, b.iter().position(|&x| x == 1)?, r);
            Some(opens(w, &rel[1]))
        }))
    });
}
#[test]
fn no_stage_opens_behind_a_pass() {
    both(Rule::Pieces, || {
        let mut w = world("stage");
        loop {
            let ((name, coin), kit) = (fresh(&mut w, 8), counter(&w));
            let r = first(&mut w, &name, 4, kit, &coin);
            if passes(&w).contains(&1) {
                more(&mut w, &name, 4, &r);
                return stage(&w.ks[0]).d.0 == stage(&w.ks[1]).d.0;
            }
            close(&mut w, &name);
        }
    });
}
#[test]
fn a_false_count_opens_nothing() {
    both(Rule::Told, || {
        let mut misses = 0;
        lists("told", 1, |w, name, r, b| {
            let (piece, v) = (stage(&w.ks[2]).kits.0[0].bits[0], at(w, 0));
            let step = (1..G).find(|x| (piece >> ((v + x) % G) ^ piece >> v) & 1 == 1)?;
            release(&mut w.ks[0], name, 0, &[(bare(r, 1)[0] + step) % G]);
            let sent = release(&mut w.ks[1], name, 0, &bare(r, 2));
            let open = b[0] == 0 && opens(w, &sent);
            misses += 1 - b[0];
            (open || misses == 20).then_some(open)
        })
    });
}

/// The digests that honest place i can hold after a claim on its stage, for each guess at the values o and the pieces
/// of the hidden group. Of its state this reads public values and those of the group that it shares with the cheater.
fn guesses(
    p: &Keeper,
    i: usize,
    told: &[usize],
    n: usize,
    claimed: u64,
    os: &[Vec<u8>],
) -> Vec<(Digest, u8, u64)> {
    let (x, s, mut out) = (stage(p), told.len(), Vec::new());
    let (known, lacked) = (2 - i, i + 1);
    for mine in os {
        let mut o = [mine.clone(), Vec::new(), Vec::new()];
        o[known] = (0..s).map(|k| x.o.0[k][1 - i]).collect();
        o[lacked] = told.iter().map(|&t| t as u8).collect();
        let v = |k: usize| (o.iter().map(|y| usize::from(y[k])).sum::<usize>() + LO) % G;
        let piece = (0..n).fold(0u64, |u, k| u | ((x.kits.0[k].bits[1 - i] >> v(k)) as u64 & 1) << k);
        for hidden in 0..1u64 << n {
            let mut pc = [hidden, 0, 0];
            (pc[known], pc[lacked]) = (piece, hidden ^ piece ^ claimed);
            let d = o.iter().fold(h(Three, b"claim").part(&x.d.0[..]), |d, y| d.part(y));
            let d = d.word(n as u16).part(&claimed.to_le_bytes());
            out.push((pc.iter().fold(d, |d, y| d.part(&y.to_le_bytes())).public(), mine[s - 1], hidden));
        }
    }
    out
}
fn label(d: &Digest, k: usize) -> Digest {
    h(Three, b"call").part(d).word(k as u16 + 1).public()
}
/// The keys for the cheater that place i can send at a call of place k, with the guesses behind them.
fn keys_for(w: &World, i: usize, told: &[usize], k: usize, os: &[Vec<u8>]) -> HashMap<Vec<u8>, (u8, u64)> {
    let key = |d: &Digest| f::<32>(w.ks[2].s.key(i as u16 + 1), SEAL, 3, &label(d, k)).0.to_vec();
    guesses(&w.ks[i], i, told, k + 1, 1 << k, os).iter().map(|x| (key(&x.0), (x.1, x.2))).collect()
}
fn all_values(s: usize) -> Vec<Vec<u8>> {
    (0..G.pow(s as u32)).map(|x| (0..s).map(|k| (x / G.pow(k as u32) % G) as u8).collect()).collect()
}
/// Both holders of the hidden group score with one kit on unequal digests: one nonce under two false coins, or two
/// nonces under the true coin. It gives the number of lists, of eight, on which search finds the difference of counts.
fn split(label: &str, kits: bool, search: impl Fn(&mut World, &Name, [usize; 2]) -> Vec<(u8, u8)>) -> usize {
    let (mut w, mut right, mut done) = (world(label), 0, 0);
    while done < 8 {
        let ((name, coin), kit) = (fresh(&mut w, 2), counter(&w));
        for i in 0..2 {
            let mut told = coin.clone();
            told[32 * (i + 1)] ^= u8::from(!kits);
            let (n, kit) = if kits { (2 - i, kit + i as u16) } else { (1, kit) };
            w.ks[i].score(&ask_score(&name, n, kit, &told)).unwrap();
        }
        let s = [0, 1].map(|i| stage(&w.ks[i]).places.len());
        if s == [1 + usize::from(kits), 1] {
            let apart = (count(&w.ks[0], s[0] - 1, 0) + G - count(&w.ks[1], 0, 1)) % G;
            let found = search(&mut w, &name, s);
            right +=
                usize::from(found.iter().any(|x| (usize::from(x.0) + G - usize::from(x.1)) % G == apart));
            done += 1;
        }
        close(&mut w, &name);
    }
    right
}
fn by_keys(w: &mut World, name: &Name, s: [usize; 2]) -> Vec<(u8, u8)> {
    let t = [0, 1].map(|i| keys_for(w, i, &vec![0; s[i]], 0, &all_values(s[i])));
    let sent = [0, 1].map(|i| release(&mut w.ks[i], name, 0, &vec![0; s[i]])[PART + 32..].to_vec());
    let mut found: Vec<_> =
        t[0].get(&sent[0]).zip(t[1].get(&sent[1])).map(|x| (x.0.0, x.1.0)).into_iter().collect();
    for (a, x) in &t[0] {
        let mut y = a.clone();
        sent.iter().for_each(|z| xor(&mut y, z));
        found.extend(t[1].get(&y).map(|z| (x.0, z.0)));
    }
    found
}
#[test]
fn covers_stop_a_search_under_the_cheaters_keys() {
    on_both_rows(|| {
        for kits in [false, true] {
            assert_eq!(without(Rule::Cover, || split("split", kits, by_keys)), 8);
            assert_eq!(split("split", kits, by_keys), 0);
        }
    });
}
#[test]
fn a_label_that_is_sent_shows_counts_and_no_reply_holds_it() {
    for sent in [true, false] {
        let search = |w: &mut World, name: &Name, _| {
            let find = |w: &mut World, i: usize| {
                let t = guesses(&w.ks[i], i, &[0], 1, 1, &all_values(1));
                let reply = release(&mut w.ks[i], name, 0, &[0]);
                let view = if sent { join(&reply, &stage(&w.ks[i]).d.0[..]) } else { reply };
                t.iter().find(|x| view.windows(64).any(|y| y == label(&x.0, 0))).map(|x| x.1)
            };
            find(w, 0).zip(find(w, 1)).into_iter().collect()
        };
        on_both_rows(|| assert_eq!(split("label", false, search), if sent { 8 } else { 0 }));
    }
}

/// Whether the pads of place 0 on the digest d are those of the values o, with or without the spare row that it knows.
fn pads_fit(w: &World, d: &Digest, r: &Reply, k: usize, o: usize) -> bool {
    let (c, s) = (&w.ks[2].pools[0].links[0], r.pads.len());
    let spare = words(c.stream(b"zero").part(d), s * (G + 1)).0[(G + 1) * k + G];
    let x = words(c.stream(b"row").part(d), s * G).0[G * k + o] ^ r.pads[k];
    [x, x ^ spare].iter().any(|x| x >> k << k << (64 - s) == 0)
}
#[test]
fn spare_rows_hide_the_bits_behind_a_pass_after_a_false_claim() {
    both(Rule::Spare, || {
        let mut w = world("dead");
        loop {
            let ((name, coin), kit) = (fresh(&mut w, 16), counter(&w));
            let r = first(&mut w, &name, 4, kit, &coin);
            let (b, kit) = (passes(&w), counter(&w));
            if b.len() == 4 && b[..3].contains(&1) {
                let own = [bare(&r, 0).iter().map(|&x| x as u8).collect()];
                let t = guesses(&w.ks[0], 0, &bare(&r, 1), 4, 0, &own);
                let known =
                    |k: usize| stage(&w.ks[2]).kits.0[k].bits.iter().fold(0, |u, x| u ^ x >> at(&w, k));
                let known: Vec<_> = (0..4).map(|k| known(k) as u64 & 1).collect();
                let u = more(&mut w, &name, 12, &r);
                let hashes: Vec<u8> = stage(&w.ks[0]).picks.iter().flat_map(|p| p.ctilde).collect();
                let next = |d: &Digest| h(Three, b"stage").part(d).word(12).word(kit).part(&hashes).public();
                let fits = |d: Digest| (0..3).all(|k| pads_fit(&w, &d, &u[0], k, bare(&u, 0)[k]));
                let found = t.iter().find(|x| fits(next(&x.0)));
                return found.is_some_and(|x| (0..4).all(|k| (x.2 >> k & 1) ^ known[k] == b[k]));
            }
            close(&mut w, &name);
        }
    });
}
#[test]
fn a_place_whose_bit_has_shown_is_not_freed() {
    both(Rule::Showing, || {
        lists("relist", 6, |w, name, r, b| {
            let pass = b.iter().position(|&x| x == 1).filter(|&k| k > 0)?;
            let (j, rel) = (w.ks[0].lists[0].attempts[pass].j, call(w, name, 0, r));
            let shown = [0, 1].map(|i| join(name, &formed(w, i, &rel[1 - i])));
            (0..2).for_each(|i| w.ks[i].reclaim(&shown[i]).unwrap_or(()));
            Some((0..2).all(|i| w.ks[i].free.iter().any(|x| x.j == j)))
        })
    });
}

/// The seals and the decoded response of a release.
fn unsealed(w: &World, rel: &[Vec<u8>]) -> (Vec<Vec<u8>>, Vec<u32>) {
    let from = |l: usize, i: usize| &rel[l][PART + 32 * (i - usize::from(i > l))..][..32];
    let seal = |i: usize| from((i + 1) % 3, i).iter().zip(from((i + 2) % 3, i)).map(|x| x.0 ^ x.1).collect();
    let seals: Vec<Vec<u8>> = (0..3).map(seal).collect();
    let half =
        |i: usize, p: usize, mask: &[u32]| sub(response::unpacked(&rel[i][..PART]).unwrap()[p], mask[p], P);
    let masks: Vec<_> = (0..3).map(|i| sealing(&stage(&w.ks[i]).pb, i as u16 + 1, &seals[i])).collect();
    let m: Vec<Vec<u32>> = (0..3).map(|i| (0..HALF_Z).map(|p| half(i, p, &masks[i].0)).collect()).collect();
    (seals, (0..2 * HALF_Z).map(|p| add(m[p / HALF_Z][p % HALF_Z], m[2][p % HALF_Z], P)).collect())
}
/// On row 2, where N = 4, the coordinator takes the seals off after a release. The half of place 2 still lies under the
/// common mask, which only a holder of the seed outside the set can form, on the label of this call.
#[test]
fn the_common_mask_covers_a_half_after_a_release() {
    let mut w = World::new(Three, 2, 4, 7, "common");
    loop {
        let ((name, coin), kit) = (fresh(&mut w, 8), counter(&w));
        let r = first(&mut w, &name, 8, kit, &coin);
        if word(&r) != 0 {
            let k = word(&r).trailing_zeros() as usize;
            let (c, j) = (stage(&w.ks[2]).picks[k].c, stage(&w.ks[2]).places[k]);
            let rel = call(&mut w, &name, k, &r);
            let (p, seal) = (&w.ks[2], unsealed(&w, &rel).0.remove(2));
            let z = |m: usize| {
                let share = rime::parts::times(65, &c, &p.pools[0].shares[m]);
                response::respond(&p.lists[0].attempts[j].drawn[m].y, &share, response::THIRD)
            };
            let (sent, mask) =
                (response::unpacked(&rel[2][..PART]).unwrap(), sealing(&stage(p).pb, 3, &seal));
            let (led, held) = (z(0), z(1));
            let left = |q: usize| sub(add(held.0[q], led.0[q + HALF_Z], P), sub(sent[q], mask.0[q], P), P);
            let left: Vec<u32> = (0..HALF_Z).map(left).collect();
            let key: [u8; 32] = h(Three, b"common").part(&p.pools[0].pid).part(&p.s.seeds.0[64..]).public();
            return assert!(left == *response::mask(h(Three, b"blind").part(&key).part(&stage(p).d.0[..])).0);
        }
        close(&mut w, &name);
    }
}
/// Whether two responses on one nonce give the first part of the key.
fn solves(w: &World, one: &([i32; 256], Vec<u32>), two: &([i32; 256], Vec<u32>)) -> bool {
    let mut c = ring::lifted(&std::array::from_fn(|i| one.0[i] - two.0[i]));
    ring::ntt(&mut c);
    let inverse = |x| {
        (0..23).rev().fold(1, |y, b| ring::mul(ring::mul(y, y), [1, x][(mldsa::Q as usize - 2) >> b & 1]))
    };
    (0..5).all(|l| {
        let apart = |i| (sub(one.1[256 * l + i], two.1[256 * l + i], P) + P / 2) % P;
        let mut z = ring::lifted(&std::array::from_fn(|i| apart(i) as i32 - (P / 2) as i32));
        ring::ntt(&mut z);
        let mut s = ring::product(&z, &c.map(inverse));
        ring::intt(&mut s);
        let (held, lacked) = (&w.ks[0].s.pieces, &w.ks[1].s.pieces[0]);
        ring::centred(&s)
            == std::array::from_fn(|i| held[0].one()[l][i] + held[1].one()[l][i] + lacked.one()[l][i])
    })
}
/// An answered attempt is listed again, if it is free. With again, a second Take hands out the block once more.
fn twice(again: bool) -> bool {
    let (mut w, mut twin, mut seen) = (world("free"), world("free"), HashMap::new());
    for t in 0..200u8 {
        if w.ks[0].free() == 0 {
            let take = w.stock(1);
            twin.stock(1);
            assert!(w.ks.iter_mut().all(|k| k.take(&take).is_err() && k.free() == 1));
        }
        let j = w.ks[0].free[0].j;
        let ask = ask_list(&[w.pool], 7, &[(0, j)], &[t]);
        let (name, coin) = list(&mut w, &ask, &[t]);
        let kit = counter(&w);
        let r = first(&mut w, &name, 1, kit, &coin);
        if word(&r) == 1 {
            let (c, rel) = (stage(&w.ks[0]).picks[0].c, call(&mut w, &name, 0, &r));
            let (seals, z) = unsealed(&w, &rel);
            (0..3).for_each(|i| w.ks[i].reclaim(&join(&name, &seals[i])).unwrap());
            if let Some(old) = seen.insert(j, (c, z.clone())) {
                return solves(&w, &old, &(c, z));
            }
            for (k, x) in w.ks.iter_mut().zip(&mut twin.ks).filter(|_| again) {
                k.free.extend(x.free.pop().filter(|x| x.j == j));
            }
        }
        close(&mut w, &name);
    }
    false
}
#[test]
fn a_nonce_answers_once() {
    both(Rule::Mark, || twice(false));
    on_both_rows(|| assert!(twice(true)));
}

/// The mask under which the value o of the hidden group showed at the first place.
fn mask_of(w: &World, r: &[Reply]) -> Option<usize> {
    Some((*bare(r, 0).first()? + G - count(&w.ks[0], 0, 0)) % G)
}
#[test]
fn a_kit_serves_once() {
    both(Rule::Counter, || {
        let (mut w, mut masks) = (world("kit"), Vec::new());
        for _ in 0..8 {
            let (name, coin) = fresh(&mut w, 1);
            let r: Vec<_> =
                w.ks.iter_mut().filter_map(|k| k.score(&ask_score(&name, 1, 0, &coin)).ok()).collect();
            if r.len() == 3 {
                masks.extend(mask_of(&w, &r.iter().map(|x| parse(x)).collect::<Vec<_>>()));
            }
            close(&mut w, &name);
        }
        masks.len() > 4 && masks.iter().all(|&x| x == masks[0])
    });
}
#[test]
fn a_skip_moves_the_counter_past_the_kits_in_use() {
    let mut w = world("skip");
    for (kit, fine) in [(64, true), (64, false), (65, false), (63, false), (0, false), (66, true)] {
        let (name, coin) = fresh(&mut w, 2);
        assert_eq!(w.ks[0].score(&ask_score(&name, 2, kit, &coin)).is_ok(), fine);
        close(&mut w, &name);
    }
}
/// Keeps a second pool at all places and at the coordinator.
pub(super) fn second_pool(w: &mut World, label: &str) -> Name {
    let (_, signers) = lab::deal(&lab::description(Three, row(Three), 3, 3, 0), label);
    let (pools, seen) = lab::ideal(&signers, 7, 4096, 4096, "second");
    w.ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
    w.c.keep(seen).unwrap()
}
#[test]
fn kits_and_counter_come_from_one_pool() {
    on_both_rows(kits_of_two_pools);
}
fn kits_of_two_pools() {
    for home in [true, false] {
        let mut w = world("kits");
        let (one, two, mut equal) = (w.pool, second_pool(&mut w, "kits"), 0);
        for k in w.ks.iter_mut().filter(|_| home) {
            for m in 0..16 {
                let x = &k.pools[0].kits.0[m];
                k.pools[1].kits.0[m] = crate::pool::Kit { mask: x.mask, bits: x.bits };
            }
        }
        w.stock(32);
        for t in 0..16 {
            let masks = [[one, one], [two, one]].map(|pools| {
                let j = w.ks[0].free[0].j;
                let (name, coin) = list(&mut w, &ask_list(&pools, 7, &[(1, j)], b"m"), b"m");
                let r = first(&mut w, &name, 1, t, &coin);
                let mask = mask_of(&w, &r);
                close(&mut w, &name);
                mask
            });
            equal += usize::from(masks[0] == masks[1] || masks.contains(&None));
        }
        assert!(if home { equal == 16 } else { equal < 4 });
    }
}
#[test]
fn the_coin_needs_both_holders() {
    both(Rule::Halves, || {
        let mut w = world("coin");
        w.stock(1);
        let ask = ask_list(&[w.pool], 7, &[(0, 0)], b"m");
        let [a, c] = [0, 2].map(|i| w.ks[i].approve(&ask, 7, b"", b"m").unwrap());
        let mut coin = [&a[..32], &[0; 32], &c[..32]].concat();
        if crate::switch::kept(Rule::Halves) {
            xor(&mut coin[64..], &a[32..]);
        }
        let name = w.ks[0].lists[0].name;
        w.ks[0].score(&ask_score(&name, 1, 0, &coin)).is_ok()
    });
}
/// The cheater makes up the digest and the seed of place 1, so that place 0 alone opens this content. This says whether
/// place 0 takes the block, and whether it scores.
fn alone() -> [bool; 2] {
    let mut w = world("alone");
    let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
    let r = w.each(&vec![ask.clone(); 3], Keeper::commit);
    let (mut open, pid) = (b.committed(&w.c, &r).unwrap().1.remove(0), w.ks[2].pools[0].pid);
    for l in 2..4 {
        let cm = crate::block::commitment(w.c.group(), &pid, 0, 1, l, &[l as u8; 48]).0;
        open[19 + 64 * (usize::from(l) - 1)..][..64].copy_from_slice(&cm);
    }
    w.ks[0].open(&open).unwrap();
    if w.ks[0].take(&[&ask[..], &[0; 48], &[2; 48], &[3; 48]].concat()).is_err() {
        return [false; 2];
    }
    let ask = ask_list(&[w.pool], 7, &[(0, 0)], b"m");
    assert!(w.ks[1].approve(&ask, 7, b"", b"m").is_err());
    let (sent, x) = (w.ks[0].approve(&ask, 7, b"", b"m").unwrap(), &w.ks[0].lists[0]);
    let own = crate::list::half(&w.ks[2].pools[0].links[0], &x.d1, 3);
    let (mut coin, name) = ([&sent[..32], &[0; 32], &own.0[..]].concat(), x.name);
    if crate::switch::kept(Rule::Halves) {
        xor(&mut coin[64..], &sent[32..]);
    }
    [true, w.ks[0].score(&ask_score(&name, 1, 0, &coin)).is_ok()]
}
#[test]
fn a_content_that_one_party_opened_needs_the_own_seed_and_then_the_coin() {
    both(Rule::OwnSeed, || alone()[0]);
    on_both_rows(|| assert!(!without(Rule::OwnSeed, alone)[1]));
    without(Rule::Halves, || both(Rule::OwnSeed, || alone()[1]));
}
#[test]
fn a_copy_that_answers_a_false_call_shows_no_bit() {
    both(Rule::Cover, || {
        let (mut w, mut twin) = (world("copy"), world("copy"));
        loop {
            let ((name, coin), kit) = (fresh(&mut w, 6), counter(&w));
            fresh(&mut twin, 6);
            let (r, _, b) =
                (first(&mut w, &name, 6, kit, &coin), first(&mut twin, &name, 6, kit, &coin), passes(&w));
            if b.len() == 6 && b[..5].contains(&1) {
                let t = keys_for(&w, 0, &bare(&r, 1), 5, &[bare(&r, 0).iter().map(|&x| x as u8).collect()]);
                let known =
                    |k: usize| stage(&w.ks[2]).kits.0[k].bits.iter().fold(0, |u, x| u ^ x >> at(&w, k));
                let known: Vec<_> = (0..6).map(|k| known(k) as u64 & 1).collect();
                let seen = t.get(&release(&mut twin.ks[0], &name, 5, &bare(&r, 1))[PART + 32..]).copied();
                let (last, rel) = (
                    w.ks[0].lists[0].attempts[5].j,
                    call(&mut w, &name, word(&r).trailing_zeros() as usize, &r),
                );
                let seals = unsealed(&w, &rel).0;
                (0..3).for_each(|i| w.ks[i].reclaim(&join(&name, &seals[i])).unwrap());
                assert!(w.ks.iter().all(|k| k.free.iter().any(|x| x.j == last)));
                return seen.is_some_and(|x| (0..6).all(|k| (x.1 >> k & 1) ^ known[k] == b[k]));
            }
            close(&mut w, &name);
            close(&mut twin, &name);
        }
    });
}
#[test]
fn a_copied_leader_shows_no_second_count() {
    let attack = || {
        let (mut w, mut twin) = (world("leader"), world("leader"));
        let (name, mut coin) = fresh(&mut w, 12);
        fresh(&mut twin, 12);
        let r = first(&mut w, &name, 12, 0, &coin);
        coin[32] ^= 1;
        let other = parse(&twin.ks[0].score(&ask_score(&name, 12, 0, &coin)).unwrap());
        let (x, y) = (stage(&w.ks[0]), stage(&twin.ks[0]));
        assert!(x.places[..3] == y.places[..3] && x.picks[0].ctilde != y.picks[0].ctilde);
        (0..3).all(|k| {
            let o = (bare(&r, 0)[k] + G - count(&w.ks[0], k, 0) + count(&twin.ks[0], k, 0)) % G;
            o == (other.veiled[k] + G - r[1].veils[k]) % G || pads_fit(&w, &y.d.0, &other, k, o)
        })
    };
    both(Rule::Veil, attack);
    both(Rule::Spare, attack);
}
