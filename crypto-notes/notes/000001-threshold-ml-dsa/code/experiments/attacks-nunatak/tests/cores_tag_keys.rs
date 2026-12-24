//! Nunatak on cores: plays that show the lasting tag keys of an honest signer, and what these keys then let pass.
#![cfg(feature = "cores")]
use attacks_nunatak::cores::{
    Holders, Rounds, SetUp, on, packed, residues, set, slots, solve, sum, tags, xor, zeros,
};
use attacks_nunatak::ring::{centred, plus, polys, scaled, times};
use attacks_nunatak::{linear, report};
use harness::seed::fixed;
use mldsa::{Q, Xof, ring};
use nunatak_cores::batch::{Batch, Watch};
use nunatak_cores::items::{Name, Order, Seen, held};
use nunatak_cores::key::Share;
use nunatak_cores::layout::Layout;
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::view::{Limits, View};
use nunatak_cores::{Abort, Approval, Party, values};
use seed_engine::fq::{self, F};
use seed_engine::k::{self, K};
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, members};
use seed_engine::run::Run;
use seed_engine::setup::{self, Setup};
use seed_engine::{hash, rule, wire};

/// The two tag keys of a signer.
type TagKeys = (Vec<F>, Vec<K>);

/// A false top.
const FALSE: Option<&[u8]> = Some(&[7; 768]);

/// Rows of equations on tag keys.
type Rows = (Vec<Vec<F>>, Vec<Vec<K>>);

/// The solution over GF(2^256) of rows of n coefficients and a right side.
fn solve_bits(mut m: Vec<Vec<K>>, n: usize) -> Option<Vec<K>> {
    for col in 0..n {
        let pivot = (col..m.len()).find(|&r| m[r][col] != K::ZERO)?;
        m.swap(col, pivot);
        let by = m[col][col].inverse();
        let top: Vec<K> = m[col].iter().map(|x| x.times(&by)).collect();
        for row in &mut m {
            let by = row[col];
            row.iter_mut().zip(&top).for_each(|(x, y)| *x = x.plus(&y.times(&by)));
        }
        m[col] = top;
    }
    Some((0..n).map(|r| m[r][n]).collect())
}

/// A top of 768 bytes as elements, slot by slot.
fn elements(p: &Profile, top: &[u8]) -> Vec<K> {
    let words: Vec<u64> = top.chunks(8).map(|b| u64::from_le_bytes(b.try_into().unwrap())).collect();
    let of_slot = |s: usize| {
        let runs = p.runs(p.block(), s);
        let (count, blocks) = (values::count(&runs), 4 * p.stages);
        let mut part = vec![0; 4 * (blocks * count).div_ceil(256)];
        (0..blocks).for_each(|b| values::gather_bits(&mut part, b * count, &words, b * p.block(), 1, &runs));
        part.chunks(4).map(|x| K(x.try_into().unwrap())).collect::<Vec<K>>()
    };
    (0..p.slots).flat_map(of_slot).collect()
}

fn right<T: PartialEq>(got: &[T], truth: &[T]) -> String {
    format!("{} of {}", got.iter().zip(truth).filter(|(a, b)| a == b).count(), truth.len())
}

/// The coordinator leads the signers on the true top or a given one and on made-up blocks, and replies with a made-up
/// nonce. It moves the sums toward each signer by the tags of these changes, under the keys that it has for this
/// signer. It gives the view, the messages up to the nonce and the releases.
fn forced(
    w: &Holders,
    who: &mut [Party],
    (seen, k, top): (&Seen, usize, Option<&[u8]>),
    keys: &[Option<&TagKeys>],
) -> Result<(View, Rounds, Vec<Vec<u8>>), Abort> {
    let (stages, n) = (w.p.stages, w.p.block());
    let (view, steps) = w.lead(who, seen, k, b"approved", top)?;
    let (sent, told) = (&steps[stages + 1], vec![Q / 2; 1280]);
    let low: Vec<u32> = (0..stages).flat_map(|s| sum(&steps[s + 1], n)).collect();
    let told_low: Vec<u32> = (0..stages).flat_map(|s| residues(&w.made_up(&view, s), n)).collect();
    let (truth, lie) = (slots(&sum(sent, 1280), &low), slots(&told, &told_low));
    let (truth_bits, lie_bits) = (elements(&w.p, &xor(&steps[0])), elements(&w.p, &view.top));
    let a = Approval::new(&w.group, b"", b"approved").unwrap();
    let release = |(i, x): (usize, &mut Party)| {
        let sums = tags(sent, i);
        let (mut first, mut second) = (wire::take_f(&sums[..32]).unwrap(), K::decode(&sums[32..]));
        if let Some((key, bit_key)) = keys[i] {
            first = first.plus(&F::dot(key, &lie)).minus(&F::dot(key, &truth));
            second = second.plus(&K::dot(bit_key, &lie_bits)).plus(&K::dot(bit_key, &truth_bits));
        }
        let mut reply = packed(&told);
        wire::put_f(&mut reply, &first);
        second.encode(&mut reply);
        x.sign(&a, &on(seen, k, &reply))
    };
    let released = who.iter_mut().enumerate().map(release).collect::<Result<_, _>>()?;
    Ok((view, steps, released))
}

/// Four holders with f = 1. A later list has a stranger at number v, which is 1 or 2, another honest machine at number
/// 3, and the other holders under their own keys. Each sum that the stranger tests is linear in a tag key of the true
/// holder v and in further vectors. It gives the rows over both fields.
fn foreign_line(w: &Holders, up: &SetUp, v: usize) -> Result<Rows, String> {
    let mut seeds = up.seeds.clone();
    (seeds[v], seeds[3]) = (fixed("stranger", v as u64), fixed("another machine", v as u64));
    let kems: Vec<_> = seeds.iter().map(setup::kem_key).collect();
    Setup::new(&w.terms, 0, &kems, &seeds[0], &[1; 64]).map_err(|why| format!("set-up refused ({why:?})"))?;
    let keys = SetUp::among(&w.p, seeds, Some(w.terms.holders), &format!("later {v}")).unwrap().keys;
    let share = |j: usize| if j == v || j == 3 { zeros(&w.shares[0], &keys[j]) } else { w.share(j) };
    let next = Holders::of(&(0..4).map(share).collect::<Vec<Share>>(), &keys);
    let (e, other, mut layer) = (w.p.small(), 3 - v, [0; 32]);
    keys[v].pair(other, "nunatak-cores/layer", &[&w.group.encode()], &mut layer);
    let message = hash::digest("nunatak-cores/message", &[&[0, 0], b"approved"]);
    let batch = |b: usize| {
        let (r, mut parties) = next.batch(64, &format!("later {v} {b}")).unwrap();
        let one = |k: usize| {
            let a = parties[v].attempt(&r.seen.digest, k)?;
            let own_term = a.zeta[v - 1].scale(fq::lagrange(0b110, v)).plus(&a.shown.0);
            let own_bit_term = a.bit_zeta[v - 1].times(&K::embed(e, e.lagrange(0b110, v))).plus(&a.shown.1);
            let own_bits: Vec<K> =
                (0..24).map(|i| k::pack(&K::powers(e), e.m, &a.w[i / 6], 24, 4 * (i % 6))).collect();
            let own =
                |part| &parties[v].item(&Name { batch: r.seen.digest, index: 2 * k + part }).unwrap().points;
            let own = slots(own(0), own(1));
            let (view, steps) = next.lead(&mut parties[1..], &r.seen, k, b"approved", None).unwrap();
            let mut d = hash::digest("nunatak-cores/view", &[&r.seen.digest, &[k as u8], &message]);
            for reply in [view.top.clone(), next.made_up(&view, 0)] {
                d = hash::digest("nunatak-cores/reply", &[&d, &reply]);
            }
            let mut pads = hash::prf(&layer, "nunatak-cores/tag", &[&w.group.kid, &d, &[v as u8, 1, 2]]);
            let (_, pad) = (F::draw(&mut pads), K::draw(&mut pads));
            let tested = next.toward(v, &r.seen, k, b"approved", &view, &steps).plus(&own_term);
            let tested_bits = K::decode(&tags(&steps[2], v - 1)[32..]).plus(&pad).plus(&own_bit_term);
            let (opened, mut c) = (slots(&sum(&steps[2], 1280), &sum(&steps[1], 1536)), view.c);
            ring::ntt(&mut c);
            let row = [opened, own, c.map(F::embed).to_vec(), vec![tested]].concat();
            Some((row, [elements(&w.p, &view.top), own_bits, vec![tested_bits]].concat()))
        };
        (0..64).filter_map(one).collect::<Vec<_>>()
    };
    Ok(linear::each(13, batch).concat().into_iter().unzip())
}

/// Both tag keys of holder v, from as many attempts as there are unknowns, and how much of them is right.
fn shown(w: &Holders, up: &SetUp, v: usize) -> Result<(TagKeys, String), String> {
    let (rows, bit_rows) = foreign_line(w, up, v)?;
    let (key, bit_key) =
        (solve(rows[..768].to_vec(), 768).unwrap(), solve_bits(bit_rows[..48].to_vec(), 48).unwrap());
    let share = w.share(v);
    let (first, second) = (right(&key, share.opened().2[2]), right(&bit_key, share.opened().3[1]));
    let outcome = format!("{first} elements of K from 768 attempts, {second} of K' from 48");
    Ok(((key[..256].to_vec(), bit_key[..24].to_vec()), outcome))
}

fn four() -> (Holders, SetUp) {
    let p = Profile::row(Form::Coarse, 1, 4, 1).unwrap();
    (Holders::generated(&p, "true"), SetUp::new(&p, "true"))
}

/// The request for a batch of new items among these preparers, with the bytes of their salts.
fn request(w: &Holders, order: &Order, preparers: &[usize], label: &str) -> (Request, Vec<[u8; 64]>) {
    let bytes: Vec<[u8; 64]> = preparers.iter().map(|&j| fixed(label, j as u64)).collect();
    let salt = |(&j, b)| Salt::draw(&w.key(j), &w.group.kid, b).bytes();
    let (kid, setup, salts) = (w.group.kid, w.key(0).name, preparers.iter().zip(&bytes).map(salt).collect());
    (Request { kid, setup, preparers: set(preparers), outsiders: 0, body: order.encode(), salts }, bytes)
}

/// The 48 bytes for masks of the holder that has these bytes for its salt.
fn masks(salt: &[u8; 64]) -> [u8; 48] {
    hash::digest("masks", &[salt])[..48].try_into().unwrap()
}

/// A batch of 64 attempts on the true set-up among holders 0, 1 and 3, where 1 and the cheater 3 sign. It gives the
/// signers, what the coordinator keeps, and the summand of the nonces that the signers know.
fn beside_a_cheater(w: &Holders, label: &str) -> (Vec<Party>, Seen, Vec<u32>) {
    let order = Order { signers: 0b1010, approvers: 0, attempts: vec![vec![None; 2]; 64] };
    let (request, bytes) = request(w, &order, &[0, 1, 3], label);
    let mut parties: Vec<Party> = [0, 1, 3].iter().map(|&j| w.party(j).unwrap()).collect();
    let mut watch = Watch::new(&w.group, &w.terms, &request, &order, &[], &[]).unwrap();
    let join =
        |(x, b): (&mut Party, &[u8; 64])| x.salt(b, &[]).and_then(|_| x.join(&masks(b), &request.encode()));
    let mut now: Vec<_> = parties.iter_mut().zip(&bytes).map(|x| join(x).unwrap()).collect();
    let (share, keys, mut known) = (w.share(3), w.key(3), Vec::new());
    let salt = Salt::draw(&keys, &w.group.kid, &bytes[2]);
    let mut own = Batch::start(&share, &keys, salt, &request, &order, &[], &[], &[0; 48]).unwrap().0;
    loop {
        let r = watch.round(&now).unwrap();
        if known.is_empty() {
            let mut look = |_, l: &Layout, run: &mut Run| {
                known = run.known_residues(l.slots[0].nonces.as_ref().unwrap().xi[1]).to_vec()
            };
            own.step_with(&share, &keys, &r[2], &mut look).unwrap();
        }
        if let Some(seen) = watch.seen(&w.group) {
            parties.iter_mut().zip(&r).for_each(|(x, r)| x.verdict(r).unwrap());
            parties[2].leave_out(nunatak_cores::rule::TAGS);
            return (parties.split_off(1), seen, known);
        }
        now = parties.iter_mut().zip(&r).map(|(x, r)| x.step(r).unwrap()).collect();
    }
}

/// Counts for one batch, where each attempt ends in a release on the true top: attempts, those whose true nonce fails
/// its test, bounds on c s1, and false bounds. The lift of the nonce lies in a range of length q, which starts within
/// 1 of the gap between the known summand and its index. A release shows the dithers, so the lift of psi modulo 8q. At
/// a place near an end of the range this bounds c s1.
fn bounds(w: &Holders, keys: &TagKeys, s1: &[u32], label: &str) -> [usize; 4] {
    let (mut signers, seen, known) = beside_a_cheater(w, label);
    let (bits, b, q, mut out) = (w.p.release_bits().unwrap(), w.p.nonce_digits, f64::from(Q), [0; 4]);
    for k in (0..64).filter(|&k| !seen.attempts[k].0) {
        let (mut view, steps, released) =
            forced(w, &mut signers, (&seen, k, None), &[Some(keys), None]).unwrap();
        let (psi, g) = (sum(&steps[2], 1280), &seen.g.iter().find(|x| x.0 == 2 * k).unwrap().1);
        let fails = !view.take(&Limits::new(&w.group), 2, &packed(&psi)).unwrap();
        let parts: Vec<_> = released.iter().map(|m| wire::take_values(m, 1280, bits).unwrap()).collect();
        let product = centred(&times(&view.c, s1));
        (out[0], out[1]) = (out[0] + 1, out[1] + usize::from(fails));
        for l in 0..1280 {
            let x = known[1280 * k + l];
            let start = f64::from(x) - f64::from(values::preimage(x) >> (23 - b)) * q / f64::from(1 << b);
            let arc = (parts[0][l] + parts[1][l] + 16 - u32::from(g[l]) - psi[l] % 8) % 8;
            let lift = f64::from(psi[l]) + q * f64::from(if arc > 4 { arc as i32 - 8 } else { arc as i32 });
            let high = lift > q / 2.0;
            let edge = (lift - start - if high { q } else { 0.0 }) / 8.0;
            if edge.abs() < 45.0 {
                let c_s1 = f64::from(product[l]);
                out[2] += 1;
                out[3] += usize::from(if high { c_s1 < edge - 0.2 } else { c_s1 > edge + 0.2 });
            }
        }
    }
    out
}

/// Holder 3 cheats on the true list, and its number holds another honest machine on the later list.
#[test]
fn a_foreign_line_and_then_false_values_beside_a_cheater() {
    let (w, up) = four();
    let (keys, outcome) = match shown(&w, &up, 1) {
        Ok(shown) => shown,
        Err(why) => return report("a foreign line, then a cheater", &why, "set-up refused (Order)"),
    };
    report("a stranger at number 1", &outcome, "");
    let end = |keys: &TagKeys, top| {
        let (mut signers, seen, _) = beside_a_cheater(&w, "control");
        let end = forced(&w, &mut signers, (&seen, 0, top), &[Some(keys), None]);
        end.map_or_else(|why| format!("refused ({why:?})"), |_| "released".into())
    };
    let (first, second) = ((keys.0.clone(), vec![K::ZERO; 24]), (vec![F::ZERO; 256], keys.1.clone()));
    let [a, b, c, d] = [end(&first, None), end(&second, None), end(&keys, FALSE), end(&first, FALSE)];
    let outcome =
        format!("with K {a}, without K {b}; on a false top too, with K and K' {c}, with K alone {d}");
    report("false blocks and a false nonce", &outcome, "");
    // The judge reads s1.
    let point = |j: usize| scaled(w.share(j).opened().0.as_flattened(), fq::lagrange(0b11, j));
    let mut s1 = polys(&plus(&point(0), &point(1)));
    s1.iter_mut().for_each(ring::intt);
    let all = linear::each(48, |b| bounds(&w, &first, s1.as_flattened(), &format!("true {b}")));
    for batches in [0..16, 16..48] {
        let count = |i: usize| all[batches.clone()].iter().map(|x| x[i]).sum::<usize>();
        // The window of 90 values of c s1 is 720 residues wide.
        let expected = (count(0) as f64 * 1280.0 * 720.0 / f64::from(Q)).round();
        let outcome = format!(
            "{} releases, {} of them on a nonce that fails; {} bounds on c s1 (expected {expected}), {} false",
            count(0),
            count(1),
            count(2),
            count(3)
        );
        report(&format!("with K alone, {} batches of 64", batches.len()), &outcome, "");
    }
}

/// Nobody on the true list cheats. Two later lists show the keys of both signers.
#[test]
fn two_foreign_lines_and_then_false_values() {
    let (w, up) = four();
    let (one, two) = match (shown(&w, &up, 1), shown(&w, &up, 2)) {
        (Ok(one), Ok(two)) => (one, two),
        (why, _) => return report("two foreign lines", &why.unwrap_err(), "set-up refused (Order)"),
    };
    report("two lists, with a stranger at numbers 1 and 2", &format!("{}; {}", one.1, two.1), "");
    let (r, mut parties) = w.batch(64, "true").unwrap();
    let live: Vec<usize> = (0..64).filter(|&k| !r.seen.attempts[k].0).collect();
    let mut run = |k, keys: [_; 2]| forced(&w, &mut parties[1..], (&r.seen, k, FALSE), &keys);
    let releases = live[1..].iter().filter(|&&k| run(k, [Some(&one.0), Some(&two.0)]).is_ok()).count();
    let alone = run(live[0], [Some(&one.0), None]).err().unwrap();
    let outcome = format!(
        "{releases} releases in {} attempts; with one signer's keys refused ({alone:?})",
        live.len() - 1
    );
    report("false values at both signers", &outcome, "");
}

/// A recorded batch on slots among seven holders, where 4 to 6 sign.
struct OnSlots<'a> {
    w: &'a Holders,
    order: Order,
    request: Request,
    bytes: Vec<[u8; 64]>,
    layout: Layout,
    plan: Plan,
    without: u64,
    sent: Rounds,
    replies: Rounds,
}

impl OnSlots<'_> {
    fn new<'a>(w: &'a Holders, attempts: usize, without: u64, label: &str) -> OnSlots<'a> {
        let order = Order { signers: 0b1110000, approvers: 0, attempts: vec![vec![None; 4]; attempts] };
        let (request, bytes) = request(w, &order, &members(0b1111111), label);
        let (layout, plan) = Layout::new(&w.p, &w.terms, 0b1111111, &order).unwrap();
        let mut watch = Watch::new(&w.group, &w.terms, &request, &order, &[], &[]).unwrap();
        let mut r =
            OnSlots { w, order, request, bytes, layout, plan, without, sent: vec![], replies: vec![] };
        let (mut live, mut now): (Vec<Batch>, Vec<Vec<u8>>) = (0..7).map(|j| r.start(j)).unzip();
        while r.sent.len() <= r.plan.rounds() {
            let replies = watch.round(&now).unwrap();
            r.sent.push(now);
            now = (0..7).map(|j| live[j].step(&w.share(j), &w.key(j), &replies[j]).unwrap()).collect();
            r.replies.push(replies);
        }
        r
    }

    fn start(&self, j: usize) -> (Batch, Vec<u8>) {
        let (share, keys) = (self.w.share(j), self.w.key(j));
        let salt = Salt::draw(&keys, &self.w.group.kid, &self.bytes[j]);
        let own = masks(&self.bytes[j]);
        Batch::start_without(&share, &keys, salt, &self.request, &self.order, &[], &own, self.without)
            .unwrap()
    }

    /// The recorded reply of a round to j. If number is above 0, it is changed at the kept places of carry and top.
    fn reply(&self, j: usize, round: usize, number: u64) -> Vec<u8> {
        let (plan, mut reply) = (&self.plan, self.replies[round][j].clone());
        if number > 0 && round > plan.round(self.layout.difference.0) {
            let mut noise = Xof::shake256().with(&number.to_le_bytes()).with(&[round as u8]).finish();
            for at in plan.places_in(round).into_iter().filter(|&at| plan.parts_of(at).1.is_some()) {
                let bytes = plan.reply_at(at, j);
                // The last byte may hold fill.
                reply[bytes.start..bytes.end - 1].iter_mut().for_each(|x| *x ^= noise.byte());
            }
        }
        reply
    }

    /// The terms of the tag of signer v over K that a new process of j sends on these replies.
    fn terms(&self, j: usize, v: usize, number: u64) -> Vec<K> {
        let (share, keys, place) = (self.w.share(j), self.w.key(j), self.layout.tags[v - 4].bits.0);
        let (mut b, mut out) = self.start(j);
        for round in 0..self.plan.round(place) {
            out = b.step(&share, &keys, &self.reply(j, round, number)).unwrap();
        }
        out[self.plan.sent_at(place, j)].chunks(32).map(K::decode).collect()
    }

    /// The coordinator's own run on a store of zeros under the public terms, number and name (132 bytes). It gives the
    /// first plane of its points of W, as one top for each attempt.
    fn tops(&self, number: u64) -> Vec<Vec<u8>> {
        let mut blank = self.w.keys[0].clone();
        blank[132..].fill(0);
        let keys = Keys::forged(&blank);
        let (share, salt) = (zeros(&self.w.shares[0], &keys), Salt::draw(&keys, &self.w.group.kid, &[1; 64]));
        let begun = Batch::start_without(
            &share,
            &keys,
            salt,
            &self.request,
            &self.order,
            &[],
            &[0; 48],
            rule::OWN_SALT,
        );
        let (mut b, mut join, mut tops) = (begun.unwrap().0, vec![0; 32], Vec::new());
        for l in 1..7 {
            let (rid, mut mac) = (self.request.name(&held(&[], &[])), [0; 32]);
            keys.pair_stream(l, "seed-engine/join", &[&rid, &[l as u8, 0]]).squeeze(&mut mac);
            join.iter_mut().zip(mac).for_each(|(x, y)| *x ^= y);
        }
        let last = self.plan.round(self.layout.tags[0].bits.0) - 1;
        for round in 0..=last {
            let mut look = |after, l: &Layout, run: &mut Run| {
                if after && round == last {
                    tops = (0..self.order.attempts.len()).map(|k| top_of(&self.w.p, l, run, k)).collect();
                }
            };
            let reply = if round == 0 { join.clone() } else { self.reply(0, round, number) };
            b.step_with(&share, &keys, &reply, &mut look).unwrap();
        }
        tops
    }

    /// One row for each attempt: the shift of W and the shift of the sum of the terms. The holders in again run again,
    /// and the others of the panel give their recorded terms.
    fn rows(&self, v: usize, again: &[usize], number: u64) -> Vec<Vec<K>> {
        let (old, new, place) = (self.tops(0), self.tops(number), self.layout.tags[v - 4].bits.0);
        let mut shift = vec![K::ZERO; old.len()];
        for &j in again {
            let sent = &self.sent[self.plan.round(place)][j][self.plan.sent_at(place, j)];
            let terms = self.terms(j, v, number);
            (0..old.len())
                .for_each(|k| shift[k] = shift[k].plus(&terms[k]).plus(&K::decode(&sent[32 * k..][..32])));
        }
        let row = |k: usize| {
            [elements(&self.w.p, &xor(&[old[k].clone(), new[k].clone()])), vec![shift[k]]].concat()
        };
        (0..old.len()).map(row).collect()
    }
}

/// The first plane of the points of W in attempt k, laid out as a top.
fn top_of(p: &Profile, l: &Layout, run: &Run, k: usize) -> Vec<u8> {
    let digit = |e: usize| {
        let mut plane = vec![0; 24 * p.small().m];
        for (slot, stage) in l.slots.iter().flat_map(|slot| (0..p.stages).map(move |stage| (slot, stage))) {
            let from = (k * p.stages + stage) * slot.counts[1];
            values::scatter_bits(
                &mut plane,
                stage * p.block(),
                run.bits(slot.w[e]),
                from,
                p.small().m,
                &slot.runs[1],
            );
        }
        plane[..24].iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>()
    };
    (0..4).flat_map(digit).collect()
}

fn seven() -> (Holders, usize) {
    let p = Profile::packed(Form::Coarse, 2, 3).unwrap();
    (Holders::generated(&p, "slots"), p.words()[p.slots])
}

/// The tags of signer v come from the helpers 0 to 3 and from v. All five cheat or are resumed on false replies, under
/// which W moves by a public shift and the mask of the tag stays. No message is approved.
#[test]
fn a_whole_panel_on_slots_is_corrupt_or_hit() {
    let (w, n) = seven();
    let from =
        |rows| format!("{} elements of K'", right(&solve_bits(rows, n).unwrap(), w.share(4).opened().3[1]));
    let (one, many) = (OnSlots::new(&w, 1, 0, "one"), OnSlots::new(&w, 32, 0, "many"));
    let rows = linear::each(n, |i| one.rows(4, &[0, 1, 2, 3, 4], i as u64 + 1)).concat();
    report(&format!("{n} resumptions of a batch of one attempt"), &from(rows), "26 of 26 elements of K'");
    report(
        "one resumption of a batch of 32",
        &from(many.rows(4, &[0, 1, 2, 3, 4], 1)),
        "26 of 26 elements of K'",
    );
}

/// Signers 5 and 6 cheat, all helpers are hit, and signer 4 is good, so its recorded term stands. If the pads cancel,
/// the rows give K' less its weighted point at holder 4, which follows from K' and the points of the cheaters.
#[test]
fn a_good_signer_keeps_its_own_tag_key() {
    let (w, n) = seven();
    let (e, words) = (w.p.small(), w.p.words());
    let with = |without: u64| {
        let less = solve_bits(OnSlots::new(&w, 32, without, "good").rows(4, &[0, 1, 2, 3], 1), n).unwrap();
        let element = |i: usize| {
            let a = w.p.slot((0..w.p.slots).find(|&s| i < words[s + 1]).unwrap());
            let weight = |panel, j| K::embed(e, e.lagrange_at(panel, j, a));
            let ratio = weight(0b11111, 4).times(&weight(0b1110000, 4).inverse());
            let point = |c: usize| w.share(c).opened().3[0][4 * n + i].times(&weight(0b1110000, c));
            less[i].plus(&ratio.times(&point(5).plus(&point(6)))).times(&K::ONE.plus(&ratio).inverse())
        };
        right(&(0..n).map(element).collect::<Vec<K>>(), w.share(4).opened().3[1])
    };
    let (all, no_view) = (with(0), with(rule::ROUND_VIEW));
    report(
        "a good signer in its panel",
        &format!("{all} elements of K'; with the rule left out that pads read the view, {no_view}"),
        "0 of 26 elements of K'; with the rule left out that pads read the view, 26 of 26",
    );
}

/// Helpers 0 and 1 cheat. Three batches, each with one signer and helpers 2 and 3 hit, show the keys K' of all
/// signers. In a later batch with no hit a false top passes at all of them.
#[test]
fn hits_on_slots_add_up_over_batches() {
    let (w, n) = seven();
    let key =
        |v| solve_bits(OnSlots::new(&w, 32, 0, &format!("hit {v}")).rows(v, &[0, 1, 2, 3, v], 1), n).unwrap();
    let keys = [4, 5, 6].map(key);
    let order = Order { signers: 0b1110000, approvers: 0, attempts: vec![vec![None; 4]; 32] };
    let (a, limits) = (Approval::new(&w.group, b"", b"approved").unwrap(), Limits::new(&w.group));
    let with = |known: usize| {
        let (r, mut parties) = w.run(w.ask_for(order.clone(), 7, "later")).unwrap();
        let on_a_false_top = |k: usize| {
            let mut ask = |e: &dyn Fn(usize) -> Vec<u8>| -> Result<Vec<Vec<u8>>, Abort> {
                parties[4..].iter_mut().enumerate().map(|(i, x)| x.sign(&a, &e(i))).collect()
            };
            let start = attacks_nunatak::cores::entry(nunatak_cores::party::START, &r.seen, k, &[]);
            let (top, mut reply) = (xor(&ask(&|_| start.clone()).unwrap()), vec![7; 768]);
            let (gap, mut view) =
                (elements(&w.p, &xor(&[top, reply.clone()])), w.view(&r.seen, k, b"approved", &reply));
            let mut sent = Vec::new();
            for s in 1..=4 {
                sent = ask(&|_| on(&r.seen, k, &reply)).unwrap();
                reply = packed(&sum(&sent, if s < 4 { 512 } else { 1280 }));
                view.take(&limits, s, &reply).unwrap().then_some(())?;
            }
            let moved = |i: usize| {
                let (mut sums, shift) =
                    (tags(&sent, i), if i < known { K::dot(&keys[i], &gap) } else { K::ZERO });
                K::decode(&sums.split_off(32)).plus(&shift).encode(&mut sums);
                on(&r.seen, k, &[reply.clone(), sums].concat())
            };
            Some(ask(&moved).map_or_else(|why| format!("refused ({why:?})"), |_| "released".into()))
        };
        (0..32).filter(|&k| !r.seen.attempts[k].0).find_map(on_a_false_top).unwrap()
    };
    let outcome = format!("with three keys {}; with two {}", with(3), with(2));
    report(
        "a false top in a batch with no hit",
        &outcome,
        "with three keys released; with two refused (Test)",
    );
}
