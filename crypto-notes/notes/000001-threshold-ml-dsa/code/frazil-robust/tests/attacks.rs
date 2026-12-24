//! The moves after the message. Each fails under all rules, and works once its rule is left out.
mod common;

use common::World;
use common::play::{Play, kernel, stock, times, values};
use frazil::coordinator::xor;
use frazil::lab::gamma;
use frazil::view::{self, Name};
use frazil_robust::letter::{CLOSE, LANES, PAIR, PLACES, SEAL, SHOW, SKETCH, TAKE, join};
use frazil_robust::rule::*;
use frazil_robust::stock::Mark;
use frazil_robust::story::{self, Quarrel};
use frazil_robust::{Abort, certificate, ideal};
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::spot::Signed;
use seed_engine::firm::{crew, sketch};
use seed_engine::fq::F;
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::program::Ring;
use seed_engine::{hash, large, wire};

const S: u32 = 0b111;

struct Rig {
    w: World,
    items: [Vec<Name>; 3],
    rules: u64,
}

fn twin(rule: u64, play: impl Fn(u64) -> bool) {
    assert!(!play(0), "the move works under all rules");
    assert!(play(rule), "the move fails without its rule");
}

impl Rig {
    fn new(rules: u64, ideal: bool) -> Rig {
        Rig::among(rules, ideal, 0b1111)
    }

    fn among(rules: u64, ideal: bool, preparers: u32) -> Rig {
        let mut w = World::dealt(1, Seeds::Run(9), ideal).small(if ideal { 40 } else { 12 });
        (w.short, w.coins) = (true, 60);
        w.choose(|c| c.preparers = preparers);
        w.parties.iter_mut().for_each(|p| p.leave_out((rules, 0)));
        Rig { items: stock(&mut w), w, rules }
    }

    fn on(&mut self, message: &[u8], positions: &[(Name, Name)]) -> Play {
        Play { rules: self.rules, ..Play::new(&self.w, S, message, self.items[2].pop().unwrap(), positions) }
    }

    fn fresh(&mut self, count: usize) -> Vec<(Name, Name)> {
        if self.items.iter().any(|x| x.len() < count) {
            self.items = stock(&mut self.w);
        }
        (0..count).map(|_| (self.items[0].pop().unwrap(), self.items[1].pop().unwrap())).collect()
    }

    /// A released list of count positions whose first one has passed, or was refused.
    fn first(&mut self, count: usize, passes: bool) -> Play {
        loop {
            let positions = self.fresh(count);
            let x = self.on(b"m", &positions).all(&mut self.w).unwrap();
            if x.opened[0].z.is_some() == passes {
                return x;
            }
            self.each(|_| x.part(CLOSE, &[]));
        }
    }

    /// The answers of all signers, if none refuses.
    fn each(&mut self, letter: impl Fn(usize) -> Vec<u8>) -> Option<Vec<Vec<u8>>> {
        let all: Vec<_> = (0..3).map(|j| self.w.parties[j].take(None, &letter(j)).ok()).collect();
        all.into_iter().collect()
    }

    /// mu + c s_1 of an attempt of the first batch.
    fn response(&self, a: &Name, c: &[i64]) -> Vec<u32> {
        self.w.clear[0].mu[a.index].iter().zip(times(&self.w, c)).map(|(m, x)| ring::add(*m, x)).collect()
    }

    /// T(c) over P at a position, modulo 1, from nonce and key in the clear.
    fn number(&self, x: &Play, i: usize) -> f64 {
        let (nonce, pick) = (&self.w.clear[0].x[x.positions[i].0.index], &x.picks[i].as_ref().unwrap().pick);
        let both: Vec<_> = (0..2816).map(|k| nonce[k] << (k >= 1280) as usize).collect();
        let u: i64 = ideal::star(&both, &self.w.secret).iter().zip(pick.c).map(|(u, c)| u * c).sum();
        let g = gamma(&self.w.secret);
        let g: i64 = (0..128).map(|k| pick.cc[k] * g[k] * if k > 0 { 2 } else { 1 }).sum();
        u as f64 / 131_072.0 + (self.w.p.factor() as i64 * g) as f64 / large::P as f64
    }

    /// Whether a new list opens this attempt under another challenge, which beside the first response gives the key.
    fn again(&mut self, a: Name, c: &[i64]) -> bool {
        let kit = self.items[1].pop().unwrap();
        let Ok(y) = self.on(b"other", &[(a, kit)]).all(&mut self.w) else { return false };
        let (e, want) = (&self.w.coordinator.kept(&a).unwrap().e, self.response(&a, y.c(0)));
        let opens = |z: &Vec<u32>| (0..1280).all(|i| z[i] == ring::add(want[i], e[i]));
        let out = y.c(0) != c && y.opened[0].z.as_ref().is_some_and(opens);
        self.each(|_| y.part(CLOSE, &[]));
        out
    }
}

#[test]
fn a_refused_response_shows_whole_or_in_a_sum() {
    twin(SHOWING, |rules| {
        let mut r = Rig::new(rules, true);
        let x = r.first(1, false);
        let want = r.response(&x.positions[0].0, x.c(0));
        r.each(|j| x.show(PLACES, 0, j, &[])).is_some_and(|p| values(&r.w, 0b11, &p[..2]) == want)
    });
    twin(SHOWING, |rules| {
        let mut r = Rig::new(rules, true);
        let x = r.first(1, false);
        let Some(sums) = r.each(|j| x.show(LANES, 0, j, &[5; 32])) else { return false };
        let group = r.w.parties[0].group();
        let weights = story::bundle_weights(group, &x.d, 0, &[5; 32]);
        let want = story::lane_sums(group, &weights, &r.response(&x.positions[0].0, x.c(0)));
        let at =
            |j: usize| wire::take_f(&sums[j][..32]).unwrap().scale(seed_engine::fq::lagrange_at(0b11, j, 1));
        at(0).plus(&at(1)) == want[0]
    });
}

#[test]
fn an_untested_response_shows() {
    twin(SENT, |rules| {
        let mut r = Rig::new(rules, true);
        let positions = r.fresh(1);
        let mut x = r.on(b"m", &positions);
        x.round(&mut r.w).unwrap();
        x.go(&mut r.w, 1).unwrap();
        let want = r.response(&positions[0].0, x.c(0));
        r.each(|_| x.part(PLACES, &[&[0], &[0; 32]])).is_some_and(|p| values(&r.w, 0b11, &p[..2]) == want)
    });
}

#[test]
fn a_showing_on_a_held_list_frees_an_attempt_that_has_opened() {
    twin(HELD, |rules| {
        let mut r = Rig::new(rules, true);
        (0..5).any(|_| {
            let x = r.first(2, true);
            r.each(|j| x.show(SHOW, 0, j, &[]));
            let (a, kit) = (x.positions[1].0, r.items[1].pop().unwrap());
            let y = r.on(b"m", &[(a, kit)]).all(&mut r.w).unwrap();
            r.each(|j| x.show(SHOW, 0, j, &[]));
            y.passed().is_some() && r.again(a, y.c(0))
        })
    });
}

#[test]
fn a_listed_attempt_opens_twice_or_after_a_refusal() {
    twin(FREE, |rules| {
        let mut r = Rig::new(rules, true);
        (0..6).any(|_| {
            let x = r.first(1, true);
            r.again(x.positions[0].0, x.c(0))
        })
    });
    twin(DISTINCT, |rules| {
        let mut r = Rig::new(rules, true);
        (0..18).any(|_| {
            let mut both = r.fresh(2);
            both[1].0 = both[0].0;
            let x = r.on(b"m", &both).all(&mut r.w);
            x.is_ok_and(|x| x.passed() == Some(1))
        })
    });
}

/// The numbers that a Mask on one position opens.
fn masked(r: &mut Rig, message: &[u8], position: (Name, Name)) -> Option<(Play, u64)> {
    let mut x = r.on(message, &[position]);
    x.round(&mut r.w).ok()?;
    x.go(&mut r.w, 1).ok()?;
    let number = large::take(&x.reply, 1).unwrap()[0];
    Some((x, number))
}

#[test]
fn a_freed_kit_masks_twice_and_shows_the_difference_of_two_numbers() {
    twin(KIT_MARK, |rules| {
        let mut r = Rig::new(rules, true);
        (0..8).any(|_| {
            let positions = r.fresh(2);
            let mut x = r.on(b"m", &positions);
            x.round(&mut r.w).unwrap();
            x.go(&mut r.w, 2).unwrap();
            let first = large::take(&x.reply, 2).unwrap()[1];
            x.go(&mut r.w, 0).unwrap();
            r.each(|j| x.show(SHOW, 0, j, &[]));
            let Some((y, second)) = masked(&mut r, b"other", positions[1]) else { return false };
            let gap = large::sub(first, second) as f64 / large::P as f64 - r.number(&x, 1) + r.number(&y, 0);
            (gap - gap.round()).abs() < 1e-9
        })
    });
}

#[test]
fn a_false_coin_or_number_opens_a_body() {
    twin(COIN_KEY, |rules| {
        let mut r = Rig::new(rules, true);
        (0..8).any(|_| {
            let positions = r.fresh(1);
            let mut x = r.on(b"m", &positions);
            x.round(&mut r.w).unwrap();
            x.reply[0] ^= 1;
            x.go(&mut r.w, 1).and_then(|_| x.go(&mut r.w, 0)).is_ok() && x.passed().is_some()
        })
    });
    twin(KEEPER_KEY, |rules| {
        let mut r = Rig::new(rules, true);
        let position = r.fresh(1)[0];
        let (mut x, number) = masked(&mut r, b"m", position).unwrap();
        let (p, bits) = (r.w.p, &r.w.clear[0].kits[position.1.index].1);
        let other = |k: u64| (number + k * (large::P / 128)) % large::P;
        let (mut reply, good) =
            (Vec::new(), (1..128).map(other).find(|d| bits[p.first_cell(*d)] == 1).unwrap());
        wire::put_wide(&mut reply, &[good], 49);
        x.step(&r.w, 0, &reply);
        x.round(&mut r.w).is_ok() && x.passed().is_some()
    });
}

/// Any two sets of signers share an honest holder, so no attempt opens twice with or without the rule.
#[test]
fn beside_a_signer_outside_the_preparers_an_honest_one_can_give_no_account() {
    twin(AMONG, |rules| {
        let mut r = Rig::among(rules, true, 0b1110);
        let source = r.w.parties[1].inside().1.0[0].source.clone();
        let mut dealt = ideal::deal(r.w.ideal.as_ref().unwrap(), &r.w.p, &r.w.secret, &source, &[0]).0;
        let mut take = vec![TAKE];
        for a in &r.items[0] {
            let w: Vec<_> = r.w.coordinator.kept(a).unwrap().w.iter().map(|x| *x as u32).collect();
            wire::put_values(&mut take, &w, 14);
        }
        r.w.parties[0].leave_out((AMONG | FREE | KIT_MARK, 0));
        r.w.parties[0].dealt(dealt.remove(0), &mut |_| {});
        r.w.parties[0].take(None, &take).unwrap();
        (0..6).any(|_| {
            let positions = r.fresh(1);
            let Ok(x) = r.on(b"m", &positions).all(&mut r.w) else { return false };
            let (a, e) = (positions[0].0, &r.w.coordinator.kept(&positions[0].0).unwrap().e);
            let want: Vec<_> = r.response(&a, x.c(0)).iter().zip(e).map(|(z, e)| ring::add(*z, *e)).collect();
            for signers in [0b1011, 0b1101, 0b1110] {
                let (kit, coin) = (r.items[1].pop().unwrap(), r.items[2].pop().unwrap());
                let again = Play::new(&r.w, signers, b"other", coin, &[(a, kit)]).all(&mut r.w);
                assert_eq!(again.err(), Some(Abort::Used));
            }
            x.opened[0].z == Some(want) && r.w.parties[1].take(None, &x.dispute(0, 1, 1)) == Err(Abort::Order)
        })
    });
}

/// The solution of rows over K that end in their right sides.
fn solve(mut rows: Vec<Vec<K>>) -> Vec<K> {
    for i in 0..rows.len() {
        let pivot: Vec<_> = rows[i].iter().map(|x| x.times(&rows[i][i].inverse())).collect();
        for row in &mut rows {
            *row = row.iter().zip(&pivot).map(|(x, y)| x.plus(&row[i].times(y))).collect();
        }
        rows[i] = pivot;
    }
    rows.iter().map(|row| row[row.len() - 1]).collect()
}

/// After a pass at position 0, three disputes at height 2 give the keys of position 1. An accept key then shows the
/// response of an attempt that is free again.
fn dead(rules: u64) -> bool {
    let mut r = Rig::new(rules, false);
    r.w.parties[0].leave_out((HEIGHT | ONE_ANSWER | CONSTANT, 0));
    (0..5).any(|_| {
        let x = r.first(2, true);
        let (a, answers): (_, Vec<_>) = (x.positions[1].0, x.answers.iter().flatten().cloned().collect());
        r.each(|j| x.show(SHOW, 0, j, &[]));
        let open = [&x.shown[..], &xor(&answers, 0, 96), &x.opened[0].keys.concat()].concat();
        let open: Vec<_> = open.chunks(32).map(K::decode).collect();
        let mut rows = Vec::new();
        for dl in 1..4 {
            let Some(got) = r.each(|j| x.dispute(2, j, dl)) else { return false };
            let weights = Quarrel { d: x.d, height: 2, dl: [dl; 64] }.weights([11, 0]);
            // The cheater appends its constant, and so does a signer whose answer is as long.
            let sent: Vec<_> = got.iter().filter(|x| x.len() == got[0].len()).collect();
            assert_eq!(sent.len(), if rules & CONSTANT == 0 { 1 } else { 3 });
            let sum = sent.iter().fold(K::ZERO, |s, x| s.plus(&K::decode(&x[x.len() - 32..])));
            rows.push([&weights.k[8..], &[sum.plus(&K::dot(&weights.k[..8], &open))]].concat());
        }
        let (mut keys, mut mu) = (Vec::new(), vec![Vec::new(); 2]);
        solve(rows).iter().for_each(|k| k.encode(&mut keys));
        for j in 0..2 {
            let held = r.w.parties[j].inside().1.attempt(&a).unwrap().0;
            assert!(held.mark == Mark::Free);
            wire::put_values(&mut mu[j], &held.data.lanes, 23);
        }
        let (mu, cs) = (values(&r.w, 0b11, &mu), times(&r.w, x.c(1)));
        let shown = r.each(|j| x.part(PLACES, &[&[1], &keys[32 * j..32 * j + 32]]));
        shown
            .is_some_and(|p| values(&r.w, 0b11, &p[..2]).iter().zip(cs).map(|(z, c)| ring::sub(*z, c)).eq(mu))
    })
}

#[test]
fn the_response_of_a_dead_position_shows_without_three_rules() {
    let all = HEIGHT | ONE_ANSWER | CONSTANT;
    assert!(
        dead(all) && [0, all ^ HEIGHT, all ^ ONE_ANSWER, all ^ CONSTANT].iter().all(|rules| !dead(*rules))
    );
}

#[test]
fn a_signer_signs_on_more_than_2t_plus_1_digests_of_a_list() {
    twin(ONE_ANSWER, |rules| {
        let mut r = Rig::new(rules, false);
        let x = r.first(1, false);
        (0..8).all(|dl| {
            let Ok(answer) = r.w.parties[1].take(None, &x.dispute(0, 1, dl)) else { return false };
            let signature = r.w.parties[1].take(None, &x.part(SKETCH, &[&[0, 0]])).unwrap();
            let h = r.w.parties[0].inside().0;
            let on = Quarrel { d: x.d, height: 0, dl: [dl; 64] }.digest(&h.group().kid, (0, 1), 0, 5);
            h.roster.holds(Tag::Sketch, 1, &on, &answer[..32], &signature)
        })
    });
}

/// Holders 1 and 2 answer disputes at these heights, and sign the sketch of their pair.
fn signed(r: &mut Rig, x: &Play, heights: [usize; 2]) -> Vec<u8> {
    let one = |j: usize| {
        let answer = r.w.parties[j].take(None, &x.dispute(heights[j - 1], j, 1)).unwrap();
        let signature = r.w.parties[j].take(None, &x.part(SKETCH, &[&[3 - j as u8, 0]])).unwrap();
        [&[j as u8], &answer[32..64], &signature[..]].concat()
    };
    [1, 2].map(one).concat()
}

/// Whether these signed sketches open the key of the pair.
fn opens(r: &mut Rig, claims: &[u8], q: &Quarrel, count: u16) -> bool {
    let request =
        [&[PAIR, 1, 2, 0], &q.d[..], &[q.height as u8], &q.dl, &count.to_le_bytes(), claims].concat();
    let Some(points) = r.each(|_| request.clone()) else { return false };
    let h = r.w.parties[1].inside().0;
    let opened = sketch::open(&h.keys.terms, Ring::K, S, &points);
    opened.is_some_and(|o| crew::layer(&h.group().kid, 0b110, &o.key) == h.layer[2])
}

#[test]
fn two_heights_or_two_views_open_the_key_of_an_honest_pair() {
    twin(SKETCH_VIEW, |rules| {
        let mut r = Rig::new(rules, false);
        let x = r.first(1, false);
        let claims = signed(&mut r, &x, [0, 1]);
        let found = |(height, count)| opens(&mut r, &claims, &Quarrel { d: x.d, height, dl: [1; 64] }, count);
        [(0, 5), (1, 8)].into_iter().any(found)
    });
    twin(SKETCH_VIEW, |rules| {
        let mut r = Rig::new(rules, true);
        let positions = r.fresh(1);
        let mut x = r.on(b"m", &positions);
        x.round(&mut r.w).unwrap();
        let mut views = Vec::new();
        for j in [1, 2] {
            let mut y = Play::new(&r.w, S, b"m", x.coin, &positions);
            x.reply[0] ^= 1;
            y.step(&r.w, 1, &x.reply);
            y.hand(&mut r.w, j).unwrap();
            views.push(y.d);
        }
        let claims = signed(&mut r, &x, [0, 0]);
        views.iter().any(|d| opens(&mut r, &claims, &Quarrel { d: *d, height: 0, dl: [1; 64] }, 2))
    });
}

/// Holder 0 signs a false sketch, so the key of its pair with holder 1 opens. A preface that starts at the digest after
/// the first step has the same d and count, and other pads.
#[test]
fn a_cut_preface_names_nobody() {
    let mut r = Rig::new(0, true);
    let positions = r.fresh(1);
    let mut x = r.on(b"m", &positions);
    x.round(&mut r.w).unwrap();
    x.go(&mut r.w, 1).unwrap();
    let values = r.each(|j| x.dispute(0, j, 1)).unwrap()[1][..32].to_vec();
    let signature = r.w.parties[1].take(None, &x.part(SKETCH, &[&[0, 0]])).unwrap();
    let (group, q) = (r.w.parties[0].group().clone(), Quarrel { d: x.d, height: 0, dl: [1; 64] });
    let (on, honest) = (q.digest(&group.kid, (0, 1), 0, 2), Signed { by: 1, values, signature });
    let signature = r.w.parties[0].inside().0.signer.sign(&group.kid, Tag::Sketch, &on, &[7; 32]);
    let liar = Signed { by: 0, values: vec![7; 32], signature };
    let mut ask = [&[SEAL, 2, 0, 1, 0], &q.d[..], &[0], &q.dl, &[2, 0]].concat();
    [&liar, &honest].iter().for_each(|c| c.put(&mut ask));
    let point =
        |(by, a): (usize, Vec<u8>)| Signed { by, values: a[..64].to_vec(), signature: a[64..].to_vec() };
    let points: Vec<_> = r.each(|_| ask.clone()).unwrap().into_iter().enumerate().map(point).collect();
    let mut whole = [&[0, 0], &q.dl[..], &S.to_le_bytes(), &x.mu].concat();
    x.coin.put(64, &mut whole);
    whole.extend([&[1], &r.w.coordinator.kept(&positions[0].0).unwrap().d[..]].concat());
    positions[0].1.put(64, &mut whole);
    whole.push(1);
    frazil::view::challenge(&x.picks[0].as_ref().unwrap().pick, &mut whole);
    whole.extend(&x.shown);
    let (holders, terms) = common::terms(1, Long::Aes, r.w.seeds);
    let judge = |preface: &[u8], c| {
        let form = join(&[preface.to_vec(), sketch::certificate(0b11, &on, c, &points)]);
        certificate::judge(&group, &terms, &holders, &[&[2], &form[..]].concat())
    };
    assert!(judge(&whole, &liar) == Ok(1) && judge(&whole, &honest).is_err());
    assert!(judge(&[&[0, 0], &q.dl[..], &x.d].concat(), &honest).is_err());
}

/// A change of twelve bundles that sums to zero under known weights passes the test of (Z1), and misses other bytes.
#[test]
fn a_false_response_passes_the_sums_on_known_bytes_alone() {
    let mut r = Rig::new(0, true);
    let (x, group) = (r.first(1, true), r.w.parties[0].group().clone());
    let weights = |late| story::bundle_weights(&group, &x.d, 0, &[late; 32]);
    let change = kernel(&weights(1));
    let passes = |late: u8| {
        let sums = r.w.parties[1].take(None, &x.show(LANES, 0, 1, &[late; 32])).unwrap();
        let places = r.w.parties[1].take(None, &x.show(PLACES, 0, 1, &[])).unwrap();
        let (places, by) =
            (wire::take_residues(&places, 1280).unwrap(), |s| view::lane_weight(&group.profile, s, 1));
        let bundle =
            |t: usize| ring::add(ring::mul(by(0), places[2 * t]), ring::mul(by(1), places[2 * t + 1]));
        let sent = |t| ring::add(bundle(t), *change.get(t).unwrap_or(&0));
        let sum = weights(late).iter().enumerate().fold(F::ZERO, |s, (t, w)| s.plus(&w.scale(sent(t))));
        let lane = |s: usize| wire::take_f(&sums[32 * s..32 * s + 32]).unwrap().scale(by(s));
        sum == lane(0).plus(&lane(1))
    };
    assert_eq!([1, 2].map(passes), [true, false]);
}

#[test]
fn weights_and_the_digest_of_a_sketch_follow_the_text() {
    let (group, q) =
        (Rig::new(0, true).w.parties[0].group().clone(), Quarrel { d: [1; 64], height: 2, dl: [3; 64] });
    let mut s = hash::oracle("frazil-robust/sums", &[&[&[1], &q.d[..], &[4], &[5; 32]].concat()]);
    assert!(story::bundle_weights(&group, &q.d, 4, &[5; 32]).iter().all(|w| *w == F::draw(&mut s)));
    let all = [&group.kid[..], &[8, 9, 1], &q.d, &[2], &q.dl, &[44, 1]].concat();
    assert_eq!(q.digest(&group.kid, (8, 9), 1, 300), hash::digest("frazil-robust/pair", &[&all]));
}

/// The number itself, the number P, and the number with a fill bit set.
#[test]
fn a_reply_has_one_form() {
    for form in 0..3 {
        let mut r = Rig::new(0, true);
        let position = r.fresh(1)[0];
        let (mut x, number) = masked(&mut r, b"m", position).unwrap();
        let reply = [number, large::P, number | 1 << 49][form].to_le_bytes();
        x.step(&r.w, 0, &reply[..7]);
        assert_eq!(x.hand(&mut r.w, 1).err(), (form > 0).then_some(Abort::Malformed));
    }
}
