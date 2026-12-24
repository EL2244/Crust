//! The rows on dealt masks against Table 1 of the specification, and the values of a run against the formulas of its
//! section 9, with all labels written out here.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use common::{Source, dealt};
use dealt_support::*;
use glaze::draw::Draw;
use glaze_helped::dealt::coordinator::After;
use glaze_helped::dealt::deal::Deal;
use glaze_helped::dealt::fp::{self, Ext, Fp};
use glaze_helped::dealt::gf::{self, Big};
use glaze_helped::dealt::relation::{self, Numbers, Statement};
use glaze_helped::dealt::{attempt, link, names};
use glaze_helped::rows::find_dealt;
use harness::seed::Seeds;
use pingo::hash::{self, number};
use pingo::{names as base, params, shape, stream};

const SEEDS: Seeds = Seeds::Fixed("names");

#[test]
fn rows_are_those_of_the_table() {
    let table = [
        (10, [115_000, 22_250, 463, 222], [280_166, 820, 3036, 5888, 13_283_006, 47_014_839, 14_210_094]),
        (11, [120_000, 21_250, 430, 206], [260_197, 761, 2977, 5888, 11_456_978, 46_066_040, 16_664_398]),
    ];
    for (cell, given, derived) in table {
        let row = find_dealt(25, cell).unwrap();
        let (b, d) = (row.base, params::derive(&row.base));
        assert_eq!((b.t, b.n, b.f, b.active, b.chain), (25, 25, 12, 25, 15));
        assert_eq!(([b.dev1, b.dev2, b.b, b.level], row.piece), (given, [4_181_399, 175_486]));
        let (n, v) = (Numbers::new(&d), shape::variances(&row.shaping().row));
        assert_eq!([d.b, d.low as i64, d.high as i64, d.far as i64, n.half, n.theta, v[1]], derived);
        assert_eq!((n.b, row.shaping().b, v[0]), (d.b, d.b, given[0] * given[0] / 25));
        for a in [1, 4] {
            let mut head = vec![4, 2, 0, 0, 13, 0, a as u8, 0, cell as u8, 0];
            let numbers = [25, 25, 12, 25, given[0], given[1], given[2], given[3], 15, 4_181_399, 175_486];
            head.extend(numbers.iter().chain(&[0; 32]).flat_map(|x| x.to_le_bytes()));
            assert_eq!(dealt::plan(25, cell, a).bytes(), head);
        }
    }
}

/// The first 32 bytes of Draw' at a place.
fn drawn(rig: &Rig, i: usize, step: u8, fresh: &[u8; 32]) -> [u8; 32] {
    let own = rig.keys[i].groups().pair(i).0;
    Draw::new("pingo/draw", &[own, &rig.pid(), &number(i), &[step], fresh]).key()
}

#[test]
fn the_note_is_a_hash_of_a_draw() {
    let (mut rig, list) = Rig::named(five(), SMALL, SEEDS);
    let sent = rig.each(|_, p| p.start(&list)).unwrap();
    let After::Coins(each) = rig.c.coins(&sent).unwrap() else { panic!("a round of the engine") };
    let sent = rig.each(|i, p| p.coins(&each[i], &SEEDS.get("note", i, 0))).unwrap();
    for (i, m) in sent.iter().enumerate() {
        let note = hash::bytes::<32>("pingo/dealt-note", &[&drawn(&rig, i, 11, &SEEDS.get("note", i, 0))]);
        assert_eq!(m[m.len() - 32..], note);
    }
}

/// The points of place j in the deal of p, in both fields, from a message that ends in the listing.
fn points(rig: &Rig, deal: &Deal, j: usize, p: usize, message: &[u8]) -> (Vec<Fp>, Vec<u8>) {
    let keys = rig.keys[j].groups();
    if j == p {
        let made = deal.make(keys);
        return (made.own.clone(), made.own_small.clone());
    }
    let (root, parts) = deal.parts(&message[message.len() - deal.listing_len()..]).unwrap();
    let got = deal.points(deal.drafts(keys), &root, &parts[j]).unwrap();
    (got.residues.clone(), got.small.clone())
}

fn common(messages: &Messages, len: usize) -> Messages {
    messages.iter().map(|m| m[..len].to_vec()).collect()
}

fn answers(keys: &'static [std::sync::Arc<glaze_helped::key::dealt::Key>], b: usize) {
    let (mut rig, roots) = Rig::roots(keys, SMALL, SEEDS, Source::Middle(0), &|_, _| {});
    let bits = dealt::deal_coins(&rig.group, SMALL, Source::Middle(0), &SEEDS.get("coins", 0, 0));
    let (g, pid, t, m) = (rig.group.clone(), rig.pid(), rig.t(), 13 * SMALL.blocks);
    let each = rig.c.rooted(&roots).unwrap();
    let openings = rig.tosses(&each).unwrap();
    let rooted = common(&roots, 64 * SMALL.blocks + 64 + 10 * (288 + m) + 64);
    for i in 0..t {
        assert_eq!(openings[i], drawn(&rig, i, 10, &SEEDS.get("opening", i, 0)));
        let dg = hash::digest("pingo/dealt-toss", &[&pid, &number(i), &openings[i]]);
        assert_eq!(rooted[i][rooted[i].len() - 64..], dg);
    }
    let list = rig.c.tossed(&openings).unwrap();
    let mut lst = [0; 64];
    hash::xof_two("pingo/list", &[&pid], &rooted).squeeze(&mut lst);
    let coins: Vec<u8> = bits[0].coins.masked.iter().flat_map(|d| d.to_le_bytes()).collect();
    let tr = hash::digest("pingo/dealt-turn", &[&lst, &[0; 64], &coins, &openings.concat()]);
    let links = rig.links(&list).unwrap();
    let each = rig.c.linked(&links).unwrap();
    rig.readies(&each).unwrap();
    let linked = common(&links, 64 + link::body_len(m));
    let after = |label, head: &[&[u8]], parts: &Messages| {
        let (mut s, mut digest) = (hash::xof_two(label, head, parts), [0u8; 64]);
        s.squeeze(&mut digest);
        (digest, s)
    };
    let second = after("pingo/dealt-linked", &[&tr], &linked).0;
    assert_eq!(rig.c.names(), [&pid, &lst, &tr, &second]);

    let (mut s, each) = rig.before_reveal(b);
    let (cms, padded) = each[0][10..].split_at(64 * t);
    let mu = mldsa::hash::mu(&g.public.tr, CTX, MSG).unwrap();
    let parts: [&[u8]; 6] =
        [&second, &number(b), &mu, &rig.approvers.to_le_bytes(), cms, &base::sum(&pid, b, padded)];
    let ct = hash::digest("pingo/helped-content", &parts);
    let sent = rig.reveals(&each).unwrap();
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let sent = rig.scores(&request).unwrap();
    let request = rig.c.scored(&mut s, &sent, 0).unwrap().expect("an attempt passes").1;
    let proofs = rig.proofs(&request).unwrap();
    let each = rig.c.proved(&mut s, &proofs).unwrap();
    let replies = rig.answers(&each).unwrap();
    let (call, proved) = (&each[0][2..52 + 2 * t], common(&proofs, 32 + 64 + 64 + 2 + 4980));
    let (k, hash_of) = (call[0] as usize, &call[2..50]);
    let (c, first_twin) = (base::challenge(hash_of).1, 13 * SMALL.count());
    for j in 0..t {
        let sent = |p: usize| &rooted[p][64 * SMALL.blocks + 64..rooted[p].len() - 64];
        let pooled: Vec<Vec<Fp>> = (0..t)
            .map(|p| {
                let masks = points(&rig, &names::pool_deal(&g, &pid, SMALL, p), j, p, &roots[p]).0;
                names::residues(sent(p), 288 + m).unwrap().iter().zip(masks).map(|(&v, r)| v + r).collect()
            })
            .collect();
        let bodies: Vec<_> = (0..t).map(|p| link::read(m, &linked[p][64..]).unwrap()).collect();
        let (mut weights, mut pool) =
            (after("pingo/dealt-linked", &[&tr], &linked).1, (Ext::ZERO, Big::ZERO));
        for p in 0..t {
            let masks = points(&rig, &names::link_deal(&g, &pid, SMALL, p), j, p, &links[p]).0;
            let st = link::Statement {
                tr: &tr,
                party: p,
                root: linked[p][..64].try_into().unwrap(),
                pool: sent(p),
            };
            let point = link::point(st, &bodies[p], &masks, &pooled[p][..128], &pooled[p][128..]);
            pool.0 = pool.0 + Ext::draw(&mut weights) * point;
        }
        for p in 0..t {
            let twins = &bits[j].points[p][first_twin..];
            pool.1 = pool.1.plus(&link::small(&tr, p, &bodies[p], twins, &mut weights));
        }
        let (vw, mut weights) = after("pingo/dealt-view", &[&ct, call], &proved);
        assert!(vw == *s.view() && pool.0 != Ext::ZERO && pool.1 != Big::ZERO);
        let first = Ext::draw(&mut weights) * pool.0;
        let (mut delta, mut blinds) = ((first, Big::draw(&mut weights).times(&pool.1)), Vec::new());
        for p in 0..t {
            let (masks, small) = points(&rig, &names::block_deal(&g, &pid, b, p), j, p, &proofs[p]);
            if p <= t / 2 {
                blinds.push((Ext::at(&masks, 462), Big::of(&small)));
            }
            let (twist, chi) =
                (attempt::twist(&tr, b, k, p), u16::from_le_bytes([proved[p][160], proved[p][161]]));
            let name = [&pid[..], &number(b), &number(p), &ct, &number(k), hash_of].concat();
            let (matrix, score) = (twist.matrix(), u16::from_le_bytes([call[50 + 2 * p], call[51 + 2 * p]]));
            let st =
                Statement { name: &name, c: &c, rotation: &matrix, shifts: twist.shifts, sent: score, chi };
            let (body, twins) =
                (relation::read(&proved[p][162..]).unwrap(), &pooled[p][128 + 13 * b..][..13]);
            let point =
                relation::point(&Numbers::new(&g.d), st, &body, &masks[..462], &pooled[p][..128], twins);
            delta.0 = delta.0 + Ext::draw(&mut weights) * point;
            for l in 0..13 {
                let (mask, twin) = (13 * (b * SMALL.attempts + k) + l, first_twin + 13 * b + l);
                let gap = bits[j].points[p][mask] ^ bits[j].points[p][twin] ^ (chi >> l & 1) as u8;
                delta.1 = delta.1.plus(&Big::draw(&mut weights).scale(gap));
            }
        }
        let mut wanted = Vec::new();
        for (i, blind) in blinds.iter().enumerate() {
            let mut prime = blind.0 * delta.0.scale(fp::lagrange(t, j));
            let mut binary = blind.1.times(&delta.1.scale(gf::lagrange(t, j)));
            for l in (0..t).filter(|&l| l != j) {
                let (seed, pair) = (rig.keys[j].groups().pair(l).0, 1 << j | 1 << l);
                let mut one = stream::one("pingo/dealt-pad-prime", seed, pair, &vw);
                let mut two = stream::one("pingo/dealt-pad-binary", seed, pair, &vw);
                let pad = (0..i + 1).map(|_| (Ext::draw(&mut one), Big::draw(&mut two))).last().unwrap();
                prime = if l > j { prime + pad.0 } else { prime - pad.0 };
                binary = binary.plus(&pad.1);
                if l == i {
                    let input = [&vw[..], &number(i), &number(j)].concat();
                    prime = prime + Ext::draw(&mut stream::one("pingo/dealt-key-prime", seed, pair, &input));
                    binary = binary.plus(&Big::draw(&mut stream::one(
                        "pingo/dealt-key-binary",
                        seed,
                        pair,
                        &input,
                    )));
                }
            }
            prime.encode(&mut wanted);
            binary.encode(&mut wanted);
        }
        assert_eq!(replies[j][..62 * (t / 2 + 1)], wanted, "place {j}");
    }
    assert!(rig.end(s, &replies).all());
}

/// Link, scores and proof of each place follow from the draws under the bytes 9, 7 and 8.
#[test]
fn private_draws_of_link_score_and_prove() {
    let (mut rig, roots) = Rig::roots(five(), SMALL, SEEDS, Source::Middle(0), &|_, _| {});
    let bits = dealt::deal_coins(&rig.group, SMALL, Source::Middle(0), &SEEDS.get("coins", 0, 0));
    let (g, pid, twin) = (rig.group.clone(), rig.pid(), 13 * SMALL.count());
    let each = rig.c.rooted(&roots).unwrap();
    let openings = rig.tosses(&each).unwrap();
    let list = rig.c.tossed(&openings).unwrap();
    let links = rig.links(&list).unwrap();
    let each = rig.c.linked(&links).unwrap();
    rig.readies(&each).unwrap();
    let (mut s, reveal) = rig.before_reveal(1);
    let sent = rig.reveals(&reveal).unwrap();
    let score = rig.c.revealed(&mut s, &sent).unwrap();
    let scores = rig.scores(&score).unwrap();
    let request = rig.c.scored(&mut s, &scores, 0).unwrap().expect("an attempt passes").1;
    let proofs = rig.proofs(&request).unwrap();
    let call = rig.c.proved(&mut s, &proofs).unwrap().swap_remove(0);
    let (tr, k) = (*rig.c.names()[2], request[2] as usize);
    let mu = mldsa::hash::mu(&g.public.tr, CTX, MSG).unwrap();
    let (cms, padded) = reveal[0][10..].split_at(64 * 5);
    let ct = glaze_helped::names::content(
        rig.c.names()[3],
        1,
        &mu,
        rig.approvers,
        cms,
        &base::sum(&pid, 1, padded),
    );
    for i in 0..5 {
        let own = rig.private(i, 1, &reveal[0], &score);
        let thirteen = |at: usize| (0..13).map(|l| (bits[i].own[at + l] as u16) << l).sum::<u16>();
        let sent = |k: usize| {
            let under = |n: i64| (n as u16).wrapping_add(4096).wrapping_sub(thirteen(13 * (2 + k))) & 8191;
            own.scored[k].map_or(0, |x| under(x.1))
        };
        assert_eq!(scores[i], [sent(0).to_le_bytes(), sent(1).to_le_bytes()].concat());
        let kappa: [i64; 128] = own.shape.kappa[..128].try_into().unwrap();
        let made = names::link_deal(&g, &pid, SMALL, i).make(rig.keys[i].groups());
        let pool = &roots[i][64 * 3..][..10 * (288 + 26)];
        let st = link::Statement { tr: &tr, party: i, root: &made.root, pool };
        let own_seed = rig.keys[i].groups().pair(i).0;
        let mut nine =
            Draw::new("pingo/draw", &[own_seed, &pid, &number(i), &[9], &SEEDS.get::<32>("link", i, 0)]);
        let body = link::prove(st, &kappa, &bits[i].own[twin..], &made.zero, &mut nine).unwrap();
        assert_eq!(links[i][64..64 + body.len()], body);
        let (twist, (c, n)) = (attempt::twist(&tr, 1, k, i), own.scored[k].unwrap());
        let (mask, twins) = (thirteen(13 * (2 + k)), thirteen(twin + 13));
        let name = [&pid[..], &number(1), &number(i), &ct, &number(k), &call[4..52]].concat();
        let (matrix, shifts, chi) = (twist.matrix(), twist.shifts, mask ^ twins);
        let st = Statement { name: &name, c: &c, rotation: &matrix, shifts, sent: sent(k), chi };
        let (a, u, latent) = (&own.fixed[k].base.a, own.fixed[k].u, &own.latents[k]);
        let (shell, radius) = (latent.shell, pingo::latent::radius(latent));
        let w = relation::Witness { a, u, shell, radius, kappa: &kappa, score: n, mask, twins };
        let zero = names::block_deal(&g, &pid, 1, i).make(rig.keys[i].groups()).zero.clone();
        let mut eight = rig.draws(i, 1, 8, &SEEDS.get("prove", i, 0));
        let body = relation::prove(&Numbers::new(&g.d), st, w, &zero[..462], &mut eight).unwrap();
        assert_eq!(proofs[i][162..162 + body.len()], body);
    }
}

#[test]
fn names_and_answers_among_five() {
    answers(five(), 1);
}

#[test]
fn names_and_answers_among_seven() {
    answers(seven(), 0);
}
