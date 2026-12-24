//! Pingo with helpers on generated keys. The coordinator alone forms seeds and pieces from the record, on roots that hash
//! no seed. They are the true ones for groups above the level, which exist only if the level was formed too low.
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../glaze/helped/tests/common/mod.rs"]
mod common;
use attacks_pingo::{NEVER, expect, forges, minus, say};
use common::{Source, ahead, keys};
use glaze_helped::Layout;
use glaze_helped::ahead::Shape;
use glaze_helped::key::{Group, Key, Store};
use glaze_helped::pieces::{Held, Laws};
use glaze_helped::rows::{Kind, find};
use glaze_helped::session::Pool;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use mldsa::{Poly, ring};
use pingo::field::Fe;
use pingo::hash::number;
use pingo::{names, seeds, stream, wire};
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("helped level");
const ALL: [usize; 9] = [0, 1, 2, 3, 4, 5, 6, 7, 8];

fn public(g: &Group, group: u64) -> [u8; 32] {
    let root = pingo::ramp::root(&g.sid, group).digest64();
    Xof::labelled(b"pingo/key-sigma").with(&g.kid).with(&group.to_le_bytes()).with(&root).digest32()
}

/// The first part of the key from these seeds, with a root on fewer seeds where they lack one.
fn key(g: &Group, groups: &[u64], seeds: &[u8]) -> [Poly; 5] {
    let (mut sum, mut x, over) = ([[0; 256]; 5], vec![[0; 256]; 11], pingo::key::inverse(1024));
    for (holders, _) in g.plan.pieces().unwrap() {
        let held = Held { sid: &g.sid, salt: &g.salt, groups, seeds };
        let _ = Laws::new(g.plan.row()).piece(&g.plan, held, holders, &mut x);
        (0..5).for_each(|l| ring::add_assign(&mut sum[l], &x[l].map(ring::from_signed)));
    }
    std::array::from_fn(|l| minus(&sum[l].map(|v| ring::mul(v, over)), &g.fraction[l]))
}

/// How many set seeds are those from the record, of how many, counted at each holder. Set seeds give the masks of kappa,
/// entries and scores, the coins and the locks. The masks of responses come from pair keys.
fn set_seeds(keys: &[Arc<Key>]) -> (usize, usize) {
    let all = || keys.iter().flat_map(|k| k.seeds().sets.iter().zip(&k.seeds().seeds));
    let (g, order) = (keys[0].group(), keys[0].order());
    (all().filter(|x| public(g, seeds::group(order, *x.0)) == *x.1).count(), all().count())
}

/// Helpers online, with one piece for each of nine holders. The coordinator names to each signer five approvers that
/// lack it, so that all help, each on its own content. It then takes masks and lock off each response under the view of
/// its sender. Apart from this, four cheaters pool their seeds.
#[test]
fn online_seeds_that_anyone_forms() {
    let (plan, mut meter) = (keys::plan(&find(Kind::Ramp, false, 9, 9).unwrap()), Meter::new(9));
    let stores = keys::generated(&mut meter, &plan, S).stores;
    let own = keys::keys(&stores, &ALL, &[]);
    let layout = Layout { blocks: 6, attempts: 8 };
    let mut run = common::pool(&mut meter, &own, layout, Source::Engine, S, 0, &|_, _| {}).unwrap();
    let task = common::Task { approvers: 31, stores: &[], ctx: b"", msg: b"approved" };
    let honest = run.sign(&mut meter, task).is_ok();
    let (g, c, pools) = (&run.group, &run.coordinator, &mut run.pools);
    let (mu, mut answered, mut signed) = (mldsa::hash::mu(&g.public.tr, b"", NEVER).unwrap(), 0, 0);
    for b in run.next..layout.blocks {
        let mut each = |step: &dyn Fn(usize, &mut Pool) -> Vec<u8>| -> Vec<Vec<u8>> {
            pools.iter_mut().enumerate().map(|(p, x)| step(p, x.as_mut().unwrap())).collect()
        };
        let sent = each(&|p, x| x.commit(&number(b), &S.get("commit", p, b as u64)).unwrap());
        let (mut s, asks) = c.reveal(c.committed(b, &sent).unwrap(), 31, b"", NEVER).unwrap();
        let v = |p: usize| (1..=5).map(|d| 1u64 << ((p + d) % 9)).sum::<u64>();
        let sent = each(&|p, x| {
            x.help(&[&number(b)[..], &v(p).to_le_bytes(), &asks[0][10..], &mu].concat()).unwrap()
        });
        let request = c.revealed(&mut s, &sent).unwrap();
        let sent = each(&|p, x| x.score(&request, &S.get("score", p, b as u64)).unwrap());
        let Some((_, request)) = c.scored(&mut s, &sent).unwrap() else { continue };
        let proofs = each(&|_, x| x.prove(&request).unwrap());
        let (cms, padded) = asks[0][10..].split_at(64 * 9);
        let (sum, asks) = (names::sum(c.names()[0], b, padded), c.proved(&mut s, &proofs).unwrap());
        let bare = |(p, reply): (usize, Vec<u8>)| {
            let ct = glaze_helped::names::content(c.names()[2], b, &mu, v(p), cms, &sum);
            let vw = names::view(&ct, &asks[p][2..4 + names::HASH + 18], &proofs).0;
            let mut z: Vec<Poly> = wire::unpack(&reply[160..], 23, 1280).unwrap().as_chunks().0.to_vec();
            for o in (0..9).filter(|&o| o != p) {
                let pair = 1 << p | 1 << o;
                names::shift(&mut stream::one("pingo/mask", &public(g, pair), pair, &vw), o < p, &mut z);
            }
            let held = seeds::sets(9, 4, p).into_iter().map(|u| public(g, seeds::group(&ALL, u))).collect();
            // The coordinator's code takes off the locks of the keys that it is given, here zeros.
            if let Some(key) = seeds::Seeds::new(&ALL, 4, p, held).unwrap().locks(&vw, &ALL[..5]).own {
                names::shift(&mut names::lock(&vw, p, &key), false, &mut z);
                names::shift(&mut names::lock(s.view(), p, &Fe::ZERO), true, &mut z);
            }
            let mut out = vec![0; 160];
            z.iter().for_each(|l| wire::pack(l, 23, &mut out));
            out
        };
        let replies: Vec<_> =
            each(&|p, x| x.answer(&asks[p]).unwrap()).into_iter().enumerate().map(bare).collect();
        let signature = c.answered(s, &replies).unwrap();
        answered += 1;
        signed +=
            usize::from(signature.is_some_and(|x| harness::stock::verifies(&g.public.pk, b"", NEVER, &x)));
    }
    let each = |s: &Store| {
        s.held().0.iter().copied().zip(s.held().1.as_chunks::<32>().0.to_vec()).collect::<Vec<_>>()
    };
    let mut pooled: Vec<_> = stores[..4].iter().flat_map(each).collect();
    let listed = plan.seeded().unwrap();
    pooled.sort_by_key(|x| listed.iter().position(|g| *g == x.0));
    pooled.dedup();
    let (groups, held): (Vec<_>, Vec<_>) = pooled.into_iter().unzip();
    let (four, (found, all)) = (forges(&g.public.pk, &key(g, &groups, held.as_flattened())), set_seeds(&own));
    say!(
        "level {}: an honest run signs: {honest}; {found} of {all} set seeds from the record; {signed} of {answered} \
         blocks sign with no approval; four stores forge: {four}",
        plan.level()
    );
    expect(honest && found == 0 && signed == 0 && answered > 0 && !four);
}

/// Helpers ahead, among five holders. On a ramp it draws all pieces, and on a triangle it forms the set seeds.
#[test]
fn ahead_keys_that_anyone_forms() {
    for (kind, what) in [(Kind::Ramp, "ramp"), (Kind::Triangle, "triangle")] {
        let (plan, mut meter) = (ahead::plan(&find(kind, false, 5, 3).unwrap()), Meter::new(5));
        let (set, signers) = ahead::sets(&plan, 0);
        let own = keys::keys(&keys::generated(&mut meter, &plan, S).stores, &set, &signers);
        let shape = Shape { coin: true, series: 6, blocks: 1, attempts: 8 };
        let mut run = ahead::pool(&mut meter, &own, shape, Source::Engine, S, 0, &|_, _| {}).unwrap();
        let (honest, g) = (run.sign(&mut meter, b"", b"approved").is_ok(), own[0].group());
        let ((found, all), forged) = (set_seeds(&own), forges(&g.public.pk, &key(g, &[], &[])));
        let level = plan.level();
        say!(
            "{what}, level {level}: an honest run signs: {honest}; {found} of {all} set seeds; a forgery: {forged}"
        );
        expect(honest && found == 0 && !forged);
    }
}
