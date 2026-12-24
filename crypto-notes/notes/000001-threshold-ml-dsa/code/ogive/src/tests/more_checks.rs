//! Further refusals of parties and of the coordinator, each beside a twin that passes.
use super::World;
use super::three::{ask_list, ask_score, fresh, world};
use crate::Form::{Pairs, Slots, Three};
use crate::block::put_head;
use crate::frame::{TAG, f, h};
use crate::lab::distinct;
use crate::nonce::Sampler;
use crate::params::{HALF_W, HALF_Z, P, SEED};
use crate::stage::{asked, sealing};
use crate::switch::{Rare, failing, forcing};
use crate::wipe::xor;
use crate::{Abort, Asked, Form, Keeper, Next, Plan, Session, lab, response};

#[path = "../../tests/common/held.rs"]
mod held;

const REFUSED: Result<(), Abort> = Err(Abort::Refused);

#[test]
fn the_benchmark_counts_what_a_stock_holds() {
    let vector = |x: &rime::parts::Vector| size_of_val(x.one()) + size_of_val(x.two());
    for (form, row, n) in [(Three, 1, 3), (Pairs, 13, 4)] {
        let mut w = World::new(form, row, n, (1 << n) - 1, "held");
        w.stock(2);
        let (p, x) = (&w.ks[0].pools[0], &w.ks[0].free[0]);
        let drawn =
            |d: &crate::keeper::Drawn| vector(&d.y) + size_of_val(&*d.noise.0) + size_of_val(&*d.coins.0);
        let attempt =
            x.pool.len() + x.ct.len() + size_of_val(&x.w[..]) + x.drawn.iter().map(drawn).sum::<usize>();
        let link = p.link.as_ref().map_or(0, |key| key.0.len());
        let names = p.gid.len() + p.pid.len() + p.toss.len() + p.common.0.len() + p.taken.len() + link;
        let pool = names + p.links.len() * (32 + 64) + p.shares.iter().map(vector).sum::<usize>();
        let kits = size_of_val(&p.kits.0[..]);
        assert_eq!(held::held(form == Three, 1, p.kits.0.len(), 2), pool + kits + 2 * attempt);
        // A new field shows in the sizes of the types, and then needs its term above.
        let types = [size_of_val(p), size_of_val(&p.links[0]), size_of_val(x), size_of_val(&x.drawn[0])];
        assert!(types.iter().zip([344, 80, 136, 24]).all(|(size, most)| *size <= most), "{types:?}");
    }
}

#[test]
fn a_stage_erases_the_kits_below_its_end() {
    let mut w = world("erase");
    let (name, coin) = fresh(&mut w, 3);
    w.ks[0].score(&ask_score(&name, 3, 5, &coin)).unwrap();
    let (end, kits) = (usize::from(w.ks[0].pools[0].counter), &w.ks[0].pools[0].kits.0);
    let places = w.ks[0].lists[0].stage.places.len();
    assert!(places > 1 && end == 5 + places);
    assert!(kits[..end].iter().all(|k| k.bits == [0; 2] && k.mask == [0; 2]));
    assert!(kits[end].bits != [0; 2]);
}

#[test]
fn a_claim_tests_the_padding_of_the_told_values() {
    for (told, due) in [(63, Ok(())), (64, Err(Abort::Malformed))] {
        let mut w = world("padding");
        let (name, coin) = fresh(&mut w, 2);
        w.ks[0].score(&ask_score(&name, 1, 0, &coin)).unwrap();
        assert_eq!(w.ks[0].lists[0].stage.places.len(), 1);
        assert_eq!(w.ks[0].score(&ask_score(&name, 1, 1, &[told])).map(drop), due);
    }
}

#[test]
fn a_keeper_caps_pools_blocks_lists_and_attempts() {
    let mut w = World::new(Pairs, 13, 4, 15, "caps");
    let (_, signers) = lab::deal(&lab::description(Pairs, 13, 4, 4, 3), "caps");
    for m in 1..17 {
        let pool = lab::ideal(&signers, 15, 16, 0, &format!("pool {m}")).0.remove(0);
        assert_eq!(w.ks[0].keep(pool), if m < 16 { Ok(()) } else { REFUSED });
    }
    let (k, pool) = (&mut w.ks[1], w.pool);
    for m in 0..17 {
        assert_eq!(k.commit(&put_head(&pool, m, 1)).map(drop), if m < 16 { Ok(()) } else { REFUSED });
    }
    let mut w = World::new(Pairs, 13, 4, 15, "attempts");
    w.stock(64);
    let (k, pool) = (&mut w.ks[1], w.pool);
    (1..15).for_each(|m| drop(k.commit(&put_head(&pool, 64 * m, 64)).unwrap()));
    assert!(k.commit(&put_head(&pool, 960, 63)).is_ok());
    assert_eq!(k.commit(&put_head(&pool, 1023, 2)).map(drop), REFUSED);
    let mut w = world("lists");
    w.stock(17);
    for j in 0..17 {
        let made = w.ks[0].approve(&ask_list(&[w.pool], 7, &[(0, j)], b"m"), 7, b"", b"m");
        assert_eq!(made.map(drop), if j < 16 { Ok(()) } else { REFUSED });
    }
}

#[test]
fn open_refuses_a_sum_that_does_not_decode() {
    for (fill, due) in [(false, Ok(())), (true, Err(Abort::Malformed))] {
        let mut w = World::new(Pairs, 15, 4, 15, "sum");
        let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
        let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
        let mut ask = b.committed(&w.c, &r).unwrap().1.remove(0);
        if fill {
            ask[19 + 256 + 384..19 + 256 + 392].fill(255);
        }
        assert_eq!(w.ks[0].open(&ask).map(drop), due);
    }
}

/// A list whose first test is asked for, with its requests.
fn tested(w: &mut World, first: usize) -> (Session, Vec<Vec<u8>>) {
    w.stock(4);
    let (set, plan) = (w.set, Plan { places: 4, first, later: 1, slots: 0 });
    let (s, ask) = w.c.list(&w.pool, set, plan, b"", b"m").unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, set, b"", b"m").unwrap()).collect();
    let Next::Test(s, x) = s.step(&mut w.c, &r).unwrap() else { panic!("no place has a pick") };
    (s, x)
}

#[test]
fn flags_reads_one_place_or_more() {
    for (n, due) in [(1, Ok(())), (0, REFUSED)] {
        let mut w = World::new(Pairs, 13, 4, 15, "none");
        let mut x = tested(&mut w, 1).1;
        x[0][17] = n;
        assert_eq!(w.ks[0].flags(&x[0]).map(drop), due);
    }
}

#[test]
fn the_coordinator_tests_flags_padding_key_set_and_order() {
    for (flip, due) in [(0, Ok(())), (1, Err(Abort::Nobody))] {
        let mut w = World::new(Pairs, 13, 4, 15, "flags");
        let (s, x) = tested(&mut w, 1);
        let mut r = w.each(&x, Keeper::flags);
        r[1][64] ^= flip;
        assert_eq!(s.step(&mut w.c, &r).map(drop), due);
    }
    for (flip, due) in [(0, Ok(())), (128, Err(Abort::Malformed))] {
        let mut w = world("bits");
        let (s, x) = tested(&mut w, 1);
        let mut r = w.each(&x, Keeper::score);
        *r[1].last_mut().unwrap() ^= flip;
        assert_eq!(s.step(&mut w.c, &r).map(drop), due);
    }
    for (other, due) in [(0, Ok(())), (1, REFUSED)] {
        let mut w = world("key");
        let (s, x) = tested(&mut w, 1);
        let r = w.each(&x, Keeper::score);
        w.c.g.gid[0] ^= other;
        assert_eq!(s.step(&mut w.c, &r).map(drop), due);
    }
    let mut w = World::new(Three, 2, 4, 7, "set");
    let (_, signers) = lab::deal(&lab::description(Three, 2, 3, 4, 0), "set");
    assert_eq!(w.c.keep(lab::ideal(&signers, 11, 16, 16, "a").1).map(drop), REFUSED);
    assert!(w.c.keep(lab::ideal(&signers, 7, 16, 16, "b").1).is_ok());
    let (b, _) = w.c.commit(&w.pool, 1).unwrap();
    assert_eq!(b.opened(&mut w.c, &vec![vec![0; 144]; 3]).map(drop), REFUSED);
    let (b, ask) = w.c.commit(&w.pool, 1).unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.commit(&ask).unwrap()).collect();
    let b = b.committed(&w.c, &r).unwrap().0;
    assert_eq!(b.committed(&w.c, &r).map(drop), REFUSED);
}

/// The end of a run in which the reply of place 1 to round number at is changed, counted from Commit.
fn changed(form: Form, row: u8, at: usize, change: fn(&mut Vec<u8>)) -> Result<(), Abort> {
    let (three, plan) = (form == Three, Plan { places: 64, first: 64, later: 1, slots: 0 });
    let mut w = World::new(form, row, if three { 3 } else { 4 }, if three { 7 } else { 15 }, "changed");
    let spoil = |round: usize, mut r: Vec<Vec<u8>>| {
        if round == at {
            change(&mut r[1]);
        }
        r
    };
    let (b, ask) = w.c.commit(&w.pool, 64)?;
    let r = w.each(&vec![ask; w.ks.len()], Keeper::commit);
    let (b, asks) = b.committed(&w.c, &spoil(0, r))?;
    let r = w.each(&asks, Keeper::open);
    let take = b.opened(&mut w.c, &spoil(1, r))?;
    w.ks.iter_mut().for_each(|k| k.take(&take).unwrap());
    let (s, ask) = w.c.list(&w.pool, w.set, plan, b"", b"m")?;
    let r = w.ks.iter_mut().map(|k| k.approve(&ask, w.set, b"", b"m").unwrap()).collect();
    let Next::Test(s, x) = s.step(&mut w.c, &spoil(2, r))? else { panic!("no test") };
    let r = w.each(&x, if three { Keeper::score } else { Keeper::flags });
    let Next::Call(s, x) = s.step(&mut w.c, &spoil(3, r))? else { panic!("no call") };
    let r = w.each(&x, if three { Keeper::release } else { Keeper::call });
    s.step(&mut w.c, &spoil(4, r)).map(drop)
}

#[test]
fn the_coordinator_names_no_sender_of_a_malformed_reply() {
    for (form, row) in [(Three, 1), (Pairs, 15)] {
        assert_eq!(changed(form, row, 9, |_| ()), Ok(()));
        for at in 0..5 {
            assert_eq!(changed(form, row, at, |x| x.push(0)), Err(Abort::Malformed), "{row} {at}");
        }
        assert_eq!(changed(form, row, 4, |x| x[..3].fill(255)), Err(Abort::Malformed));
    }
    assert_eq!(changed(Pairs, 15, 0, |x| x[64 + 384..64 + 392].fill(255)), Err(Abort::Malformed));
}

/// A list over two pools, on blocks of the sizes given, in turn from the pool that it names and from the other one.
/// This other pool ends before the coordinator reads the last replies. It gives the attempts that are free again.
fn ended(form: Form, blocks: [usize; 3], ends: bool) -> usize {
    let (three, slots) = (form == Three, if form == Slots { 8 } else { 0 });
    let (row, n, team) = if three { (1, 3, 0) } else { (13, 4, 3) };
    let mut w = World::new(form, row, n, (1 << n) - 1, "ended");
    let (_, signers) = lab::deal(&lab::description(form, row, n as u8, n, team), "ended");
    let (pools, seen) = lab::ideal(&signers, w.set, 16, 16, "other");
    w.ks.iter_mut().zip(pools).for_each(|(k, p)| k.keep(p).unwrap());
    let (named, other, set) = (w.pool, w.c.keep(seen).unwrap(), w.set);
    for at in (0..3).filter(|&at| blocks[at] > 0) {
        w.pool = if at == 1 { other } else { named };
        w.stock(blocks[at]);
    }
    let plan = Plan { places: 64, first: 64, later: 1, slots };
    let (s, ask) = w.c.list(&named, set, plan, b"", b"m").unwrap();
    let r: Vec<_> = w.ks.iter_mut().map(|k| k.approve(&ask, set, b"", b"m").unwrap()).collect();
    let Next::Test(mut s, x) = s.step(&mut w.c, &r).unwrap() else { panic!("no place has a pick") };
    let mut r = w.each(&x, if three { Keeper::score } else { Keeper::flags });
    if form != Slots {
        let Next::Call(next, x) = s.step(&mut w.c, &r).unwrap() else { panic!("no pass") };
        (s, r) = (next, w.each(&x, if three { Keeper::release } else { Keeper::call }));
    }
    if ends {
        w.ks.iter_mut().for_each(|k| k.forget(&other));
        w.c.forget(&other);
    }
    let Next::Released(_, x) = s.step(&mut w.c, &r).unwrap() else { panic!("no release") };
    for (k, x) in w.ks.iter_mut().zip(&x) {
        let freed = if three { k.reclaim(x) } else { k.call(x).map(drop) };
        assert_eq!(freed, if ends { REFUSED } else { Ok(()) });
    }
    let free = w.c.free();
    assert!(w.ks.iter().all(|k| k.free() == free), "{form:?} {blocks:?}");
    w.pool = named;
    w.sign(Plan { places: 48, ..plan }, b"next");
    free
}
#[test]
fn the_coordinator_frees_what_the_parties_hold_after_a_pool_ends() {
    for form in [Three, Pairs, Slots] {
        for blocks in [[0, 1, 47], [40, 4, 4], [40, 1, 0]] {
            let (all, less) = (ended(form, blocks, false), ended(form, blocks, true));
            // Two pairs free their later places at Call. In the other forms the list is open, and ends with the pool.
            let kept = if blocks[0] == 0 { all } else { all - blocks[1] };
            assert!(all >= 8 && less == if form == Pairs { kept } else { 0 }, "{form:?} {blocks:?}");
        }
    }
    // The place after the called one holds an attempt of the ended pool.
    assert_eq!(ended(Pairs, [1, 16, 31], true), 31);
}

#[test]
fn a_response_lies_below_the_prime() {
    for (last, fine) in [(P - 1, true), (P, false)] {
        let mut v = vec![0; HALF_Z];
        v[HALF_Z - 1] = last;
        assert_eq!(response::unpacked(&response::packed(&v).0).is_some(), fine);
    }
}

#[test]
fn a_failed_draw_ends_the_pool() {
    for fails in [false, true] {
        let mut w = World::new(Pairs, 16, 4, 15, "draw");
        w.stock(2);
        let (k, pool) = (&mut w.ks[0], w.pool);
        if fails {
            // No constant is listed for this variance, so each draw fails.
            let mut row = k.s.g.terms.row.clone();
            row.v += 1;
            k.s.g.sampler = Sampler::new(&row);
        }
        let made = k.commit(&put_head(&pool, 2, 1)).map(drop);
        assert_eq!(made, if fails { Err(Abort::Nobody) } else { Ok(()) });
        assert_eq!((k.pools.len(), k.free()), if fails { (0, 0) } else { (1, 2) });
    }
}

/// A block of two attempts calls a sampler twice among two pairs, and eight times among three signers: for the nonce
/// and the noise of each own group.
#[test]
fn a_failed_sample_or_noise_ends_the_pool() {
    for (form, row, n, draws) in [(Three, 1, 3, 8), (Pairs, 14, 4, 2)] {
        for at in 0..=draws {
            let mut w = World::new(form, row, n, (1 << n) - 1, "sample");
            w.stock(2);
            let (k, pool) = (&mut w.ks[0], w.pool);
            let made = failing(at..at + 1, || k.commit(&put_head(&pool, 2, 2))).map(drop);
            assert_eq!(made, if at < draws { Err(Abort::Nobody) } else { Ok(()) }, "{row} {at}");
            let left = (k.pools.len(), k.free(), k.blocks.len());
            assert_eq!(left, if at < draws { (0, 0, 0) } else { (1, 2, 1) });
        }
    }
}

#[test]
fn a_shift_that_runs_out_leaves_its_place_with_no_pick() {
    let mut w = World::new(Pairs, 13, 4, 15, "shift");
    w.stock(1);
    let pick = |values| {
        let pick = || crate::list::pick(&w.c.g, &[1; 64], &w.c.free[0].w, &[], &[2; 64], 0);
        forcing(Rare::Shift(values), pick).map(|x| x.1)
    };
    assert_eq!(pick(1280), Some(vec![[-4; 256]; 5]));
    assert_eq!([pick(1279), pick(0)], [None, None]);
}

/// At L = 129 about half of the bytes give a digit, so each pad runs out.
#[test]
fn a_pad_that_runs_out_spends_its_block_alone() {
    for short in [false, true] {
        let (l, due) = if short { (129, Err(Abort::Nobody)) } else { (22, Ok(())) };
        let mut w = World::new(Pairs, 15, 4, 15, "pad");
        w.stock(1);
        let (k, pool) = (&mut w.ks[0], w.pool);
        k.s.g.terms.row.grid = l;
        assert_eq!(k.commit(&put_head(&pool, 1, 2)).map(drop), due);
        k.s.g.terms.row.grid = 22;
        assert_eq!((k.pools.len(), k.free(), k.blocks.len()), (1, 1, usize::from(!short)));
        assert_eq!(k.commit(&put_head(&pool, 2, 1)).map(drop), REFUSED);
        assert!(k.commit(&put_head(&pool, 3, 1)).is_ok());

        let mut w = World::new(Pairs, 15, 4, 15, "pad");
        let (b, ask) = w.c.commit(&w.pool, 2).unwrap();
        let r = w.each(&vec![ask; 4], Keeper::commit);
        let (b, asks) = b.committed(&w.c, &r).unwrap();
        let r = w.each(&asks, Keeper::open);
        let (take, k) = (b.opened(&mut w.c, &r).unwrap(), &mut w.ks[0]);
        k.s.g.terms.row.grid = l;
        assert_eq!(k.take(&take), due);
        assert_eq!((k.pools.len(), k.free(), k.blocks.len()), (1, 2 * usize::from(!short), 0));
    }
}

/// At L = 179 about half of the pads run out.
#[test]
fn pads_run_out_with_any_of_their_halves() {
    let (mut row, mut seen) = (crate::Row::find(15).unwrap(), [0; 4]);
    row.grid = 179;
    for m in 0..64 {
        let stream = || mldsa::Xof::shake256().with(&[m]).finish();
        let (mut x, mut half) = (stream(), vec![0; HALF_W]);
        let fine = [0, 1].map(|_| crate::digits::pad(row.grid, &mut x, &mut half));
        assert_eq!(crate::halves::pads(&row, &mut stream(), 2).is_some(), fine == [true; 2]);
        seen[2 * usize::from(fine[0]) + usize::from(fine[1])] += 1;
    }
    assert!(!seen.contains(&0), "{seen:?}");
}

#[test]
fn the_digest_of_a_list_reads_each_input() {
    let mut w = World::new(Slots, 13, 4, 15, "digest");
    let ask = ask_list(&[w.pool], 7, &[(0, 0), (0, 1)], b"m");
    let mut d1 = |gid: u8, pid: u8, mu: u8, ct: [u8; 2], change: fn(&mut Asked)| {
        let mut x = crate::read_list(&ask).unwrap();
        change(&mut x);
        w.c.g.gid = [gid; 64];
        crate::list::digest(&w.c.g, &[pid; 64], &x, &[mu; 64], &ct.map(|x| [x; 64]))
    };
    let mut all = vec![d1(0, 0, 0, [0, 0], |_| ()), d1(1, 0, 0, [0, 0], |_| ()), d1(0, 1, 0, [0, 0], |_| ())];
    all.extend([d1(0, 0, 1, [0, 0], |_| ()), d1(0, 0, 0, [1, 0], |_| ()), d1(0, 0, 0, [0, 1], |_| ())]);
    let changes: [fn(&mut Asked); 5] = [
        |x| x.set ^= 1,
        |x| x.approvers ^= 1,
        |x| x.slots ^= 1,
        |x| x.attempts[0].1 ^= 2,
        |x| x.attempts[1].1 ^= 2,
    ];
    all.extend(changes.map(|change| d1(0, 0, 0, [0, 0], change)));
    assert!(distinct(&all));
}

#[test]
fn contents_and_commitments_read_each_input() {
    let mut w = World::new(Pairs, 13, 4, 15, "content");
    let mut read = |gid: u8, pid: u8, first: u16, count: usize, x: u8, y: u8| {
        w.c.g.gid = [gid; 64];
        let ct = crate::block::content(&w.c.g, &[pid; 64], 15, first, count, &[x], &[y]);
        (ct, crate::block::commitment(&w.c.g, &[pid; 64], first, count, x.into(), &[y]).0)
    };
    let at = |m: usize, n: usize| u8::from(m == n);
    let all: Vec<_> = (0..7)
        .map(|m| read(at(m, 0), at(m, 1), at(m, 2).into(), at(m, 3).into(), at(m, 4), at(m, 5)))
        .collect();
    assert!(distinct(&all.iter().map(|x| x.0).collect::<Vec<_>>()));
    assert!(distinct(&all.iter().map(|x| x.1).collect::<Vec<_>>()));
    let on = |s| crate::block::content(&w.c.g, &[0; 64], s, 0, 0, &[], &[]);
    assert!(on(15) != on(23));
}

/// The seed of a block is a value under the own key, its pads cover the parts, and a reply to Open alone hides it.
#[test]
fn a_block_hides_parts_and_seed_until_all_partners_open() {
    for (form, row, n) in [(Three, 1, 3), (Three, 7, 3), (Pairs, 15, 4)] {
        let mut w = World::new(form, row, n, (1 << n) - 1, "hides");
        w.stock(1);
        let (b, ask) = w.c.commit(&w.pool, 2).unwrap();
        let parts = w.each(&vec![ask; n], Keeper::commit);
        let (b, asks) = b.committed(&w.c, &parts).unwrap();
        let r = w.each(&asks, Keeper::open);
        let (take, k) = (b.opened(&mut w.c, &r).unwrap(), &w.ks[0]);
        let (g, pid, sd) = (&k.s.g, &k.pools[0].pid, &take[19..19 + SEED]);
        let token = h(form, b"token").part(&g.gid).part(pid).word(1).word(2).word(1).public();
        assert!(f::<SEED>(k.s.key(1), TAG, 0, &token).0[..] == *sd);
        let mut alone = r[0][..SEED].to_vec();
        r[0][SEED..].chunks(SEED).for_each(|gate| xor(&mut alone, gate));
        assert!(distinct(&[sd, &alone, &r[0][..SEED]]));
        let pads = |sd: &[u8]| crate::block::commitment(g, pid, 1, 2, 1, sd).1.unwrap().0.to_vec();
        let (own, other) = (pads(sd), pads(&alone));
        let equal = |a: &[u16], b: &[u16]| a.iter().zip(b).filter(|x| x.0 == x.1).count();
        assert!(equal(&own, &other) < 20 && equal(&own, &own[HALF_W..]) < 20);
    }
}

#[test]
fn the_key_of_the_common_mask_reads_the_pool_and_each_seed_outside_the_set() {
    let mut s = lab::deal(&lab::description(Three, 3, 3, 5, 0), "common").1.remove(0);
    assert!(s.common(&[0; 64], 7).0 != s.common(&[1; 64], 7).0);
    // Party 1 holds the seeds of the blocks of 2, 3, 4 and 5, in this order.
    for (at, counts) in [false, false, true, true].into_iter().enumerate() {
        let before = *s.common(&[0; 64], 7).0;
        s.seeds.0[32 * at + 31] ^= 1;
        assert_eq!(*s.common(&[0; 64], 7).0 != before, counts);
    }
}

#[test]
fn the_mask_of_a_seal_reads_all_requests_on_the_list() {
    let pb = |requests: [u8; 3]| requests.iter().fold([0; 64], |pb, &x| asked(&pb, &[x]));
    assert!(distinct(&[[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]].map(pb)));
    let mut w = world("asked");
    let (name, coin) = fresh(&mut w, 3);
    let asks = [ask_score(&name, 1, 0, &coin), ask_score(&name, 1, 1, &[0]), [&name[..], &[1, 0]].concat()];
    let mut due = w.ks[0].lists[0].d1;
    for (m, ask) in asks.iter().enumerate() {
        if m < 2 { w.ks[0].score(ask) } else { w.ks[0].release(ask) }.unwrap();
        due = asked(&due, ask);
        assert!(w.ks[0].lists[0].stage.pb == due);
    }
    let mask = |x: (u8, u16, u8)| sealing(&[x.0; 64], x.1, &[x.2; 32]).0.to_vec();
    assert!(distinct(&[(0, 1, 0), (1, 1, 0), (0, 2, 0), (0, 1, 1)].map(mask)));
}
