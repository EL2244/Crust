//! A stocked run, and a claim at a place that the test picks.
use super::common::Run;
use super::common::keys::keygen;
use harness::Meter;
use harness::seed::Seeds;
use ogive::Form::Three;
use ogive::{Form, Keeper, Next, Plan};

/// A key, a pool and one block of count attempts.
pub fn stocked(form: Form, row: u8, seeds: Seeds, count: u16) -> Run {
    let (t, n, team) = if form == Three { (2, 3, 0) } else { (3, 4, 3) };
    let mut meter = Meter::new(n);
    let w = keygen(&mut meter, form, row, t, n, team, seeds).unwrap();
    let mut run = Run::new(&mut meter, w, (1 << n) - 1, seeds).unwrap();
    run.pool(&mut meter, count, count).unwrap();
    run.stock(&mut meter, usize::from(count)).unwrap();
    run
}

/// One stage on all places of three signers. The coordinator then claims a pass at the place that claimed gives for
/// the first true pass. It returns this first pass, the replies, and whether each signer's seal opens.
pub fn claim(seeds: Seeds, count: u16, claimed: impl Fn(u8) -> u8) -> (u8, Vec<Vec<u8>>, Vec<bool>) {
    let mut run = stocked(Three, 1, seeds, count);
    let (all, did, gid) = (usize::from(count), *run.c.group().description_id(), *run.c.group().gid());
    let plan = Plan { places: all, first: all, later: 1, slots: 0 };
    let (s, ask) = run.c.list(&run.pools[0], run.approvers, plan, b"", b"m").unwrap();
    let ids: Vec<usize> = run.c.places().iter().map(|&i| usize::from(i) - 1).collect();
    let first = |i: usize, k: &mut Keeper| {
        let helps = run.approvers >> i & 1 == 0;
        if helps { k.help(&ask) } else { k.list(&ask, &did, &gid, i as u16 + 1, run.set, b"", b"m") }
    };
    let r: Vec<_> = ids.iter().map(|&i| first(i, &mut run.ks[i]).unwrap()).collect();
    let Next::Test(s, asks) = s.step(&mut run.c, &r).unwrap() else { panic!("a stage") };
    let r: Vec<_> = (0..3).map(|a| run.ks[ids[a]].score(&asks[a]).unwrap()).collect();
    let Next::Call(s, mut asks) = s.step(&mut run.c, &r).unwrap() else { panic!("a pass") };
    let (name, passed) = (s.name(), asks[0][16]);
    asks.iter_mut().for_each(|x| x[16] = claimed(passed));
    let r: Vec<_> = (0..3).map(|a| run.ks[ids[a]].release(&asks[a]).unwrap()).collect();
    // Each reply ends in two keys, one for the seal of each partner, in the order of the places.
    let key = |from: usize, to: usize| {
        let at = r[from].len() - 64 + 32 * (0..3).filter(|&a| a != from).position(|a| a == to).unwrap();
        r[from][at..at + 32].to_vec()
    };
    let seal = |a: usize| -> Vec<u8> {
        key((a + 1) % 3, a).iter().zip(key((a + 2) % 3, a)).map(|(x, y)| x ^ y).collect()
    };
    let opens = (0..3).map(|a| run.ks[ids[a]].reclaim(&[&name[..], &seal(a)].concat()).is_ok()).collect();
    (passed, r, opens)
}
