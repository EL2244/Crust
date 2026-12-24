//! Helpers that run unlike numbers of groups under one name of a batch, beside a coordinator that cuts or fills each
//! list to the length that its receiver expects. They stop at the first echo. The twin runs equal numbers and passes.
use gyre_helped::circuit::Attempts;
use gyre_helped::engine::{Helper, Step};
use gyre_helped::hash;
use gyre_helped::pack::Geometry;
use gyre_helped::shows::{Many, View};
use gyre_helped::wire::{Abort, Reader, Writer};

const TASK: [u8; 32] = [9; 32];

fn key(i: usize, j: usize) -> [u8; 32] {
    hash::short(b"gyre-helped/test", &[&[i.min(j) as u8, i.max(j) as u8]])
}

fn list(bytes: &[u8]) -> Vec<u32> {
    Reader::new(bytes).list(1 << 26).unwrap()
}

/// The list and the MAC for each helper in a routed reply.
fn routed(reply: &[u8], m: usize) -> Vec<(Vec<u32>, [u8; 32])> {
    let mut r = Reader::new(&reply[1..]);
    r.number(m).unwrap();
    (0..m).map(|_| (r.list(1 << 26).unwrap(), r.short().unwrap())).collect()
}

/// The next message for each helper. Said holds all shows of a phase so far, so that lanes are read cover by cover:
/// true lanes where all helpers spoke under a cover, and zeros elsewhere.
fn relay(geo: &Geometry, replies: &[Vec<u8>], said: &mut [Vec<u32>]) -> Vec<Vec<u8>> {
    let m = geo.m;
    let mut out = Vec::new();
    match replies[0][0] {
        1 => out = vec![replies.iter().flat_map(|r| r[1..].to_vec()).collect(); m],
        2 => {
            let parts: Vec<_> = replies.iter().map(|r| routed(r, m)).collect();
            for j in 0..m {
                let mut w = Writer::new();
                for i in 0..m {
                    // Helper j expects from i as many values as it sent to the helper at the same distance.
                    let mut values = parts[i][j].0.clone();
                    values.resize(parts[j][(2 * j + m - i) % m].0.len(), 0);
                    w.values(&values);
                    w.bytes(&parts[i][j].1);
                }
                out.push(w.finish());
            }
            said.iter_mut().for_each(|s| s.clear());
        }
        3 => {
            let from: Vec<usize> = said.iter().map(|s| s.len()).collect();
            (0..m).for_each(|i| said[i].extend(list(&replies[i][1..])));
            for j in 0..m {
                let mut lanes = Vec::new();
                for t in from[j]..said[j].len() {
                    let points: Option<Vec<u32>> = said.iter().map(|s| s.get(t).copied()).collect();
                    lanes.extend(points.map_or(vec![0; geo.k], |p| geo.lanes(&p)));
                }
                let mut w = Writer::new();
                w.values(&lanes);
                out.push(w.finish());
            }
        }
        _ => {
            let mut w = Writer::new();
            w.number(m);
            replies.iter().for_each(|r| w.values(&list(&r[1..])));
            out = vec![w.finish(); m];
        }
    }
    out
}

/// Runs a batch to its pass or its first refusals. Gives each helper's last step and result, and whether it gives
/// out its program.
fn run((m, h, k): (usize, usize, usize), counts: &[usize]) -> Vec<(Step, Result<(), Abort>, bool)> {
    let geo = Geometry::new(m, h, k).unwrap();
    let a = mldsa::sample::expand_a(mldsa::Set::MlDsa65, &[5; 32]);
    let helper = |i: usize| {
        let groups = (0..counts[i]).map(|_| Attempts::new(View::of(geo.to_points[i].clone()), &a)).collect();
        let keys = (0..m).map(|j| key(i, j)).collect();
        Helper::new(&geo, i, keys, [1; 64], TASK, &[i as u8; 32], Many::of(groups))
    };
    let mut helpers: Vec<_> = (0..m).map(helper).collect();
    let (mut due, mut said) = (vec![TASK.to_vec(); m], vec![Vec::new(); m]);
    loop {
        let steps: Vec<Step> = helpers.iter().map(|x| x.step()).collect();
        let replies: Vec<_> = (0..m).map(|i| helpers[i].round(&geo, &due[i])).collect();
        if replies.iter().any(|r| r.is_err()) || helpers[0].step() == Step::Passed {
            assert!(helpers.iter().all(|x| x.rid() == helpers[0].rid()), "the helpers hold one name");
            let ended = |i: usize| replies[i].as_ref().map(|_| ()).map_err(|e| *e);
            return (0..m).map(|i| (steps[i], ended(i), helpers[i].program().is_some())).collect();
        }
        let replies: Vec<Vec<u8>> = replies.into_iter().map(|r| r.unwrap()).collect();
        due = relay(&geo, &replies, &mut said);
    }
}

#[test]
fn unlike_numbers_of_groups_stop_at_the_first_echo() {
    for cell in [(3, 1, 1), (5, 1, 2)] {
        let m = cell.0;
        assert_eq!(run(cell, &vec![1; m]), vec![(Step::Last, Ok(()), true); m]);
        for (most, last) in [(1, 2), (2, 1)] {
            let mut counts = vec![most; m];
            counts[m - 1] = last;
            assert_eq!(run(cell, &counts), vec![(Step::Echo, Err(Abort::Echo), false); m], "{counts:?}");
        }
    }
}
