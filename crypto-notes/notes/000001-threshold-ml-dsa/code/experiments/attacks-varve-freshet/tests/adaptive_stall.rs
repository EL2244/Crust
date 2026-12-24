//! The stall of Table 3 in proofs/adaptive-seed.md. The deadline is a duty of the host, which drops the member.
#[path = "shared/adaptive.rs"]
mod adaptive;
#[path = "../../../varve-keys/tests/common/mod.rs"]
mod common;
#[path = "shared/memory.rs"]
mod memory;
#[path = "shared/rules.rs"]
mod shared;

use adaptive::*;
use attacks_varve_freshet::outcome;
use memory::within;
use shared::*;
use varve::deal::ROWS;
use varve::setup::COIN;
use varve::source::Source;
use varve::{Member, count, ext, field, log};

/// The last f parties are corrupt. The first f are held after their statements, while the others finish and all make
/// the keys. A host keeps its held member alive through this phase, up to the deadline. Then the disk of party 1 is
/// read, and the heap that its calls in the session took. The thief looks there for its seed and for its points.
fn stall(n: usize, deadline: bool) -> String {
    let w = world(n);
    let (s, f) = (&w.setup, w.setup.f);
    let corrupt = Corrupt(&w, span(n - f + 1, n));
    let mut first = within(1, || Member::at(s, w.of(1), 1, &w.fresh[0]).unwrap());
    let (mut rest, mut held) = (Branch::new(&w, &span(f + 1, n)), Branch::new(&w, &span(2, f)));
    let mut rounds = vec![Posts::new()];
    for _ in 0..3 {
        let last = rounds.last().unwrap();
        let mut posts = round(&w, &mut [&mut rest, &mut held], last);
        posts[0] = within(1, || first.round(s, w.of(1), &log::deliver(last, 1)).unwrap());
        rounds.push(posts);
    }
    let signed = rest.end(&w, rounds[3].clone());
    let (table, mut carried) = (rest.table(s).unwrap(), carries(n, &mut [&mut rest, &mut held]));
    assert!(rest.live().all(|m| m.erased()) && rest.certified(s, &signed));
    carried[0] = first.take_carry();
    let made = phase(&w, &table, carried);
    let alive = (!deadline).then_some(first);

    let (heap, frame) = (memory::read(1), frame_of(s, &rounds[1]));
    let mut loot = Loot::new(s, &frame, &rounds[2]);
    corrupt.1.iter().for_each(|&j| loot.seed(&corrupt.seed(j)));
    let len = s.plan.pairs_len() + COIN;
    let sized = heap.iter().filter(|block| (2 * len..=2 * (len + ROWS)).contains(&block.len()));
    let values = |block: &Vec<u8>| {
        block.as_chunks().0[..len].iter().map(|&x| u16::from_le_bytes(x)).collect::<Vec<_>>()
    };
    let in_range = |v: &Vec<u16>| v.iter().all(|&x| (x as u32) < field::P);
    sized.map(values).filter(in_range).for_each(|v| loot.guess(&table, 1, &v));
    let by_points = loot.points(&table, 1).len() - f;
    let seeds = memory::keys(&heap).into_iter().map(|key| Source::new(&key, 1, &s.sid));
    let seed = seeds.into_iter().find(|seed| ext::kem_key(&count::kem_seed(seed)) == frame.keys[0]);
    seed.iter().for_each(|seed| loot.seed(seed));
    drop(alive);
    memory::release();

    let joins = list(s, &rounds[1]);
    let points = |u| joined(lasting(&w, &[1], &table, &joins, u), loot.points(&table, u));
    format!(
        "N = {n}, corrupt {f}, deadline: {}: seed found: {}, dealings opened by points {by_points}, {}, {}",
        yes(deadline),
        yes(seed.is_some()),
        gains(&w, &table, &joins, points),
        sealed(s, &made, points(KEYED))
    )
}

#[test]
fn one_read_of_a_stalled_member() {
    outcome("varve-stall", &[4, 5, 7, 10].map(|n| [true, false].map(|deadline| stall(n, deadline))).concat());
}
