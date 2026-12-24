//! A loop that keeps only its last verdict, in the preparation of Freshet (crate freshet) with N = 4, T = 3 and f = 1.
//! A dealer encrypts points only to keys that their holders signed in round 2, and the loop in Joined::admit tests each join.
//! Party 1 is honest and absent. Party 2 and the coordinator are corrupt. They show each dealer a join of party 1 on a
//! key of their own, with zeros for a signature, before the true joins. So they hold two points of each line, and each seed.
//! The session then runs to its end among parties 2 to 4. The move reads messages and the seeds of party 2.
//! The judge takes a finalization of a block with no vote, under the card that the three parties signed.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;
use attacks_general::report;
use attacks_varve_freshet::key::signs;
use common::{FIRST, committee, message};
use freshet::prepare::deal::{Dealing, receive};
use freshet::prepare::shape::SEED;
use freshet::prepare::{Group, label};
use freshet::setting::{KEY_FIRST, KEY_SECOND};
use freshet::{Carded, SIG_LEN};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::ring::{add, from_signed, sub};
use range_keys::wire::seed_bytes;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Mutex;
use support::{DEAL, REFUSALS, Run, group, kem_seed, prepare, shape, split};

#[test]
fn an_unsigned_join_before_the_last() {
    let c = committee(4, Seeds::Fixed("flags"));
    let (g, own, planted) = (group(&c), Mutex::new(Vec::new()), fixed::<64>("flags/planted", 0));
    let keep = |_: &Group, i: usize, d: &mut Dealing| {
        if i == 2 {
            *own.lock().unwrap() = d.low[0].clone();
        }
    };
    let run = Run { present: vec![2, 3, 4], cheat: &keep, shifts: 4, ..Run::new(&c, shape(16, 16, 2, 1)) };
    let key = kem::public_key(kem::Set::MlKem1024, &planted);
    let join = [&label::key(&key).repeat(4), &key, &vec![0; SIG_LEN][..]].concat();
    let seen = Rc::new(RefCell::new((Vec::new(), vec![Vec::new(); 4])));
    let (log, mut meter) = (seen.clone(), Meter::new(4));
    meter.tamper(move |hop, m| {
        match (hop.step, hop.from_party) {
            (1, false) => log.borrow_mut().0 = m.clone(),
            (DEAL, false) => return Some([&[1], &m[1..4], &join, &m[4..]].concat()),
            (DEAL, true) => log.borrow_mut().1[hop.party] = m.clone(),
            _ => (),
        }
        Some(m)
    });
    let Ok(made) = prepare(&mut meter, &c, &run) else {
        let figures = format!("the dealers refuse {:?}", REFUSALS.take());
        return report("Freshet, an unsigned join", false, false, &figures);
    };
    let (lives, deals) = seen.take();
    let sid = label::session(&g.name(), &lives, &run.shape.encode());
    let zero = |i: usize| {
        let parts = split(&deals[i - 1], 6);
        let at = |l: usize, seed| {
            receive(&g, &run.shape, &sid, i, l, &parts[0][..g.header_len()], &parts[l + 1], &seed)
                .unwrap()
                .0
                .low
        };
        let (one, two) = (at(1, planted), at(2, kem_seed(&c, &sid, 2, i)));
        (0..one.len()).map(|k| sub(add(one[k], one[k]), two[k])).collect::<Vec<_>>()
    };
    let zeros = [own.lock().unwrap().clone(), zero(3), zero(4)];
    let lot = |i: usize, a: usize| {
        label::draw(&sid, i as u8, a, &seed_bytes(&zeros[i - 2], SEED * a), &KEY_FIRST, &KEY_SECOND).x1
    };
    // The key is the sum of one of two lots from each of two dealers.
    let carded = Carded::check(&c.setting, &c.members, 3, &made.card).unwrap();
    let sums =
        [(2, 3), (2, 4), (3, 4)].into_iter().flat_map(|(i, j)| (0..4).map(move |a| (i, a / 2, j, a % 2)));
    let sign = |&(i, a, j, b): &(usize, usize, usize, usize)| {
        let (x, y) = (lot(i, a), lot(j, b));
        let s1 = std::array::from_fn(|r| std::array::from_fn(|k| from_signed(x[r][k] + y[r][k])));
        signs(&carded, &s1, &message(FIRST, b"a block with no vote"))
    };
    let keys = sums.filter(sign).count();
    let holders = made.holdings.iter().flatten().count();
    report(
        "Freshet, an unsigned join",
        keys > 0,
        false,
        &format!("{holders} holders, {keys} of 12 sums sign"),
    );
}
