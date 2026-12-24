//! A guard on repeats that keeps only its last verdict, in the preparation of Freshet (crate freshet) with N = 4 and f = 1.
//! Plan::decode tests that the passing dealers are distinct, so that the f + 1 lots of a nonce come from f + 1 dealers.
//! Party 2 and the coordinator are corrupt, and the plan lists party 2 at the first two places. Party 2 then knows the
//! first nonce, and the finalization of the first view gives s1. The move reads messages and the seeds of party 2.
//! The judge takes a finalization of a block with no vote, under the card that the parties signed.
#[path = "../../../freshet/tests/common/mod.rs"]
mod common;
#[path = "../../../freshet/tests/support/mod.rs"]
mod support;
use attacks_general::report;
use attacks_varve_freshet::key::{divided, signs};
use common::{FIRST, committee, finalize, message, notarize, open};
use freshet::SALT_LEN;
use freshet::prepare::coordinator::TWICE;
use freshet::prepare::deal::Dealing;
use freshet::prepare::shape::SEED;
use freshet::prepare::{Group, label, lot};
use freshet::setting::NONCE_FIRST;
use freshet::table::ENTRY_LEN;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set::MlDsa65;
use mldsa::ring::{from_signed, sub_assign};
use nilas::vector::rotate;
use range_keys::wire::seed_bytes;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Mutex;
use std::sync::atomic::Ordering;
use support::{DEAL, ECHO, REFUSALS, Run, group, prepare, shape, split};

#[test]
fn a_dealer_at_two_places() {
    TWICE.store(2, Ordering::Relaxed);
    let c = committee(4, Seeds::Fixed("flags"));
    let (g, own) = (group(&c), Mutex::new(Vec::new()));
    let keep = |_: &Group, i: usize, d: &mut Dealing| {
        if i == 2 {
            *own.lock().unwrap() = d.low[0].clone();
        }
    };
    let run = Run { cheat: &keep, shifts: 4, ..Run::new(&c, shape(16, 16, 2, 1)) };
    // The last request of each step, and the replies of round 3.
    let seen = Rc::new(RefCell::new((vec![Vec::new(); 10], Vec::new())));
    let (log, mut meter) = (seen.clone(), Meter::new(4));
    meter.tamper(move |hop, m| {
        match (hop.step, hop.from_party) {
            (DEAL, true) => log.borrow_mut().1.push(m.clone()),
            (step, false) => log.borrow_mut().0[step] = m.clone(),
            _ => (),
        }
        Some(m)
    });
    let Ok(made) = prepare(&mut meter, &c, &run) else {
        let figures = format!("the parties refuse {:?}", REFUSALS.take());
        return report("Freshet, a dealer listed twice", false, false, &figures);
    };
    let (mut s, m) = (made.session(&c).0, message(FIRST, b"a block"));
    let opened = open(&c, &m, &notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0);
    let signature = finalize(&c, &mut s, &m, &opened, &c.all(), |_, _| ()).unwrap().bytes.split_off(SALT_LEN);
    let (asked, deals) = seen.take();
    let sid = label::session(&g.name(), &asked[1], &run.shape.encode());
    let header = |(i, deal): (u8, &Vec<u8>)| label::header(&sid, i, &split(deal, 1)[0][..g.header_len()]);
    let deal = label::deal(&sid, &asked[ECHO], &(1..).zip(&deals).flat_map(header).collect::<Vec<_>>());
    let a = lot::sort(&g, &run.shape, &deal, 2).kept[0];
    let seed = seed_bytes(&own.lock().unwrap(), SEED * a);
    let y =
        label::draw(&sid, 2, a, &seed, &NONCE_FIRST, &c.setting.nonce_second).x1.map(|p| p.map(from_signed));
    // The table starts with the digest of the plan, and the first entry holds the number of its nonce and then its shift.
    let (plan, entry) = (&s.table.bytes()[..64], &s.table.bytes()[s.table.bytes().len() - 16 * ENTRY_LEN..]);
    let (mut z, mut one, shift) = ([[0; 256]; 5], [0; 256], u16::from_be_bytes([entry[4], entry[5]]));
    assert!(mldsa::encode::sig_decode(MlDsa65, &signature, &mut z, &mut [[false; 256]; 6]));
    for spin in label::spins(plan.try_into().unwrap(), 0, 2) {
        (0..5).for_each(|r| sub_assign(&mut z[r], &rotate(&y[r], spin)));
    }
    one[0] = 1;
    sub_assign(&mut z[0], &rotate(&one, shift % 512));
    sub_assign(&mut z[1], &rotate(&one, shift / 512));
    let s1 = divided(z.as_flattened(), &mldsa::sample::challenge(MlDsa65, &signature[..48])).unwrap();
    let forged =
        signs(&s.carded, s1.as_chunks().0.try_into().unwrap(), &message(FIRST + 1, b"a block with no vote"));
    report(
        "Freshet, a dealer listed twice",
        forged,
        false,
        &format!("s1 from one finalization signs: {forged}"),
    );
}
