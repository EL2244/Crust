//! The validator against the toy chain and plain hashing, and on blocks that break a rule.

use prime_native::test_words::TestWords;
use prime_native::traffic::{stamp, Payment};
use prime_native::validator::{Refusal, Statement, Validator, EPOCH, HOLD};
use prime_native::window::{EpochSet, Scatter};
use prime_native::Word;
use prime_rows::gadgets::{hx, name, nw, sorted, ACT, FIRST, WD};
use prime_rows::history::Chain;

const KEY: Scatter = Scatter([11, 1 << 50, 77, 3, 0x9e3779b97f4a7c15, 0xbf58476d1ce4e5b9]);

fn bundle_word(p: &Payment, epoch: u64) -> Word {
    let action = p.rk.iter().zip(&p.pairs).map(|(rk, t)| hx("dg", &[rk, &p.txid, &sorted(t.to_vec()).concat()]));
    let approval = p.rk.iter().map(|rk| hx("au", &[rk, &p.sighash]));
    let fee = hx("fee", &[&p.fee_cap, &nw(p.fee), &p.change, &nw(p.balance as u64), &nw(epoch), &p.txid]);
    let cap = hx("af", &[&p.fee_cap, &p.sighash]);
    hx("wd", &[&name(ACT, &sorted(action.chain(approval).chain([fee, cap]).collect()))])
}

fn payments(source: &mut TestWords, sizes: &[usize]) -> Vec<Payment> {
    sizes.iter().map(|&n| Payment::new(source, n)).collect()
}

/// A validator just past the hold of its first epoch.
fn started() -> Validator {
    let mut v = Validator::new(FIRST, 1 << 40, KEY, 100);
    (0..HOLD).for_each(|_| assert!(v.accept(&[]).is_ok()));
    v
}

#[test]
fn anchors_and_statements_match_the_toy_chain() {
    let (mut v, mut chain, mut source) = (started(), Chain::new(), TestWords::new(0, 0));
    (0..HOLD).for_each(|_| chain.block(vec![]));
    let mut anchor = (v.anchor(), FIRST);
    while v.height() < 2 * EPOCH + 20 {
        let sizes: &[&[usize]] = match v.height() % 1024 {
            3 => &[&[4; 910], &[0, 1, 7, 8, 300]],
            4 => &[&[4095]],
            20 | 1023 => &[&[4, 4, 2], &[0]],
            _ => &[],
        };
        let stamps: Vec<Vec<Payment>> = sizes.iter().map(|s| payments(&mut source, s)).collect();
        let block: Vec<_> = stamps.iter().map(|p| stamp(anchor.0, p)).collect();
        let statement = |p: &Vec<Payment>| Statement {
            anchor: anchor.0,
            bundles: name(WD, &sorted(p.iter().map(|p| bundle_word(p, anchor.1)).collect())),
        };
        assert_eq!(v.accept(&block), Ok(stamps.iter().map(statement).collect()));
        chain.block(stamps.iter().map(|s| s.iter().flat_map(Payment::tachygrams).collect()).collect());
        if v.height() % EPOCH != 0 {
            assert_eq!(v.anchor(), chain.a);
        }
        if v.height() % EPOCH == 30 {
            anchor = (v.anchor(), v.epoch());
        }
    }
}

#[test]
fn broken_blocks_are_refused_and_leave_no_trace() {
    let (mut v, mut source) = (started(), TestWords::new(0, 0));
    let anchor = v.anchor();
    let old = payments(&mut source, &[4, 4]);
    assert!(v.accept(&[stamp(anchor, &old)]).is_ok());
    let good = payments(&mut source, &[4; 40]);
    let mut refuse = |why: Refusal, edit: &dyn Fn(&mut Vec<Payment>)| {
        let mut p = good.clone();
        edit(&mut p);
        let before = (v.anchor(), v.window_bytes().0);
        assert_eq!(v.accept(&[stamp(anchor, &p[..20]), stamp(anchor, &p[20..])]), Err(why));
        assert_eq!(before, (v.anchor(), v.window_bytes().0));
    };
    refuse(Refusal::Format, &|p| p[3].rk.swap(0, 1));
    refuse(Refusal::Format, &|p| p[3].rk[1] = p[3].rk[0]);
    refuse(Refusal::Format, &|p| p[3].fee = 1 << 51);
    refuse(Refusal::Format, &|p| p[3].balance = -(1 << 51));
    refuse(Refusal::Format, &|p| p[3].pairs.truncate(3));
    refuse(Refusal::NothingUsedUp, &|p| p[3].fee = 0);
    refuse(Refusal::NothingUsedUp, &|p| p[3].balance = -21);
    refuse(Refusal::Cover, &|p| p[30].txid = p[3].txid);
    refuse(Refusal::StampContents, &|p| p[4].rk = p[3].rk.clone());
    refuse(Refusal::StampContents, &|p| p[4].fee_cap = p[3].fee_cap);
    refuse(Refusal::StampContents, &|p| p[4].change = p[3].pairs[0][1]);
    refuse(Refusal::StampContents, &|p| p[4].change = [0; 4]);
    refuse(Refusal::Window, &|p| p[39].change = p[3].pairs[0][1]);
    refuse(Refusal::Window, &|p| p[39].change = old[1].pairs[2][0]);
    refuse(Refusal::Balance, &|p| p[39].balance = 1 << 41);
    refuse(Refusal::Format, &|p| (p[3].rk, p[3].pairs, p[3].balance) = (vec![], vec![], 1));
    for (at, bytes) in [(0, &[0][..]), (0, &[3]), (9, &[253, 4, 0])] {
        let mut edited = stamp(anchor, &good);
        edited.covered[0].body.splice(at..at + 1, bytes.iter().copied());
        assert_eq!(v.accept(&[edited]), Err(Refusal::Format));
    }
    assert_eq!(v.accept(&[stamp(anchor, &[])]), Err(Refusal::StampContents));
    assert_eq!(v.accept(&[stamp(anchor, &payments(&mut source, &[4096]))]), Err(Refusal::Format));
    let mut block = |sizes: &[usize]| -> Vec<_> {
        payments(&mut source, sizes).chunks(1).map(|p| stamp(anchor, p)).collect()
    };
    let full = |rest: usize| [vec![4095; 16], vec![0; rest]].concat();
    assert_eq!(v.accept(&block(&[0; 255])), Err(Refusal::Cover));
    assert_eq!(v.accept(&block(&full(16))), Err(Refusal::Cover));
    assert!(v.accept(&block(&[0; 254])).is_ok() && v.accept(&block(&full(15))).is_ok());
    let mut misnamed = stamp(anchor, &good);
    misnamed.name[1] ^= 1;
    assert_eq!(v.accept(&[misnamed]), Err(Refusal::StampContents));
    assert_eq!(v.accept(&[stamp([9; 4], &good)]), Err(Refusal::Anchor));
    let mut trailing = stamp(anchor, &good);
    trailing.covered[0].body.push(0);
    assert_eq!(v.accept(&[trailing]), Err(Refusal::Format));
    let large = payments(&mut source, &[4; 911]);
    assert_eq!(v.accept(&[stamp(anchor, &large)]), Err(Refusal::StampContents));
    let mut same_cap = good.clone();
    same_cap[4].fee_cap = same_cap[3].fee_cap;
    same_cap[4].fee = 21;
    assert!(v.accept(&[stamp(anchor, &same_cap)]).is_ok());
}

#[test]
fn the_window_spans_two_epochs() {
    let (mut v, mut source) = (started(), TestWords::new(0, 0));
    let first = v.anchor();
    let spent = payments(&mut source, &[4]);
    assert!(v.accept(&[stamp(first, &spent)]).is_ok());
    let skip_to = |v: &mut Validator, height| while v.height() < height {
        assert!(v.accept(&[]).is_ok());
    };
    skip_to(&mut v, EPOCH + HOLD - 1);
    let entry = v.anchor();
    assert_eq!(v.accept(&[stamp(entry, &payments(&mut source, &[4]))]), Err(Refusal::Anchor));
    assert_eq!(v.accept(&[stamp(first, &spent)]), Err(Refusal::Window));
    skip_to(&mut v, 2 * EPOCH);
    assert_eq!(v.accept(&[stamp(first, &payments(&mut source, &[4]))]), Err(Refusal::Anchor));
    assert!(v.accept(&[stamp(entry, &spent)]).is_ok());
}

#[test]
fn the_pool_can_be_emptied_once() {
    let (mut v, mut source) = (started(), TestWords::new(0, 0));
    let (anchor, mut all) = (v.anchor(), payments(&mut source, &[4]));
    all[0].balance = (1 << 40) - 20;
    assert!(v.accept(&[stamp(anchor, &all)]).is_ok());
    assert_eq!(v.accept(&[stamp(anchor, &payments(&mut source, &[4]))]), Err(Refusal::Balance));
}

#[test]
fn a_set_grows_and_shrinks() {
    let words = TestWords::new(0, 60).words(20_000);
    let mut set = EpochSet::new(KEY, 0, words.len());
    assert!(words.iter().all(|w| set.insert(w, KEY.hash(w))));
    assert!(words.iter().all(|w| !set.insert(w, KEY.hash(w))));
    set.truncate(5000);
    for (i, w) in words.iter().enumerate() {
        assert_eq!(set.contains(w, KEY.hash(w)), i < 5000);
    }
}
