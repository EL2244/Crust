//! The form of a key, and the plain kind at 228 bits.
#[allow(dead_code)]
mod common;
use common::keys::{Listed, REDUCED};
use common::run::{self, Counts, Desk, SMALL};
use glaze_joined::form::{BOUND, Form, LATE, PLAIN, WIDE};
use glaze_joined::keys::{self, List, Load};
use glaze_joined::pool::{self, Pool, Request};
use glaze_joined::sign::{Abort, Signer};
use glaze_joined::{coordinator, install, rows};
use harness::hostile::{Watch, campaign};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};

#[global_allocator]
static WATCH: Watch = Watch;

const AT_228: Form = Form { kind: PLAIN, level: 228 };
const SEEDS: Seeds = Seeds::Fixed("glaze-joined/wide");

#[test]
fn five_of_five_signs_and_the_bytes_are_those_of_the_specification() {
    let (group, keys) = common::keys::quick_in(AT_228, SMALL, 3, 1);
    let (ready, public) = pool::dealt(&group, &keys, 8, &[5; 32], &|_| {}).expect("a pool");
    let mut signers = run::signers(&group, keys, ready);
    let (mut meter, mut c, mut next, mut made) = (Meter::new(5), Counts::default(), 0, 0);
    while let Ok(sig) = run::sign(&mut meter, &group, &mut signers, &public, &mut next, b"m", SEEDS, &mut c) {
        meter.signed_stock(&group.public.pk, &[], b"m", &sig);
        made += 1;
    }
    assert!(made >= 2 && next == 8, "{made}");
    let all = |f: &dyn Fn(Phase) -> u64| f(Phase::Offline) + f(Phase::Online);
    let sent = all(&|p| meter.of(p).sent.iter().sum());
    let received = all(&|p| meter.of(p).received.iter().sum());
    assert_eq!(sent, 5 * c.blocks * (128 + 2 * 2816 + 11) + c.proof_bytes + 5 * c.calls * 4480);
    let call = 14 + 2816 + 64 + 320 + 28 + 12 + 110;
    assert_eq!(
        received,
        5 * c.blocks * (100 + 128) + 5 * c.calls * call + 4 * (c.proof_bytes - 20 * c.proofs)
    );
    let nodes = c.proof_bytes - c.proofs * (22 + 64 + WIDE.proof_front() as u64);
    assert!(nodes.is_multiple_of(64) && nodes <= c.proofs * 240 * 64);
}

#[test]
fn the_engines_coins_sign_and_so_do_larger_rows() {
    let (group, keys) = common::keys::quick_in(AT_228, SMALL, 4, 1);
    assert_eq!(Request::new(&group, &keys[0].set, 3).setting().entry(), 64 * 4 + 64);
    run::whole::<Lattice>(&mut Meter::new(5), &group, keys, 3, SEEDS).expect("signed");
    for number in [211, 223] {
        let (group, keys) = common::keys::quick_in(AT_228, number, 4, 4);
        run::whole::<Plain>(&mut Meter::new(7), &group, keys, 3, SEEDS).expect("signed");
    }
}

#[test]
fn a_false_score_is_refused_and_a_true_one_is_answered() {
    let slack = rows::row(SMALL).expect("a row").slack;
    assert_eq!(Desk::formed(AT_228, 5, 2, 1, "wide").cheated(2 * slack), [Some(Abort::Proof); 4]);
    assert_eq!(Desk::formed(AT_228, 5, 2, 1, "wide").cheated(0), [None; 4]);
}

/// The last byte of a seed of the pads counts, and a false opening in the engine's first toss ends the pool.
#[test]
fn the_last_byte_of_each_long_secret_counts() {
    let mut d = Desk::formed(AT_228, 5, 2, 1, "wide");
    let (group, public, committed) = (d.group.clone(), d.pool.clone(), d.commit(0));
    let mut block = coordinator::Block::new(&group, &public, 0, &committed).expect("sums");
    let request = block.reveal_request();
    let mut seeds = d.all(|s| run::reveal(s, &request, b"m")).expect("seeds");
    assert!(seeds.iter().all(|s| s.len() == 64 && s[32..] != [0; 32]));
    seeds[1][63] ^= 1;
    assert!(!block.take_seeds(b"m", &seeds));
    seeds[1][63] ^= 1;
    assert!(block.take_seeds(b"m", &seeds));
    let request = block.score_request((0..2).map(|k| block.steer(k)).collect());
    d.score(&mut block, &request);
    let (call, at) = (block.prove_request(0), 14 + 2816 + 64 + 64 * 2 - 1);
    let mut changed = call.clone();
    changed[at] ^= 1;
    assert_eq!(d.signers[0].prove(&changed, &[9; 32]).err(), Some(Abort::Coordinator));
    assert!(d.signers[2].prove(&call, &[9; 32]).is_ok());
    let (group, keys) = common::keys::quick_in(AT_228, SMALL, 4, 1);
    let (request, mut crs) = (Request::new(&group, &keys[0].set, 1), Crs::new());
    request.expand(&mut crs).expect("a layout");
    for flip in [0, 1] {
        let mut change = |_, sent: &[Vec<u8>], replies: &mut [Vec<u8>]| {
            if sent[0].len() == 64 + 4 * 32 && replies[0].len() == 5 * 64 + 4 * 32 {
                replies.iter_mut().for_each(|r| r[127] ^= flip);
            }
        };
        let mut meter = Meter::new(5);
        meter.begin(Phase::Offline);
        let made = common::pool::changed::<Plain>(&mut meter, &crs, &keys, &request, SEEDS, 1, &mut change);
        assert_eq!(made.is_ok(), flip == 0);
    }
}

/// A key serves its own form alone, and the plain calls serve no key of the bound or the late kind.
#[test]
fn a_key_serves_its_own_form() {
    let forms = [Form::PLAIN, AT_228, Form { kind: BOUND, level: 192 }, Form { kind: LATE, level: 228 }];
    let key = Listed::passing(&[SMALL], 0, 1).under_reduced();
    let (g, mut unit) = (glaze::session::key_name(&key.public()), vec![0u8; REDUCED.len()]);
    unit[618_304] = 1;
    for form in forms {
        // One key under the list of each form: its entries load under that list alone.
        let mut own = Listed::passing(&[SMALL], 0, 1).under_reduced();
        own.list = List::formed(form, &[SMALL], &[31]).expect("a list");
        for other in forms {
            let list = List::formed(other, &[SMALL], &[31]).expect("a list");
            let loaded = keys::load(&g, &list, own.entries(SMALL).expect("entries").remove(1));
            assert_eq!(loaded.err(), (form != other).then_some(Load::Unlisted));
            let checked = keys::checked(&g, &list, own.entries(SMALL).expect("entries").remove(1));
            assert_eq!(checked.err(), (form != other).then_some(Load::Unlisted));
            // An entry that names the other form falsely fails at its digest.
            let mut renamed = own.entries(SMALL).expect("entries").remove(1);
            renamed.form = other;
            assert_eq!(keys::load(&g, &list, renamed).err(), (form != other).then_some(Load::Damaged));
            // A pass serves the form for which it was kept: this file fails the test.
            let kept = own.assumed(SMALL, &unit);
            let tables = install::install(&own.public(), &list, SMALL, &unit, kept);
            assert_eq!(tables.map(|t| Some(t.passed()) == kept).ok(), (form == other).then_some(true));
            assert_eq!(
                list.serves(&rows::formed(SMALL, form).expect("a row"), &[0, 1, 2, 3, 4]),
                form == other
            );
        }
        // A pass serves the file for which it was kept.
        let with = |kept| install::install(&own.public(), &own.list, SMALL, &unit, kept).is_ok();
        assert!(with(own.assumed(SMALL, &unit)) && !with(own.assumed(SMALL, REDUCED)));
        let group =
            std::sync::Arc::new(own.group(SMALL, REDUCED, own.assumed(SMALL, REDUCED)).expect("a group"));
        let plain = key.group(SMALL, REDUCED, key.assumed(SMALL, REDUCED)).expect("a group");
        assert_eq!(group.name == plain.name, form == Form::PLAIN);
        assert_eq!(key.keys(SMALL)[0].serves(&group), form == Form::PLAIN);
        let (request, mut crs) = (Request::new(&group, &[0, 1, 2, 3, 4], 1), Crs::new());
        request.expand(&mut crs).expect("a layout");
        let task = Pool::<Plain>::coordinator(&request).expect("a task").1;
        let starts = |k: &keys::Key| Pool::<Plain>::party(&crs, k, &request, &task, 1, &[3; 64]).is_ok();
        assert_eq!(starts(&own.keys(SMALL)[0]), form.kind == PLAIN);
        assert_eq!(starts(&key.keys(SMALL)[0]), form == Form::PLAIN);
        let mut ready = pool::dealt(&group, &own.keys(SMALL), 1, &[1; 32], &|_| {}).expect("a pool").0;
        let taken = Signer::new(group.clone(), own.keys(SMALL).remove(0)).take(ready.remove(0));
        assert_eq!(taken.err(), (form.kind != PLAIN).then_some(Abort::Key));
    }
    assert!(List::formed(Form { kind: 4, level: 228 }, &[SMALL], &[]).is_none());
    let seed = |form| {
        let mut out = [0; 64];
        List::formed(form, &[SMALL], &[]).expect("a list").seed(&[1; 32], &mut out);
        out
    };
    assert!((1..4).all(|i| seed(forms[i]) != seed(forms[i - 1])));
}

#[test]
fn each_change_in_signing_is_refused_or_borne() {
    let key = Listed::passing_in(AT_228, &[SMALL], 0, 1).under_reduced();
    let group = std::sync::Arc::new(key.group(SMALL, REDUCED, key.assumed(SMALL, REDUCED)).expect("a group"));
    let play = |meter: &mut Meter, seeds| run::short(meter, &group, key.keys(SMALL), seeds);
    campaign(|| Meter::new(5), play).assert_clean();
}
