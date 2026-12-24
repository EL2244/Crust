//! Three runs for the check of secrets (code/ct.sh), one for each format and one on a centred row: a dealt key, then one block of two attempts (one on the centred row)
//! through every step, with real proofs. The harness marks each seed secret, so the keys, the coins and each call's
//! fresh bytes are secret, and it opens each message that a signer sends.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze::centred::{self, Passed};
use glaze::list::{self, List};
use glaze::params::{self, Format, Row};
use glaze::session::{self, Group, Key, Signer};
use glaze::{dealer, key};
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

fn run(row: Row, absent: usize) {
    let seeds = Seeds::Fixed("glaze/ct");
    let (group, mut keys) = (0..8)
        .find_map(|s| dealer::deal_for(row, glaze_proof::Params::level192(), &seeds.get("deal", 0, s)).ok())
        .expect("a key passes its check");
    let mut group = Arc::into_inner(group).expect("one owner");
    *group.parts().per_block = 2;
    // A party with no list forms its values from what the dealer handed out.
    let t = &keys[0].tested;
    let half = zeroize::Zeroizing::new(core::array::from_fn(|i| t.kappa[i]));
    let rest = key::Rest { x: t.rest.x.clone(), scale: 1 };
    key::passes(&row, group.derived(), &rest).expect("a dealt rest passes");
    let taken = key::from_dealer(&row, group.derived(), rest, &half, t.variances, t.bound, list::VERSION);
    keys[0].tested = taken.expect("a dealt key is taken");
    // With absent parties the signers hold their shares on a scale, as the keys of T of N do.
    group.parts().row.n += absent;
    let scale = list::scale(group.row());
    for k in keys.iter_mut().filter(|_| absent > 0) {
        let scaled: Vec<[i64; 256]> = k.share.iter().map(|p| p.map(|x| scale * x)).collect();
        let rest = key::Rest { x: scaled.clone(), scale };
        k.tested = key::test(group.row(), group.derived(), rest).expect("the same rest passes");
        zeroize::Zeroize::zeroize(&mut k.share);
        (k.share, k.scale) = (scaled, scale);
        let mut pairs = vec![[0; 32]; group.row().n];
        pairs[..row.n].copy_from_slice(&k.pairs);
        zeroize::Zeroize::zeroize(&mut k.pairs);
        k.pairs = pairs;
    }
    sign(group, keys);
}

/// A key with a list: the check in integers at the deal and again at each load, and a pool on the centred row.
fn run_centred() {
    let (seeds, proof) = (Seeds::Fixed("glaze/ct"), glaze_proof::Params::level192());
    let list = List::new(&list::row(17).expect("a row"), &[17], &[]).expect("a list");
    let (public, mut entries) = (0..8)
        .find_map(|s| dealer::deal_listed(&list, proof, &seeds.get("deal", 0, s)).ok())
        .expect("a key passes its check");
    let name = session::key_name(&public);
    let keys = entries.remove(0).into_iter().map(|e| list::load(&name, &list, e).expect("loads")).collect();
    // The file of another matrix steers badly, so the run ends with no signature after each step of the signers.
    let passed = Passed { row: 17, bd: centred::digest(&public.rho, common::REDUCED), pd: [0; 64] };
    let tables = centred::install(&public, &list, 17, common::REDUCED, Some(passed)).expect("installed");
    let group = dealer::group_listed(17, proof, public, None, Some(tables)).expect("a group");
    let mut group = Arc::into_inner(group).expect("one owner");
    *group.parts().per_block = 1;
    sign(group, keys);
}

fn sign(group: Group, keys: Vec<Key>) {
    let (row, t, seeds) = (*group.row(), group.row().t, Seeds::Fixed("glaze/ct"));
    let group = Arc::new(group);
    let mut signers: Vec<Signer> = keys.into_iter().map(|k| Signer::new(group.clone(), k)).collect();
    let pass = common::into_window;
    let (mut meter, set): (Meter, Vec<usize>) = (Meter::new(t), (0..t).collect());
    // After a block with no pick or a failed format the next pool runs. A failed format ends a centred run.
    for pool in 0..8 {
        let pre = common::prepare_changed(&mut meter, &group, &mut signers, &set, 1, seeds, pool, &pass)
            .expect("a pool");
        let (mut counts, m) = (common::Counts::default(), b"a message");
        let (g, s) = (&group, &mut signers);
        match common::sign_counting(&mut meter, g, s, &set, &pre, &mut 0, m, seeds, pool, &mut counts) {
            Ok(sig) => {
                harness::stock::assert_verifies(&group.public().pk, &[], b"a message", &sig);
                return println!(
                    "{}: a signature from pool {pool} passes the stock verifiers",
                    row.format.name()
                );
            }
            Err(common::Fail::Exhausted) if row.centred() && counts.passes == 1 => {
                return println!("the centred row ran each step");
            }
            Err(common::Fail::Exhausted) => {}
            Err(why) => panic!("{why:?}"),
        }
    }
    panic!("no signature");
}

fn main() {
    run(params::row(8, 8).expect("a row"), 0);
    run(params::find(Format::MlDsa87, 5, 5, 5, params::WIDTHS_RIME_87, 11).expect("a row"), 2);
    run_centred();
}
