//! Signing in the joined form on a generated key.
use crate::common::Made;
use glaze::centred;
use glaze_joined::keys::{Group, Key};
use glaze_joined::sign::Signer;
use glaze_joined::{install, pool};
use glaze_keygen::Alone;
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

#[allow(dead_code)]
#[path = "../../../joined/tests/common/mod.rs"]
pub mod steps;

/// The tables of a file that centres nothing, with a pass that was not run. Any file is safe.
pub fn blank(made: &Made, row: u8) -> Result<install::Installed, centred::Refused> {
    let (public, mut file) = (made.record.public(), vec![0; centred::FILE_BYTES]);
    // The first coefficient of the short vector v0, after the three tables.
    file[618_304] = 1;
    let list = made.record.list().joined().expect("version 2");
    let listed = list.row(row).ok_or(centred::Refused::Row)?;
    let bd = install::kept_digest(&listed, &centred::digest(&public.rho, &file));
    install::install(&public, list, row, &file, Some(centred::Passed { row, bd, pd: [0; 64] }))
}

/// The group under that file, with blocks of two attempts.
pub fn group(made: &Made, row: u8) -> Arc<Group> {
    let group = made.record.joined_group(blank(made, row).expect("tables")).expect("a group");
    let mut group = Arc::into_inner(group).expect("one owner");
    group.row.core.per_block = 2;
    Arc::new(group)
}

/// The keys of a set's members at a row.
pub fn keys(made: &Made, row: u8, set: &[usize]) -> Vec<Key> {
    let one =
        |&i: &usize| made.stores[i].joined_keys(&[(row, set)], &Alone).expect("keys").take(0).expect("a key");
    set.iter().map(one).collect()
}

/// A signature in the bound or the late form, as sign gives it in the plain one.
#[allow(dead_code)]
pub fn sign_bound(made: &Made, row: u8, set: &[usize], blocks: usize, seeds: Seeds) -> Option<Vec<u8>> {
    use glaze_joined::bound;
    let (group, keys) = (&group(made, row), keys(made, row, set));
    let change = steps::run::into_window(group);
    let (ready, public) =
        bound::pool::dealt(group, &keys, blocks, &seeds.get("coins", 0, 0), &change).expect("a pool");
    let mut members = steps::bound::signers(group, keys, ready).into_iter().peekable();
    let (mut signers, idle) = (Vec::new(), || self::keys(made, row, set).remove(0));
    for id in 0..group.row.core.n {
        let member = members.next_if(|s| s.key().id == id);
        signers.push(member.unwrap_or_else(|| bound::sign::Signer::new(group.clone(), idle())));
    }
    let (mut meter, mut counts) = (Meter::new(signers.len()), Default::default());
    let sig = steps::bound::sign(&mut meter, group, &mut signers, &public, &mut 0, b"m", seeds, &mut counts)
        .ok()?;
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
    Some(sig)
}

/// A signature on dealt coins that pass the window at once, or None if no block of the pool signs.
pub fn sign(made: &Made, row: u8, set: &[usize], blocks: usize, seeds: Seeds) -> Option<Vec<u8>> {
    let (group, keys) = (&group(made, row), keys(made, row, set));
    let change = steps::run::into_window(group);
    let (ready, public) =
        pool::dealt(group, &keys, blocks, &seeds.get("coins", 0, 0), &change).expect("a pool");
    let mut members = steps::run::signers(group, keys, ready).into_iter().peekable();
    // The place of a party outside the set holds a signer with no pool, which no round calls.
    let mut signers = Vec::new();
    for id in 0..group.row.core.n {
        let member = members.next_if(|s| s.key().id == id);
        signers
            .push(member.unwrap_or_else(|| Signer::new(group.clone(), self::keys(made, row, set).remove(0))));
    }
    let (mut meter, mut counts) = (Meter::new(signers.len()), Default::default());
    let sig =
        steps::run::sign(&mut meter, group, &mut signers, &public, &mut 0, b"m", seeds, &mut counts).ok()?;
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
    Some(sig)
}
