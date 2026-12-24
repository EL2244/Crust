//! Two signers on secret keys, for the runs of code/ct.sh.
use crate::common::keys::REDUCED;
use crate::common::run::SMALL;
use glaze::centred::{self, Passed};
use glaze::fips::Public;
use glaze_joined::form::{Form, LATE};
use glaze_joined::keys::{self, Entry, Group, Key, List};
use harness::seed::Seeds;

/// A key at 5 of 5 from a secret seed, with its list and entries.
pub fn dealt(form: Form, seeds: Seeds) -> (List, Public, Vec<Entry>) {
    let list = List::formed(form, &[SMALL], &[]).expect("a list");
    let deal = |s| keys::deal(&list, &seeds.get("deal", 0, s)).ok();
    let (public, mut entries) = (0..8).find_map(deal).expect("a key passes its check");
    (list, public, entries.remove(0))
}

/// The group and the loaded keys of the first two parties, as a set of two under a threshold of two. Two of five cannot
/// sign, so a run ends after each step with no signature. Their shares take a scale.
pub fn two(form: Form, seeds: Seeds) -> (Group, Vec<Key>) {
    let (list, public, entries) = dealt(form, seeds);
    let name = glaze::session::key_name(&public);
    let load = |e| keys::load(&name, &list, e).expect("an entry loads");
    let mut keys: Vec<Key> = entries.into_iter().take(2).map(load).collect();
    let (row, bd) = (list.row(SMALL).expect("a row"), centred::digest(&public.rho, REDUCED));
    let passed = Passed { row: SMALL, bd: glaze_joined::install::kept_digest(&row, &bd), pd: [0; 64] };
    let tables =
        glaze_joined::install::install(&public, &list, SMALL, REDUCED, Some(passed)).expect("installed");
    let mut group = keys::group(public, None, tables).expect("a group");
    (group.row.core.t, group.row.core.signers) = (2, 2);
    let scale = glaze_joined::rows::scale(&group.row);
    for k in keys.iter_mut() {
        if form.kind == LATE {
            let fine = |p: &[i64; 256]| p.map(|x| x.wrapping_mul(64).wrapping_add(x & 3));
            let rest = glaze::key::Rest { x: k.tested.rest.x.iter().map(fine).collect(), scale: 64 };
            k.tested = keys::tested(&group.row, rest).expect("the rest passes on the grid");
        }
        k.share.iter_mut().flatten().for_each(|x| *x = x.wrapping_mul(scale));
        (k.scale, k.set) = (scale, vec![0, 1]);
    }
    (group, keys)
}
