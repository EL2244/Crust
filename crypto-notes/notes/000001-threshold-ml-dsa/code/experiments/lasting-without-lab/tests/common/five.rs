//! A dealt key at 5 of 5 on row 207, under the matrix of the fixed file and with no test of this file.
use glaze::centred::Passed;
use glaze::dealer::Member;
use glaze::fips::Public;
use glaze_joined::form::Form;
use glaze_joined::keys::{self, Entry, Group, Key, List};
use glaze_joined::{install, rows};
use std::sync::Arc;

const FILE: &[u8] = include_bytes!("../../../../../specs/reference/glaze-centred-reduced.bin");

pub fn key(form: Form) -> (Arc<Group>, Vec<Key>) {
    let (row, list) =
        (rows::formed(207, form).expect("a row"), List::formed(form, &[207], &[31]).expect("a list"));
    let dealt = keys::deal(&list, &core::array::from_fn(|i| (i > 0) as u8)).expect("a deal").1.remove(0);
    let member = |e: &Entry| {
        let (share, rest, pairs) = (e.share.clone(), e.rest.clone(), e.pairs.clone());
        Member { id: e.id, share, rest, scale: e.scale, pairs }
    };
    let members = Vec::from_iter(dealt.iter().map(member));
    let sum = |j: usize| core::array::from_fn(|i| members.iter().map(|m| m.share[j][i]).sum());
    let public =
        Public::of_key(row.core.format, [1; 32], &Vec::from_iter((0..members[0].share.len()).map(sum)));
    let entries = keys::entries(&list, 207, &public, None, &members).expect("entries");
    let bd = install::kept_digest(&row, &glaze::centred::digest(&[1; 32], FILE));
    let installed = install::install(&public, &list, 207, FILE, Some(Passed { row: 207, bd, pd: [0; 64] }));
    let group = keys::group(public, None, installed.expect("tables")).expect("a group");
    let own = entries.into_iter().map(|e| keys::load(&group.digest, &list, e).expect("a key")).collect();
    (Arc::new(group), own)
}
