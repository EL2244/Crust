//! Altered messages cause no panic and no false signature. The run is short, so that the campaign reaches many
//! messages: five signers on ML-DSA-87, with blocks of two attempts that pass the window.
#[allow(dead_code)]
mod common;
use glaze::session::Signer;
use harness::Meter;
use harness::hostile::{Watch, campaign};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_is_refused_or_borne() {
    let row = glaze::params::ROWS_87[0];
    campaign(|| Meter::new(5), |meter, seeds| common::short(meter, row, seeds, &|_| {}, &|_| {}))
        .assert_clean();
}

/// The same on a centred row: five of seven on ML-DSA-65.
#[test]
fn each_change_on_a_centred_row_is_refused_or_borne() {
    let key = (0..8).find_map(|s| common::Listed::deal(&[1], s, 1).ok()).expect("a key").under_reduced();
    let mut g = key.group(1, Some((common::REDUCED, key.assumed(1, common::REDUCED)))).expect("a group");
    *g.parts().per_block = 2;
    let (g, set) = (std::sync::Arc::new(g), [0, 1, 2, 3, 4]);
    let run = |meter: &mut Meter, seeds| {
        let mut signers: Vec<Signer> = key.keys(1).into_iter().map(|k| Signer::new(g.clone(), k)).collect();
        let pre = common::prepare_changed(meter, &g, &mut signers, &set, 3, seeds, 0, &common::into_window)?;
        let sig = common::sign(meter, &g, &mut signers, &set, &pre, &mut 0, b"m", seeds, 0)?;
        harness::stock::assert_verifies(&g.public().pk, &[], b"m", &sig);
        Ok::<_, common::Fail>(sig)
    };
    campaign(|| Meter::new(5), run).assert_clean();
}
