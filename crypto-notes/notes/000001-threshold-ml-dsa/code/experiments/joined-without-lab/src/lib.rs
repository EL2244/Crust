//! Which features for tests the build has, in glaze-joined, glaze-groups and the crates below them. The tests also take
//! this crate under the name of glaze-joined, for one call that a helper of its tests needs.
#![forbid(unsafe_code)]
#![allow(unused_imports)]
use absent::{Bits, Cheat, Parts, Plain, View, Widened, any, lab, testing};
use core::any::{Any, TypeId};
use glaze_groups::class::Class;
pub use glaze_joined::{
    bound, coordinator, form, grid, install, pool, rotation, rows, sign, steer, toss, tossed, wire,
};

/// The calls on keys.
pub mod keys {
    use glaze::dealer::{Member, piece_variances};
    use glaze::draw::Draw;
    use glaze::fips::Public;
    use glaze::nonce::Samplers;
    pub use glaze_joined::keys::*;

    /// The deal on 32 zero bytes, which gives the keys of the vectors and which deal refuses, by public calls.
    pub fn deal_on_zeros(list: &List) -> Result<(Public, Vec<Vec<Entry>>), Dealing> {
        let (row, mut seed) = (list.row(list.rows()[0]).ok_or(Dealing::Unsupported)?.core, [0; 64]);
        if row.t != row.n {
            return Err(Dealing::Unsupported);
        }
        list.seed(&[0; 32], &mut seed);
        let (n, l, k) = (row.n, row.format.l(), row.format.k());
        let mut d = Draw::new("glaze-joined/deal", &[&seed]);
        let sampler = Samplers::with_variances(piece_variances(&row), l, k);
        let pieces = Vec::from_iter((0..n).map(|_| sampler.draw(&mut d)));
        let sum = |j: usize| core::array::from_fn(|i| pieces.iter().map(|p| p[j][i]).sum());
        let public = Public::of_key(row.format, d.key(), &Vec::from_iter((0..l + k).map(sum)));
        let mut pairs = vec![vec![[0; 32]; n]; n];
        for i in 0..n {
            for j in i..n {
                pairs[i][j] = d.key();
                pairs[j][i] = pairs[i][j];
            }
        }
        let member = |id: usize| {
            let (share, rest) = (pieces[id].clone(), pieces[id].clone());
            Member { id, share, rest, scale: 1, pairs: pairs[id].clone() }
        };
        let members = Vec::from_iter((0..n).map(member));
        let all = list.rows().iter().map(|&x| entries(list, x, &public, None, &members));
        let all = all.collect::<Result<_, _>>()?;
        Ok((public, all))
    }
}

/// A stand-in for one item of each feature. Where the item exists, it hides the stand-in of its name.
#[allow(missing_docs)]
pub mod absent {
    pub struct Bits<'a>(pub &'a ());
    pub enum Cheat {}
    pub struct Parts<'a>(pub &'a ());
    pub enum Plain {}
    pub enum View {}
    pub mod any {
        pub fn deal_for() {}
    }
    pub mod lab {
        pub enum Lab {}
    }
    pub mod testing {
        pub enum World {}
    }
    pub trait Widened {
        fn widened(&self) {}
    }
    impl Widened for glaze_groups::class::Class {}
}

fn differ<A: Any, B: Any>() -> bool {
    TypeId::of::<A>() != TypeId::of::<B>()
}

/// The features for tests that are on.
pub fn features() -> Vec<&'static str> {
    let joined = {
        use glaze_joined::pool::*;
        differ::<View, absent::View>()
    };
    let groups = Class::widened.type_id() != <Class as Widened>::widened.type_id();
    let core = {
        use glaze::*;
        differ::<lab::Lab, absent::lab::Lab>()
    };
    let parts = {
        use glaze::session::*;
        differ::<Parts<'static>, absent::Parts<'static>>()
    } || {
        use glaze::dealer::*;
        any::deal_for.type_id() != absent::any::deal_for.type_id()
    };
    let proof = {
        use glaze_proof::proof::*;
        differ::<Cheat, absent::Cheat>()
    };
    let engine = {
        use moulin_mpc::engine::*;
        differ::<Plain, absent::Plain>()
    };
    let dealer = {
        use moulin_mpc::*;
        differ::<testing::World, absent::testing::World>()
    };
    let layer = {
        use moulin_core::pack::*;
        differ::<Bits<'static>, absent::Bits<'static>>()
    };
    let all = [
        (joined, "glaze-joined/lab"),
        (groups, "glaze-groups/lab"),
        (core, "glaze/lab"),
        (parts, "glaze/testing"),
        (proof, "glaze-proof/lab"),
        (engine, "moulin-mpc/insecure-engine"),
        (dealer, "moulin-mpc/testing"),
        (layer, "moulin-core/testing"),
    ];
    all.iter().filter(|x| x.0).map(|x| x.1).collect()
}
