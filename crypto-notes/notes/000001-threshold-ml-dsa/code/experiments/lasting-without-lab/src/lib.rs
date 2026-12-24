//! One call for tests of the crates on a lasting key, on builds with no feature lab.
#![forbid(unsafe_code)]
use mldsa::keccak::Xof;

/// A stored string with these bits flipped in one byte, under a new tag of the party's own key.
pub fn bent(store: &[u8], at: usize, bits: u8, own: &[u8; 32], label: &[u8]) -> Vec<u8> {
    let (mut out, end) = (store.to_vec(), store.len() - 32);
    out[at] ^= bits;
    let (bytes, tag) = out.split_at_mut(end);
    Xof::kmac256(own, label).with(bytes).finish_kmac_xof().squeeze(tag);
    out
}

/// One example for each inner module, and for some calls for tests. It must compile under lab, and not without it.
#[cfg(doctest)]
macro_rules! inner {
    ($first:literal; $($own:ident = $path:path: $($name:ident)*;)*) => {$(
        mod $own {$(
            #[cfg_attr(feature = "lab", doc = "~~~no_run")]
            #[cfg_attr(not(feature = "lab"), doc = "~~~compile_fail")]
            #[doc = concat!($first, stringify!($path), "::", stringify!($name), ";")]
            #[doc = "~~~"]
            mod $name {}
        )*}
    )*};
}

#[cfg(doctest)]
inner! {
    "use ";
    in_lasting = lasting: argument check claims code columns deal draws lanes layout matrix nonce pairs program range
        relation ring session short strings tree trees zq;
    in_lasting_setup = lasting::setup: links shape transfers view;
    in_lasting_store = lasting::store: lab;
    in_samples = samples: beside deal draws field inner lanes pairs relation ring samples short trees wide zq;
    in_samples_setup = samples::setup: leaves links shape view;
    in_samples_store = samples::store: lab;
    in_levers = levers: beside check claims deal draws field inner lanes layout matrix nonce pairs program relation
        ring samples session short strings trees wide zq;
    in_levers_setup = levers::setup: leaves links shape view;
    in_levers_store = levers::store: lab;
}

#[cfg(doctest)]
inner! {
    "let _ = ";
    on_lasting_member = lasting::member::Member: made own;
    on_lasting_form = lasting::params::Form: small;
    on_lasting_load = lasting::store::Loaded: settled tested;
    on_lasting_signer = lasting::sign::Signer: seen block_view bend_string;
    on_lasting_party = lasting::setup::Party::<moulin_mpc::engine::Lattice>: kept bend spoil;
    on_samples_member = samples::member::Member: made own;
    on_samples_form = samples::params::Form: small;
    on_samples_load = samples::store::Loaded: settled tested;
    on_samples_party = samples::setup::Party::<moulin_mpc::engine::Lattice>: kept sides;
    on_levers_member = levers::member::Member: made own;
    on_levers_form = levers::params::Form: small;
    on_levers_load = levers::store::Loaded: settled tested;
    on_levers_signer = levers::sign::Signer: seen block_view;
    on_levers_party = levers::setup::Party::<moulin_mpc::engine::Lattice>: kept sides;
}
