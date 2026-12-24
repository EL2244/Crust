//! The configurations that tests and benchmarks run.
use crate::{backend::*, one_layer::OneLayer, rules::*, scheme::MlDsa, start::*, world::{Setup, BRANCH}};
use std::sync::Arc;
use step::System;
use values::{signature::Scheme, value};

/// Relations run directly, signatures are ideal and seals are logged.
pub fn ideal(design: Design, form: Form, r: usize) -> Setup { ideal_at(design, form, r, 15) }
/// The same, with block trees of depth d.
pub fn ideal_at(design: Design, form: Form, r: usize, d: usize) -> Setup {
    let proofs = match design {
        Design::Sealed => Backend::sealed(&authority::Wallet::new(d, Scheme::Ideal), System::StandIn, Backend::logged(form)),
        _ => {
            let f = if design == Design::Standard { flat::Form::standard(r) } else { flat::Form::variant(r) };
            let f = Flat { form: f, check: Arc::new(Slot { scheme: Scheme::Ideal, alg: design.alg() }), read: |w, _| w.to_vec() };
            let a = flat::entry(flat::ID, authority::SHAPE_AU, f.form, f.check.clone());
            Backend::flat(d, value::SHAPE_UNPINNED, a, f, tower::PINNED, System::StandIn, Backend::logged(form))
        }
    };
    Setup { design, r, wa: if design.flat() { 4 } else { 3 }, form, d, proofs: Arc::new(proofs), scheme: Arc::new(Scheme::Ideal) }
}

/// The sealed-cell design on real proofs. Without the tower, seals are logged.
fn sealed(d: usize, tower: bool, jobs: usize) -> Setup {
    let sealer = if tower { Sealer::Tower } else { Backend::logged(Form::Tower) };
    let mut proofs = Backend::sealed(&authority::Wallet::new(d, Scheme::Ap), System::Real, sealer);
    proofs.jobs = jobs;
    Setup { design: Design::Sealed, r: 0, wa: 3, form: Form::Tower, d, proofs: Arc::new(proofs), scheme: Arc::new(Scheme::Ap) }
}

/// The standard-parts design with r = 3, or its hash-based variant with r checks, on real proofs.
fn flat(variant: Option<usize>, form: Form, jobs: usize, branch: u32) -> Setup {
    let sealer = if form == Form::Tower { Sealer::Tower } else { Backend::logged(form) };
    let (p, real) = (value::SHAPE_UNPINNED, System::Real);
    let (mut proofs, scheme): (_, Arc<dyn crate::scheme::Scheme>) = match variant {
        None => {
            let (a, check) = mldsa::entry(flat::ID, mldsa::Ring::Product, 3, mldsa::SHAPES[2]);
            let f = Flat { form: flat::Form::standard(3), check, read: MlDsa::witness };
            (Backend::flat(15, p, a, f, tower::UNPINNED, real, sealer), Arc::new(MlDsa))
        }
        Some(r) => {
            let f = Flat { form: flat::Form::variant(r), check: Arc::new(Slot { scheme: Scheme::Ap, alg: values::ALG_AP }), read: |w, _| w.to_vec() };
            let a = flat::entry(flat::ID, flat::shape(&format!("A{r}{}-unpinned", if r == 16 { 'f' } else { 'm' })), f.form, f.check.clone());
            let mut shapes = tower::UNPINNED;
            if r == 16 { shapes[0] = tower::W16; }
            (Backend::flat(15, p, a, f, shapes, real, sealer), Arc::new(Scheme::Ap))
        }
    };
    if form == Form::OneLayer { proofs.sealer = Sealer::Lists(Box::new(OneLayer::new(&proofs.r, branch))); }
    proofs.jobs = jobs;
    let (design, r) = variant.map_or((Design::Standard, 3), |r| (Design::FlatHash, r));
    Setup { design, r, wa: 4 + (r == 16) as u64, form, d: 15, proofs: Arc::new(proofs), scheme }
}

/// Real proofs: sealed, sealed19 (depth 19), standard-F or variantR-F, with F the form 0, 1 or T. jobs is the number of steps of the tower that are proved at once.
pub fn real(name: &str, jobs: usize) -> Setup { real_on(name, jobs, BRANCH) }
/// The same, for the branch with this id. It stops unless the tests of start-up pass.
pub fn real_on(name: &str, jobs: usize, branch: u32) -> Setup {
    let s = untested(name, jobs, branch);
    let release = Release::stored(name, branch).expect("a listed configuration and branch");
    if let Err(e) = start(&s, &release) { panic!("start-up failed at {e:?}; after a change of circuits, the program release rewrites the stored values"); }
    s
}
/// Without the tests of start-up.
pub fn untested(name: &str, jobs: usize, branch: u32) -> Setup {
    match name {
        "sealed" => sealed(15, true, jobs),
        "sealed19" => sealed(19, true, jobs),
        _ => {
            let (design, form) = name.split_once('-').expect("a design and a form");
            let form = match form { "0" => Form::Bare, "1" => Form::OneLayer, _ => Form::Tower };
            flat(design.strip_prefix("variant").map(|r| r.parse().unwrap()), form, jobs, branch)
        }
    }
}

/// Runs the body with K bound to the KEM of this name.
#[macro_export]
macro_rules! with_kem {
    ($name:expr, $k:ident => $body:expr) => {
        match $name {
            "toy" => { type $k = kem::Toy; $body }
            "mk" => { type $k = kem::Mk; $body }
            "mks" => { type $k = kem::Mks; $body }
            "d87" => { type $k = kem::D87; $body }
            "ks" => { type $k = kem::Ks; $body }
            "ks-plain" => { type $k = kem::KsPlain; $body }
            "l34" => { type $k = kem::L34; $body }
            _ => panic!("no such KEM"),
        }
    };
}
