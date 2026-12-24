#![allow(dead_code)]
use std::sync::OnceLock;
use sylvanite_core::keygen::{self, Key};
use sylvanite_core::params::HW;
use sylvanite_core::{params_ctx::Ctx, suites};
use sylvanite_reduce::act::{Act, Msg};

pub fn p192t() -> Ctx {
    Ctx::new(&suites::P192T)
}

/// One public key of P192T for all tests of a program.
pub fn public_key() -> &'static [u8] {
    static PK: OnceLock<Vec<u8>> = OnceLock::new();
    PK.get_or_init(|| keygen::generate(&p192t(), &[1; HW]).ok().unwrap().0)
}

pub fn key(cx: &Ctx) -> Key {
    keygen::load_short(cx, &keygen::shorten(cx, public_key()).ok().unwrap()).ok().unwrap()
}

pub fn msg(fields: &[&[u8]]) -> Msg {
    fields.iter().map(|f| f.to_vec()).collect()
}

pub fn returned(a: Act) -> Msg {
    let Act::Return(m) = a else { panic!("no answer") };
    m
}

pub fn asked(a: Act) -> Msg {
    let Act::Ask(m) = a else { panic!("no call") };
    m
}
