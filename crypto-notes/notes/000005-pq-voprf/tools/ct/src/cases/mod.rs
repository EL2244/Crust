use crate::Case;

mod api;
mod apps;
mod arith;
mod controls;
mod hash;
mod nizk;
mod passwords;
mod protocol;
mod sample;
mod steps;
mod tokens;

pub fn all() -> Vec<Case> {
    let all = [controls::cases(), api::cases(), arith::cases(), hash::cases(), nizk::cases(), passwords::cases(), protocol::cases(), sample::cases(), tokens::cases(), steps::cases(), apps::cases()];
    all.into_iter().flatten().collect()
}
