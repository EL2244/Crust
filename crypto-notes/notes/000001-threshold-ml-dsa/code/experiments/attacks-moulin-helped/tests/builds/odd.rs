//! Builds that differ from the crate. The copy of its deposit and four rounds calls in here with the party's place.
use moulin_core::field::{Fp, Fq};
use moulin_core::fips::{LEN_K, PublicKey};
use moulin_core::ntt::N;
use moulin_core::pick::Pick;
use moulin_core::secret::Secret;
use moulin_majority::sign::{self, Attempt, Batch};
use std::cell::Cell;

/// How a build differs. The default is the crate.
#[derive(Clone, Copy, Default)]
pub struct Build {
    /// It forms the first coefficient of the opened key less mask this much higher.
    pub key: i64,
    /// It takes a scale of the first part that is this much higher, after the batch's check.
    pub scale: i64,
    /// It clears these bits in the lower end of the window.
    pub window: u64,
    /// In the image of its mask under A it adds the first ring element of the mask to the second of the image. The
    /// product with A that the key hash covers is true.
    pub matrix: bool,
    /// It reads each reported v this much higher.
    pub v: i64,
    /// It does so inside the products of round 3 alone.
    pub inside: i64,
    /// It reads the first value of each reported w this much higher.
    pub w: i64,
    /// It finds no pick for the attempt at this place of the request.
    pub ends: Option<usize>,
    /// It hashes another value for the challenge at this place.
    pub other: Option<usize>,
    /// It adds the second number to this coefficient of c in the last product.
    pub slip: Option<(usize, i64)>,
}

/// Places with their builds. Place 5 is the coordinator's.
pub type Builds<'a> = &'a [(usize, Build)];

thread_local! {
    static BUILDS: Cell<[Build; 6]> = Cell::new([Build::default(); 6]);
}

/// Sets the builds for the calls of this thread. All other places run the crate.
pub fn install(builds: Builds) {
    let mut all = [Build::default(); 6];
    builds.iter().for_each(|&(place, build)| all[place] = build);
    BUILDS.set(all);
}

/// The batch as the build at its place holds it after the key's entry. A constant has one value in all slots.
pub fn held(mut batch: Batch) -> Batch {
    let build = BUILDS.get()[batch.ch.me];
    batch.difference[..N].iter_mut().for_each(|x| *x = *x + Fp::from_i64(build.key));
    batch.params.scales[0] += build.scale;
    batch.params.window[0] &= !build.window;
    batch
}

pub fn image(me: usize, key: &PublicKey, x: &[Fq]) -> Secret<Vec<Fq>> {
    let mut w = sign::image(key, x);
    (0..N).filter(|_| BUILDS.get()[me].matrix).for_each(|k| w[N + k] = w[N + k] + x[k]);
    w
}

pub fn w(me: usize, mut w: Vec<Fq>) -> Vec<Fq> {
    w.iter_mut().step_by(LEN_K).for_each(|x| *x = *x + Fq::from_i64(BUILDS.get()[me].w));
    w
}

pub fn v(me: usize, v: Vec<Fp>) -> Vec<Fp> {
    v.into_iter().map(|x| x + Fp::from_i64(BUILDS.get()[me].v)).collect()
}

pub fn inside(me: usize, v: Vec<Fp>) -> Vec<Fp> {
    v.into_iter().map(|x| x + Fp::from_i64(BUILDS.get()[me].inside)).collect()
}

pub fn pick(me: usize, i: usize, batch: &Batch, mu: &[u8; 64], at: &Attempt, w: &[Fq]) -> Option<Pick> {
    let (build, mut mu) = (BUILDS.get()[me], *mu);
    mu[0] ^= u8::from(build.other == Some(i));
    if build.ends == Some(i) { None } else { sign::challenge(batch, &mu, at, w) }
}

pub fn response(me: usize, batch: &Batch, pick: &Pick, at: &Attempt) -> Secret<Vec<Fq>> {
    let mut pick = pick.clone();
    BUILDS.get()[me].slip.into_iter().for_each(|(k, by)| pick.c[k] += by);
    sign::response(batch, &pick, at)
}
