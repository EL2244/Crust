//! Keys that one build has stored and another build loads. A load compares the hash of the image in the string with
//! the hash of the image that it forms. The crate has one build, so the string holds the image of the other build and
//! the crate's load forms its own. The same two hashes meet, whichever of the two builds is the later one.
#![allow(dead_code)]
#[path = "../../../../gyre-helped/tests/support/builds.rs"]
mod builds;
use attacks_gyre_helped::world::Keys;
use gyre_helped::hash::short;
use gyre_helped::image::image;
use gyre_helped::key::{HelperKey, HolderKey, Public, SET};

pub const REFUSED: &str = "the load refuses";
const GUARD: [u8; 32] = [0x5a; 32];

/// What a stored string shows of a build: its version byte and its image of the key.
pub struct Build {
    pub version: u8,
    pub image: Vec<u8>,
}

impl Build {
    /// The build that holds these public data, with their matrix.
    pub fn of(data: &Public) -> Build {
        Build { version: 1, image: image(data) }
    }

    /// The build whose transforms and entries of A hold the slot order(p) at place p.
    pub fn in_order(public: &Public, order: fn(usize) -> usize) -> Build {
        Build { version: 1, image: builds::image(&builds::Build { slot: order, ..builds::SAME }, public) }
    }

    /// The string with this version byte and the hash of this image, under a new MAC.
    fn on(&self, string: &[u8]) -> Vec<u8> {
        let mark = short(b"gyre-helped/image", &[&self.image]);
        let body = [&[self.version], &string[1..string.len() - 64], &mark].concat();
        [&body[..], &short(b"gyre-helped/stored", &[&GUARD, &body])].concat()
    }
}

/// The named holders and helpers take the keys that their loads give.
pub fn load(keys: &mut Keys, holders: &[usize], helpers: &[usize], other: &Build) -> Result<(), String> {
    let (public, kid) = (&keys.public, keys.public.kid());
    for &j in holders {
        let string = other.on(&keys.holders[j].store(public, &GUARD).unwrap());
        keys.holders[j] = HolderKey::load(&GUARD, &kid, j, &string).ok_or(REFUSED)?.1;
    }
    for &a in helpers {
        let string = other.on(&keys.helpers[a].store(public, &GUARD).unwrap());
        keys.helpers[a] = HelperKey::load(&GUARD, &kid, a, &string).ok_or(REFUSED)?.1;
    }
    Ok(())
}

/// The public data of a build that expands rho to A', whose first columns are those of an unrelated matrix.
pub fn on_other_matrix(public: &Public, columns: usize) -> Public {
    let (mut seed, mut a) = (*public.rho(), public.stock().a.clone());
    seed[0] ^= 1;
    let unrelated = mldsa::sample::expand_a(SET, &seed);
    (0..6).for_each(|r| a.rows[r][..columns].copy_from_slice(&unrelated.rows[r][..columns]));
    Public::new(public.rho(), public.t(), &public.kid(), public.shape()).unwrap().on_matrix(&a)
}
