//! The calls of a run on a small key that takes the paths of large ones: it is recentred, and where all sets serve its
//! check takes sums over subsets. Its u_0 lies outside the budget of the row, so the key is not secure. It has a name
//! of its own, so no ordinary party or verifier takes it.
use crate::Abort;
use crate::Digest;
use crate::STACK;
use crate::class::Class;
use crate::draws;
use crate::hash;
use crate::room;
use crate::run::KeyGen;
use crate::run::Relay;
use crate::sets;
use crate::store;
use crate::store::Setup;
use glaze::list::List;
use zeroize::Zeroizing;

pub(crate) fn setup(description: &[u8]) -> Result<Setup, Abort> {
    let mut s = Setup::read(description)?;
    if s.class.centre.is_some() {
        return Err(Abort::Refused);
    }
    // About 100 rho^2 / 3, as for three honest parties on the widths of ML-DSA-65.
    (s.class.centre, s.few) = (Some([1728 << 16, 73 << 16]), 0);
    s.did = hash("glaze/lab-description", &[&s.did]).digest64();
    Ok(s)
}

/// As KeyGen::start.
pub fn start(
    seed: &[u8; 64],
    i: usize,
    description: &[u8],
    count: u32,
    fresh: &[u8; 64],
) -> Result<(KeyGen, Vec<u8>), Abort> {
    ct::wiped!(STACK, { KeyGen::begin(setup(description)?, seed, i, count, fresh) })
}

/// As Relay::new.
pub fn relay(description: &[u8]) -> Result<Relay, Abort> {
    Ok(Relay::on(setup(description)?))
}

/// As store::load.
pub fn load(
    description: &[u8],
    filed: (&Digest, usize),
    stored: &[u8],
    certificate: &[u8],
) -> Result<store::Store, Abort> {
    ct::wiped!(STACK, { store::loaded(setup(description)?, filed, stored, certificate) })
}

/// A few draws of party 0 on a recentred class, where each held seed is the first half of seed and sid and the salt are
/// zero: that of the last set of each level, and then psi under the key seed.
pub fn draws(list: &List, seed: &Digest) -> Result<Zeroizing<Vec<gauss::Poly>>, Abort> {
    draws_on(Class::new(listed!(list)), seed)
}

/// The same on rows of the joined form.
#[cfg(feature = "joined")]
pub fn joined_draws(
    list: &glaze_joined::keys::List,
    seed: &Digest,
) -> Result<Zeroizing<Vec<gauss::Poly>>, Abort> {
    draws_on(Class::new(&crate::list::List::Joined(list.clone())), seed)
}

fn draws_on(class: Option<Class>, seed: &Digest) -> Result<Zeroizing<Vec<gauss::Poly>>, Abort> {
    ct::wiped!(STACK, {
        let class = class.ok_or(Abort::Refused)?;
        let (n, m, polys, zero) = (class.n() - 1, class.m(), class.polys(), [0; 64]);
        let mut seeds = room(32 * sets::choose(n, m - 1), 0)?;
        seeds.chunks_mut(32).for_each(|s| s.copy_from_slice(&seed[..32]));
        let (source, mut out) =
            (draws::Source::new(&class, &zero, &zero, 0), room((m + 1) * polys, [0; 256])?);
        for a in 0..m {
            let last = ((1 << a) - 1) << (n - a);
            if !source.draw(&seeds, a, &[last], &mut source.scratch()?, &mut out[a * polys..(a + 1) * polys])
            {
                return Err(Abort::Own);
            }
        }
        let psi =
            draws::centre(&class, class.centre.ok_or(Abort::Refused)?, &zero, 0, seed).ok_or(Abort::Own)?;
        out[m * polys..].copy_from_slice(&psi);
        Ok(out)
    })
}

/// All rests of party 0 by the sums over subsets, on the same seeds and names, for a test vector.
pub fn rests(list: &List, seed: &Digest) -> Result<Zeroizing<Vec<glaze::ring::Int>>, Abort> {
    let class = Class::new(listed!(list)).ok_or(Abort::Refused)?;
    let seeds = seed[..32].repeat(sets::choose(class.n() - 1, class.m() - 1));
    crate::rests::all(&draws::Source::new(&class, &[0; 64], &[0; 64], 0), &seeds, &crate::Alone)?.list(&class)
}

/// The share and then the rest of party 0 in each of these sets, by direct sums on the same seeds and names.
pub fn share_and_rest(
    list: &List,
    seed: &Digest,
    asked: &[u32],
    workers: &dyn crate::Workers,
) -> Result<Vec<glaze::ring::Int>, Abort> {
    on_class(Class::new(listed!(list)), seed, asked, workers)
}

/// The same on rows of the joined form.
#[cfg(feature = "joined")]
pub fn joined_share_and_rest(
    list: &glaze_joined::keys::List,
    seed: &Digest,
    asked: &[u32],
    workers: &dyn crate::Workers,
) -> Result<Vec<glaze::ring::Int>, Abort> {
    on_class(Class::new(&crate::list::List::Joined(list.clone())), seed, asked, workers)
}

fn on_class(
    class: Option<Class>,
    seed: &Digest,
    asked: &[u32],
    workers: &dyn crate::Workers,
) -> Result<Vec<glaze::ring::Int>, Abort> {
    let class = class.ok_or(Abort::Refused)?;
    let seeds = seed[..32].repeat(sets::choose(class.n() - 1, class.m() - 1));
    let made =
        crate::rests::direct(&draws::Source::new(&class, &[0; 64], &[0; 64], 0), &seeds, asked, workers)?;
    Ok((0..asked.len()).flat_map(|x| [made.share(x), made.rest(x)].concat()).collect())
}

/// A share as Keys returns it: packed modulo q as in step 13, and read again.
pub fn as_kept(share: &[glaze::ring::Int]) -> Vec<glaze::ring::Int> {
    let mut packed = Vec::new();
    store::pack_long(share, &mut packed);
    store::unpack_long(&packed)
}

/// The same calls for version 4.
#[cfg(feature = "joined")]
pub mod formed {
    use super::*;
    use crate::run::formed::{Build, KeyGen, Relay};

    fn setup(description: &[u8]) -> Result<Setup, Abort> {
        let mut s = store::formed::read(description)?;
        if s.class.centre.is_some() {
            return Err(Abort::Refused);
        }
        // About 100 rho^2 / 4, as for four honest parties on the widths of ML-DSA-65.
        (s.class.centre, s.few) = (Some([1296 << 16, 54 << 16]), 0);
        s.did = hash("glaze/lab-description", &[&s.did]).digest64();
        Ok(s)
    }

    /// As KeyGen::start, on the count 1.
    pub fn start(
        seed: &[u8; 64],
        i: usize,
        description: &[u8],
        build: &Build,
        fresh: &[u8; 64],
    ) -> Result<(KeyGen, Vec<u8>), Abort> {
        ct::wiped!(STACK, { KeyGen::begin(setup(description)?, seed, i, build, 1, fresh) })
    }

    /// As Relay::new.
    pub fn relay(description: &[u8]) -> Result<Relay, Abort> {
        Ok(Relay::on(setup(description)?))
    }

    /// psi and the contribution of party 0 on fixed seeds and names, for a test vector.
    pub fn pinned(
        description: &[u8],
        own: &[u8; 64],
        seed: &Digest,
        workers: &dyn crate::Workers,
    ) -> Result<[Vec<u8>; 2], Abort> {
        crate::run::formed::pinned(store::formed::read(description)?, own, seed, workers)
    }

    /// U and t from contributions on the grid, for a test vector.
    pub fn summed(description: &[u8], ops: &[Vec<u8>]) -> Result<Vec<u8>, Abort> {
        crate::run::formed::summed(&store::formed::read(description)?, ops)
    }

    /// All rests of party 0 by the sums over subsets, with draws kept in 32 bits, on seeds as in rests.
    pub fn rests(
        list: &glaze_joined::keys::List,
        seed: &Digest,
    ) -> Result<Zeroizing<Vec<glaze::ring::Int>>, Abort> {
        let class = Class::new(&crate::list::List::Joined(list.clone())).ok_or(Abort::Refused)?;
        let seeds = seed[..32].repeat(sets::choose(class.n() - 1, class.m() - 1));
        let source = draws::Source::new(&class, &[0; 64], &[0; 64], 0);
        crate::rests::wide::all(&source, &seeds, &crate::Alone)?.list(&class)
    }
}
