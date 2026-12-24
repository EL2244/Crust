//! Steps by hand, and the key in the clear.
use super::clear::{Clear, check};
use super::{Fail, World};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Poly, ring};
use seed_engine::fq;
use seed_engine::keys::Long;
use seed_engine::name::Request;
use serac::coordinator::{Turn, Want};
use serac::key::Share;
use serac::order::{Name, Order, Task};
use serac::profile::Profile;
use serac::{Abort, Approval, Party};

/// Sizes of batches.
pub const SIZES: [usize; 3] = [12, 12, 48];

/// A world with two stages and a full pool, in which signers and coordinator leave out these rules.
pub fn world((t, n, f): (usize, usize, usize), label: &'static str, without: u64) -> World {
    let mut w = World::dealt(&Profile::row(t, n, f, 2).unwrap(), Long::Aes, Seeds::Fixed(label));
    w.parties.iter_mut().for_each(|p| p.leave_out(without));
    w.coordinator.leave_out(without);
    w.coordinator.look_ahead = false;
    w.batch(&mut Meter::new(n), Want::Kits, SIZES[2]).unwrap();
    w.fill(&mut Meter::new(n), Want::Attempts, SIZES).unwrap();
    w
}

pub fn set(ids: &[usize]) -> u32 {
    ids.iter().fold(0, |s, j| s | 1 << j)
}

pub fn approval(w: &World, message: &[u8]) -> Approval {
    Approval::new(w.parties[0].group(), set(&w.signers), b"", message).unwrap()
}

/// The answers of all signers.
pub fn answers(w: &mut World, message: &[u8], entries: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort> {
    let a = approval(w, message);
    w.signers.clone().iter().zip(entries).map(|(&j, e)| w.parties[j].sign(&a, e)).collect()
}

/// Signs until the coordinator is about to send this step of some attempt, and gives these entries.
pub fn until(w: &mut World, message: &[u8], step: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let mut turn = w.coordinator.begin(b"", message)?;
    loop {
        turn = match turn {
            Turn::Send(entries) if w.coordinator.current().unwrap().1 == step => return Ok(entries),
            Turn::Send(entries) => {
                let sent = answers(w, message, &entries)?;
                w.coordinator.round(&sent)?
            }
            Turn::Signed(_) => w.coordinator.begin(b"", message)?,
            Turn::Empty(want) => {
                w.fill(&mut Meter::new(w.terms.n), want, SIZES).unwrap();
                w.coordinator.resume()?
            }
        }
    }
}

/// Goes on until this many nonces were tested, and gives the count of short responses.
pub fn releases(w: &mut World, count: u64) -> Result<u64, Abort> {
    let (last, before) = (w.parties[0].group().profile.cores.stages + 1, w.coordinator.counts);
    while w.coordinator.counts.nonces < before.nonces + count {
        let mut entries = until(w, b"m", last)?;
        while w.coordinator.current().is_some_and(|x| x.1 >= last) {
            let sent = answers(w, b"m", &entries)?;
            if let Turn::Send(next) = w.coordinator.round(&sent)? {
                entries = next;
            }
        }
        w.parties.iter_mut().for_each(|p| p.withdraw());
    }
    Ok(w.coordinator.counts.passed - before.passed)
}

/// What each holder answers to a request for this task.
pub fn join(w: &mut World, signers: &[usize], task: Task) -> Vec<Result<Vec<u8>, Abort>> {
    let salts = w.salts(&mut Meter::new(w.terms.n), Want::Attempts).unwrap();
    let (kid, body) = (w.parties[0].group().kid, Order { signers: set(signers), task }.encode());
    let salts = salts.iter().map(|s| s[..].try_into().unwrap()).collect();
    let request = Request { kid, setup: w.setup, preparers: set(&w.all), outsiders: 0, body, salts }.encode();
    w.parties.iter_mut().map(|p| p.join(&[1; 48], &request)).collect()
}

/// One attempt on these items.
pub fn one(names: [Option<Name>; 3]) -> Task {
    Task::Attempts(0, vec![names.to_vec()])
}

/// s_2.
pub fn secret(w: &World) -> Vec<Poly> {
    let mut out = vec![[0; 256]; 6];
    for &j in &w.all {
        let (part, weight) = (w.parties[j].secrets().0.points().1, fq::lagrange(set(&w.all), j));
        (0..1536).for_each(|l| {
            out[l / 256][l % 256] =
                ring::add(out[l / 256][l % 256], ring::mul(weight, part[l / 256][l % 256]))
        });
    }
    ring::vector_intt(&mut out, 6);
    out
}

pub fn refused<T>(end: Result<T, Fail>) -> bool {
    matches!(end, Err(Fail::Party(..)))
}

/// The key in the clear.
pub fn key(w: &World) -> Clear {
    let copy = |p: &Party| Share::decode(&p.secrets().0.encode()).unwrap();
    check(&w.parties.iter().map(copy).collect::<Vec<_>>())
}
