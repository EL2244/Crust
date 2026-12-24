//! The check of a pool: each party proves all bits that it sent, by Nunatak's distributed proof under Fiat-Shamir.
use crate::Abort;
use crate::Digest;
use crate::Party;
use crate::circuit::Program;
use crate::frame::h;
use crate::link::Link;
use crate::params::Form;
use crate::wipe::Wiped;
use crate::wipe::cut;
use crate::wipe::same;
use crate::wires::Wires;
use mldsa::Stream;
use nunatak::field::Field;
use nunatak::field::Gf256;
use nunatak::params::LANES;
use nunatak::params::LEVELS;
use nunatak::proof;
use nunatak::proof::Coin;

/// Bytes of the six digests of a proof, and of a final pair with its last point.
pub(crate) const CHAIN: usize = 64 * (LEVELS + 1);
pub(crate) const PAIR: usize = 96;

type Secret = Wiped<Vec<u8>>;

/// Bytes of each level of a proof on this many kits.
fn lens(program: &Program, kits: usize) -> Vec<usize> {
    let mut out = proof::sent(kits / LANES * program.slots());
    for n in 0..out.len() {
        out[n] *= 32;
    }
    out
}
/// Bytes of all levels.
pub(crate) fn levels_len(program: &Program, kits: usize) -> usize {
    let (all, mut sum) = (lens(program, kits), 0);
    for n in 0..all.len() {
        sum += all[n];
    }
    sum
}
/// Appends digest number n, under the salt of the link between the prover and the second verifier.
fn digest(link: &Link, pid: &Digest, prover: Party, bytes: &[u8], chain: &mut Vec<u8>) {
    let salt: Wiped<[u8; 32]> = link.stream(b"pool/salt").word(prover).secret();
    let head = h(Form::Three, b"proof").part(pid).word(prover).word((chain.len() / 64) as u16);
    chain.extend_from_slice(&head.part(&salt.0[..]).part(bytes).secret::<64>().0[..]);
}
/// The stream of the coin that follows the digests 0 to n.
fn coins(pid: &Digest, prover: Party, chain: &[u8], n: usize) -> Stream {
    h(Form::Three, b"coin").part(pid).word(prover).part(&chain[..64 * (n + 1)]).open()
}
/// The streams that the prover shares with the first and with the second verifier.
fn with_first(link: &Link, prover: Party) -> Stream {
    link.stream(b"pool/first").word(prover).open()
}
fn with_second(link: &Link, prover: Party) -> Stream {
    link.stream(b"pool/second").word(prover).open()
}
/// The point that follows the digests 0 to n.
fn point(pid: &Digest, prover: Party, chain: &[u8], n: usize) -> Gf256 {
    Gf256::coin(&mut coins(pid, prover, chain, n))
}
/// Coin number n: the source of the weights, or a point.
fn coin(pid: &Digest, prover: Party, chain: &[u8], n: usize) -> Coin<Gf256> {
    if n > 0 {
        return Coin::Point(point(pid, prover, chain, n));
    }
    let mut name = [0; 64];
    coins(pid, prover, chain, 0).squeeze(&mut name);
    Coin::Oracle(name, *cut::<64>(chain, 0).0)
}
fn passed<T>(x: Result<T, nunatak::Abort>) -> Result<T, Abort> {
    match x {
        Ok(x) => Ok(x),
        Err(_) => Err(Abort::Nobody),
    }
}
fn pair_bytes(pair: (Gf256, Gf256), last: Gf256) -> Secret {
    let mut out = Wiped::new(vec![0; PAIR]);
    pair.0.to_bytes(&mut out.0[..32]);
    pair.1.to_bytes(&mut out.0[32..64]);
    last.to_bytes(&mut out.0[64..]);
    out
}

/// The five levels and the six digests of the own proof.
#[inline(never)]
pub(crate) fn prover(w: &Wires, links: &[Link], pid: &Digest, i: Party) -> Result<(Secret, Secret), Abort> {
    let shape = w.shape();
    let mut p = passed(proof::Prover::<Gf256>::new(&shape, &w.factors(1, 0).0, &w.factors(0, 1).0))?;
    let mut first = with_first(&links[1], i);
    let mut second = with_second(&links[0], i);
    let mut chain = Wiped::new(Vec::with_capacity(CHAIN));
    let mut levels = Wiped::new(Vec::with_capacity(levels_len(&w.program, w.count())));
    digest(&links[0], pid, i, &w.sent(0).0, &mut chain.0);
    for n in 0..LEVELS {
        let level = Wiped::new(passed(p.level(coin(pid, i, &chain.0, n), &mut first, &mut second))?);
        digest(&links[0], pid, i, &level.0, &mut chain.0);
        levels.0.extend_from_slice(&level.0);
    }
    Ok((levels, chain))
}
/// The first verifier, for the proof of the next place on its digests: the final pair.
#[inline(never)]
pub(crate) fn first(
    w: &Wires,
    link: &Link,
    pid: &Digest,
    prover: Party,
    chain: &[u8],
) -> Result<Secret, Abort> {
    let mut v = passed(proof::First::<Gf256>::new(&w.shape(), &w.factors(0, 0).0, &w.rests(0).0))?;
    let (mut stream, mut fine) = (with_first(link, prover), true);
    for n in 0..LEVELS {
        if fine {
            fine = v.level(coin(pid, prover, chain, n), &mut stream).is_ok();
        }
    }
    if !fine {
        return Err(Abort::Nobody);
    }
    let last = point(pid, prover, chain, LEVELS);
    Ok(pair_bytes(passed(v.finish(last))?, last))
}
/// The second verifier, for the proof of the place before on its levels: the digests and the final pair.
#[inline(never)]
pub(crate) fn second(
    w: &Wires,
    link: &Link,
    pid: &Digest,
    prover: Party,
    levels: &[u8],
) -> Result<(Secret, Secret), Abort> {
    let mut v = passed(proof::Second::<Gf256>::new(&w.shape(), &w.factors(1, 1).0, &w.rests(1).0))?;
    let (mut stream, mut fine) = (with_second(link, prover), true);
    let (mut chain, all, mut at) = (Wiped::new(Vec::with_capacity(CHAIN)), lens(&w.program, w.count()), 0);
    digest(link, pid, prover, &w.sent(1).0, &mut chain.0);
    for n in 0..LEVELS {
        let level = &levels[at..at + all[n]];
        if fine {
            fine = v.level(coin(pid, prover, &chain.0, n), level, &mut stream).is_ok();
        }
        digest(link, pid, prover, level, &mut chain.0);
        at += all[n];
    }
    if !fine {
        return Err(Abort::Nobody);
    }
    let last = point(pid, prover, &chain.0, LEVELS);
    let pair = pair_bytes(passed(v.finish(last))?, last);
    Ok((chain, pair))
}
fn element(b: &[u8], at: usize) -> Gf256 {
    match Gf256::from_bytes(&b[at..at + 32]) {
        Some(x) => x,
        None => Gf256::zero(),
    }
}
/// Whether the last points of both verifiers agree and the final test passes.
pub(crate) fn accepts(first: &[u8], second: &[u8]) -> bool {
    let test = proof::accept(element(first, 0), element(second, 0), element(first, 32), element(second, 32));
    same(&first[64..], &second[64..]) & test.is_ok()
}

#[cfg(test)]
#[path = "tests/prove.rs"]
mod tests;
