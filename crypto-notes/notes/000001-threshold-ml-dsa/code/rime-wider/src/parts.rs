//! Shares, rests and keys for crates that build on this one and run a test of their own on the rests.
use crate::Abort;
use crate::Group;
use crate::Parties;
use crate::Party;
use crate::Row;
use crate::Signer;
use crate::params::K;
use mldsa::encode;
use zeroize::Zeroizing;

/// 5 + 6 polynomials with integer coefficients.
pub type Polys = Vec<[i64; 256]>;
/// The same for secrets, which are wiped when they are dropped.
pub type Secret = Zeroizing<Polys>;

/// Load as Signer::load does, also on a row that the caller made (Row::groups), which has no key check.
pub fn load(
    row: &Row,
    seed: &[u8; 64],
    i: Party,
    record: &[u8],
    enrolments: &[Vec<u8>],
    parcel: &[u8],
) -> Result<Signer, Abort> {
    Signer::load_on(row, seed, i, record, enrolments, parcel)
}

/// The scaled share and the scaled rest of a party in the signer set s, each 5 + 6 polynomials, and the scale D: the
/// share is shat / D, the rest rest / D. The rest subtracts from the share what the party's estimates predict, and
/// that amount is a function of the estimates alone.
pub fn share(p: &Signer, s: Parties) -> Result<(Secret, Secret, i64), Abort> {
    ct::wiped!(crate::STACK, {
        // A quorum that holds the party, and one of its checked sets if it was loaded for some alone.
        if !crate::sets::quorum(p.g.row.t, p.g.row.n, s, p.i) || !p.serves(s) {
            return Err(Abort::Refused);
        }
        let (x, rest) = p.share(s);
        Ok((Zeroizing::new(x.0.to_vec()), Zeroizing::new(rest.0.to_vec()), crate::share::scale(&p.g.row)))
    })
}

/// The seed of the matrix, t1 and t0 of the group's key: t = 2^13 t1 + t0.
pub fn key(g: &Group) -> ([u8; 32], Polys, Polys) {
    let mut rho = [0u8; 32];
    rho.copy_from_slice(&g.pk[..32]);
    let (mut t1, mut t0) = (vec![[0i64; 256]; K], vec![[0i64; 256]; K]);
    for l in 0..K {
        let high = encode::unpack(&g.pk[32..], 320 * l, 10);
        for j in 0..256 {
            t1[l][j] = i64::from(high[j]);
            t0[l][j] = i64::from(g.low[l][j]);
        }
    }
    (rho, t1, t0)
}

/// The key that party i shares with party j, which both derive from the seeds of the pieces that both hold. It is the
/// key of this crate's pairwise masks and, on rows with pairs, of the pair's noise: a caller that uses it keeps it
/// secret, since a known pair noise breaks Lemma 1. The 32 bytes lie on the heap, so that a move leaves no copy.
pub fn pair_key(p: &Signer, j: Party) -> Result<Zeroizing<Vec<u8>>, Abort> {
    if j == 0 || j > p.g.row.n || j == p.i {
        return Err(Abort::Refused);
    }
    Ok(Zeroizing::new(p.keys[usize::from(j - 1)].0.to_vec()))
}

/// On a ramp with all holder sets and one signer set, at any size, the pieces stream past and the party keeps that
/// set's share and rest in their place, so that 17 of 25 fits in memory. Otherwise it keeps its pieces, as a party from
/// Load does.
fn unchecked(g: Group, i: Party, seeds: &[u8], mine: &[Parties]) -> Result<Signer, Abort> {
    let every = matches!(g.row.estimates, crate::params::Estimates::Every { .. });
    if mine.len() == 1 && g.row.family == 0 && every {
        Signer::for_set(g, i, seeds, mine[0])
    } else {
        Signer::unchecked(g, i, seeds)
    }
}

/// Load from a dealer's parcel that runs the key check on the listed signer sets alone, for measuring signing at sizes
/// where the check over every set takes hours. The key signs for the listed sets alone. It keeps the bound under the
/// rules of proofs/rime-wider-dealt.md, among them one list for each party over the life of the key, and no
/// publication of the key before all loads have passed.
pub fn load_checking(
    row: &Row,
    seed: &[u8; 64],
    i: Party,
    record: &[u8],
    enrolments: &[Vec<u8>],
    parcel: &[u8],
    sets: &[Parties],
) -> Result<Signer, Abort> {
    ct::wiped!(crate::DEEP, {
        if !row.tested() {
            return Err(Abort::Refused);
        }
        let g = crate::dealer::trusted(row.clone(), record, enrolments)?;
        // The party's number, and a list of quorums that hold it, before any use of either.
        if i == 0 || i > g.row.n || sets.is_empty() || !crate::lists::quorums(g.row.t, g.row.n, sets, i) {
            return Err(Abort::Refused);
        }
        let seeds = crate::party::opened(&g, seed, i, parcel)?;
        let mine = crate::lists::with(sets, i);
        let mut p = unchecked(g, i, &seeds.0[..seeds.0.len() - 64], &mine)?;
        // It refuses other sets at each step.
        p.only = Some(mine.clone());
        if p.checked_in(&mine) { Ok(p) } else { Err(Abort::Check) }
    })
}
