//! Entries, and what the messages of a step add up to.
use crate::profile::Profile;
use crate::view;
use crate::view::Name;
use large_engine::base::Planes;
use large_engine::base::Q;
use large_engine::base::Wide;
use large_engine::points;
use large_engine::points::Element;
use mldsa::ring;
use seed_engine::wire;

/// An entry: its kind, the short name of an item, and what follows it.
pub fn entry(kind: u8, name: &Name, rest: &[&[u8]]) -> Vec<u8> {
    let mut out = vec![kind];
    out.extend_from_slice(&name.bytes(8));
    append(&mut out, rest, 0);
    out
}

/// Appends the parts from number from on.
fn append(out: &mut Vec<u8>, parts: &[&[u8]], from: usize) {
    if from < parts.len() {
        out.extend_from_slice(parts[from]);
        append(out, parts, from + 1);
    }
}

/// The sum of the messages on len bytes from byte at on, over K.
pub fn xor(messages: &[Vec<u8>], at: usize, len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    for j in 0..messages.len() {
        for i in 0..len {
            out[i] ^= messages[j][at + i];
        }
    }
    out
}

/// The points of the first count signers, and whether all are residues.
fn residues(p: &Profile, points: &[Vec<u8>], count: usize) -> (Planes<Q>, bool) {
    let (mut all, mut good) = (Planes::<Q>::new(count, p.bundles()), true);
    for j in 0..count {
        match wire::take_residues(&points[j], p.bundles()) {
            Ok(values) => all.plane_mut(j).copy_from_slice(&values),
            Err(_) => good = false,
        }
    }
    (all, good)
}

/// The values in the slots plus e, from the unlocked points of the first f' + 1 signers. None unless the sum is short.
pub fn response(p: &Profile, signers: &[usize], points: &[Vec<u8>], e: &[u32]) -> Option<Vec<u32>> {
    let (count, mut slots, mut z, mut most) = (p.terms.degree() + 1, Vec::new(), e.to_vec(), 0);
    let (all, good) = residues(p, points, count);
    if !good {
        return None;
    }
    for s in 0..p.turns() {
        slots.push(p.terms.slot::<Q>(s));
    }
    let weights = points::lagrange::<Q>(&view::nodes::<Q>(p, &signers[..count]), &slots);
    let values = points::expand::<Q>(&weights, count).times(&all);
    for i in 0..z.len() {
        z[i] = ring::add(z[i], values.plane(i % p.turns())[i / p.turns()]);
        most = most.max(ring::centre(z[i]).unsigned_abs());
    }
    if most < 1 << 21 { Some(z) } else { None }
}

/// Whether the unlocked points of all signers lie on polynomials of degree f'.
pub fn fit(p: &Profile, signers: &[usize], points: &[Vec<u8>]) -> bool {
    let (count, (all, good)) = (p.terms.degree() + 1, residues(p, points, p.t));
    let weights = points::lagrange::<Q>(
        &view::nodes::<Q>(p, &signers[..count]),
        &view::nodes::<Q>(p, &signers[count..]),
    );
    good && points::expand::<Q>(&weights, count).times(&all.rows(0, count)).data
        == all.data[count * p.bundles()..]
}

/// The number that the points of the first f + 1 signers give.
pub fn number(p: &Profile, signers: &[usize], x: &[Element]) -> u64 {
    let nodes = view::nodes::<Wide>(p, &signers[..p.terms.f + 1]);
    view::trace(&view::combine(
        &points::lagrange::<Wide>(&nodes, &[p.terms.slot::<Wide>(0)]),
        &x[..nodes.len()],
    ))
}

/// The polynomial through the points of the first f + 1 signers, as its values in slot 0 and at the first f of them.
pub fn polynomial(p: &Profile, signers: &[usize], x: &[Element]) -> Vec<u8> {
    let nodes = view::nodes::<Wide>(p, &signers[..p.terms.f + 1]);
    let by = points::lagrange::<Wide>(&nodes, &[p.terms.slot::<Wide>(0)]);
    let mut out = view::put_point(&view::combine(&by, &x[..nodes.len()])).to_vec();
    for j in 0..p.terms.f {
        out.extend_from_slice(&view::put_point(&x[j]));
    }
    out
}
