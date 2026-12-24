//! The words that a system's key covers, and systems built again from the verifier's pins
//! (aggregate-proof-system.md, section 6).
#[cfg(not(feature = "module"))]
use crate::forms::any_keys;
#[cfg(not(feature = "module"))]
use crate::forms::tree;
use crate::forms::two_layer;
use crate::lattice::set::shake256;
use crate::outer::context::Circuit;
use crate::outer::field::E;
use crate::outer::field::ED;
use crate::outer::hash::dom;
use crate::outer::hash::hash;
use crate::outer::keccak::HW;
use crate::outer::layout::Layout;
use crate::outer::layout::Stack;
use crate::outer::params::Frame;
use crate::outer::params::LEVEL3_QUERIES;
use crate::outer::params::Level;
use crate::outer::params::OUTER_QUERIES;
use crate::outer::params::Params;
use crate::outer::params::ProofFormat;
use crate::outer::system::System;
use crate::outer::system::Type;
use crate::outer::system::matrix_words;
use crate::outer::terms::Pack;
use crate::outer::terms::Terms;
use crate::outer::terms::entries;
use crate::outer::terms::eval_direct_refs;
use rayon::prelude::*;

/// The words of the key before the tables.
pub fn prefix(s: &System, label: u64) -> Vec<u64> {
    prefix_under(s, &s.kinds, label)
}
/// The same under other parameters and another label.
pub fn prefix_under(s: &System, kinds: &[crate::outer::system::Kind], label: u64) -> Vec<u64> {
    let mut w =
        vec![label, ED as u64, HW as u64, s.st.mu as u64, s.st.m as u64, s.st.lty as u64, kinds.len() as u64];
    for k in kinds {
        let x = k.words();
        w.push(x.len() as u64);
        w.extend(x)
    }
    for (t, c) in s.types.iter().zip(s.circs()) {
        w.push(match t {
            Type::Unsat => 0,
            Type::Data(_) => 1,
            Type::Circuit(_, k) => 2 + *k as u64,
        });
        w.extend(c.lay.words());
    }
    w
}

/// For each table, its count of words and the digests of its pieces.
pub fn pieces(s: &System) -> Vec<u64> {
    let per: Vec<Vec<u64>> = s
        .circs()
        .par_iter()
        .map(|c| {
            let m = matrix_words(&entries(c));
            let digests = m.chunks(1 << 16).flat_map(|x| hash(x, dom::KEY, 0));
            [m.len() as u64].into_iter().chain(digests).collect()
        })
        .collect();
    per.concat()
}

/// The point at which a pin tests the table, and the value there.
pub fn point(s: &System) -> Vec<u64> {
    point_under(s, &s.key)
}
/// The same under another key.
pub fn point_under(s: &System, key: &[u64]) -> Vec<u64> {
    let key: Vec<u8> = key.iter().flat_map(|w| w.to_le_bytes()).collect();
    let bytes = shake256::<{ 8 * ED * 64 }>(&[b"aggregate/table-point", &key]);
    let mut w: Vec<u64> =
        bytes[..8 * ED * s.st.vars()].as_chunks().0.iter().map(|x| u64::from_le_bytes(*x)).collect();
    let p: Vec<E> = w.as_chunks::<ED>().0.iter().map(|x| E(*x)).collect();
    let circs: Vec<&Circuit> = s.circs().iter().map(|c| &**c).collect();
    w.extend(eval_direct_refs(&s.st, &circs, &p).0);
    w
}

/// The stack and the parameters that a prefix holds.
fn shapes(prefix: &[u8]) -> Option<(Stack, Vec<Params>)> {
    let label = u64::from_le_bytes(prefix.get(..8)?.try_into().ok()?);
    let mut w = prefix.as_chunks().0.iter().map(|x| u64::from_le_bytes(*x) as usize).skip(3);
    let st = Stack { mu: w.next()?, m: w.next()?, lty: w.next()? };
    let kinds = (0..w.next()?)
        .map(|_| {
            let n = w.next()?;
            let mut x = w.by_ref().take(n).collect::<Vec<_>>().into_iter();
            let lay = Layout {
                mu: x.next()?,
                lu: x.next()?,
                nb: x.next().filter(|&zero| zero == 0).and(x.next())?,
                na: x.next()?,
                mi: x.next()?,
                sl: x.next()?,
                cut: x.next()?,
            };
            let format = match x.next()? {
                0 => ProofFormat::Inner,
                3 => ProofFormat::Level3((label >> 48) as u8),
                5 => ProofFormat::Outer(Frame { class: (label >> 48) as u8, gm: x.next()? }),
                _ => return None,
            };
            let levels = (0..x.next()?)
                .map(|_| {
                    if let ProofFormat::Outer(_) = format {
                        let (k, rate, grind, t) = (x.next()?, x.next()?, x.next()?, x.next()?);
                        let fam = vec![0; t.min(OUTER_QUERIES + 1)];
                        return Some(Level { k, rate, grind, ecap: 0, fam });
                    }
                    if let ProofFormat::Level3(_) = format {
                        let (k, rate, grind, t) = (x.next()?, x.next()?, x.next()?, x.next()?);
                        let fam = vec![0; t.min(LEVEL3_QUERIES + 1)];
                        return Some(Level { k, rate, grind, ecap: 0, fam });
                    }
                    let (k, rate, grind, ecap) = (x.next()?, x.next()?, x.next()?, x.next()?);
                    Some(Level {
                        k,
                        rate,
                        grind,
                        ecap,
                        fam: (0..x.next()?).map(|_| x.next()).collect::<Option<_>>()?,
                    })
                })
                .collect::<Option<_>>()?;
            Some(Params { lay, levels, format })
        })
        .collect::<Option<_>>()?;
    Some((st, kinds))
}

/// A system near category 3, from its pin.
#[cfg(not(feature = "module"))]
pub fn pinned_level3(f: crate::forms::level3::Form) -> Result<crate::forms::level3::Level3Prover, String> {
    let (prefix, terms, key) = pin_of(f)?;
    from_pin(f, prefix, terms, key)
}
/// The system with a second set of parameters, from its pin.
#[cfg(not(feature = "module"))]
pub(crate) fn with_pinned_set(
    q: crate::forms::level3::Level3Prover,
    param_set: crate::forms::common::ParamSet,
) -> Result<crate::forms::level3::Level3Prover, String> {
    let (prefix, _, key) = pin_of(crate::forms::level3::Form { param_set, ..q.form })?;
    with_set_of(q, param_set, prefix, key)
}
#[cfg(not(feature = "module"))]
fn with_set_of(
    q: crate::forms::level3::Level3Prover,
    param_set: crate::forms::common::ParamSet,
    prefix: &[u8],
    key: &[u64],
) -> Result<crate::forms::level3::Level3Prover, String> {
    let (_, k) = shapes(prefix).ok_or("the pin's prefix does not parse")?;
    let [r] = <[Params; 1]>::try_from(k).map_err(|_| "an outer system has one shape")?;
    let q = q.with_set(param_set, r)?;
    if q.at(param_set).is_none_or(|x| x.2[..] != *key) {
        return Err("the fast set built from the pin has another key".into());
    }
    Ok(q)
}
#[cfg(not(feature = "module"))]
type PinParts = (&'static [u8], &'static [u8], &'static [u64]);
#[cfg(not(feature = "module"))]
fn pin_of(f: crate::forms::level3::Form) -> Result<PinParts, String> {
    let p = aggregate_verify::prover::pins()
        .iter()
        .find(|p| p.pin.label == f.label())
        .ok_or("the form is not pinned")?;
    Ok((p.pin.prefix(), p.pin.terms(), &p.pin.key))
}
#[cfg(not(feature = "module"))]
fn from_pin(
    f: crate::forms::level3::Form,
    prefix: &[u8],
    terms: &[u8],
    key: &[u64],
) -> Result<crate::forms::level3::Level3Prover, String> {
    let (st, k) = shapes(prefix).ok_or("the pin's prefix does not parse")?;
    let [r] = <[Params; 1]>::try_from(k).map_err(|_| "an outer system has one shape")?;
    let held = Terms::decode(terms).map_err(|_| "the pin's list does not decode")?;
    let q = crate::forms::level3::Level3Prover::build_with(f, st, r, &|_, _| held.clone())?;
    if q.sys.key[..] != *key {
        return Err("the system built from the pin has another key".into());
    }
    Ok(q)
}

/// The pins of the two-layer form of this build.
pub(crate) fn two_layer_pins() -> &'static [aggregate_verify::prover::SystemPin] {
    use aggregate_verify::prover as pinned;
    if cfg!(feature = "module") { pinned::pins_module() } else { pinned::pins_ring() }
}
/// The systems of a class, each with both sets of parameters.
pub fn pinned_two_layer(class: two_layer::Class) -> Result<Vec<two_layer::TwoLayerProver>, String> {
    let pins = two_layer_pins();
    let parts = |f: two_layer::Form| -> Result<_, String> {
        let p = &pins.iter().find(|p| p.pin.label == f.label()).ok_or("the system is not pinned")?.pin;
        let (st, k) = shapes(p.prefix()).ok_or("the pin's prefix does not parse")?;
        let [r] = <[Params; 1]>::try_from(k).map_err(|_| "an outer system has one shape")?;
        let (terms, key) = (p.terms(), &p.key[..]);
        Ok((st, r, Terms::decode(terms).map_err(|_| "the pin's list does not decode")?, key))
    };
    let both = |rows: &[two_layer::Form]| -> Result<_, String> {
        let ((st, r, held, small), (_, fast, _, key)) = (parts(rows[0])?, parts(rows[1])?);
        let q = two_layer::TwoLayerProver::build(rows[0], st, r, &|_, _| held.clone())?
            .with_set(rows[1].param_set, fast)?;
        let same = q.sys.key[..] == *small && q.at(rows[1].param_set).is_some_and(|x| x.2[..] == *key);
        same.then_some(q).ok_or("the system built from the pin has another key".into())
    };
    let forms = two_layer::forms(class);
    if forms.is_empty() {
        return Err("the class is not listed".into());
    }
    forms.chunks(2).map(both).collect()
}

/// The systems for unregistered keys.
#[cfg(not(feature = "module"))]
pub fn pinned_any() -> Result<Vec<any_keys::AnyKeysProver>, String> {
    use rayon::prelude::*;
    let pins = aggregate_verify::prover::any::pins();
    let parts = |f: any_keys::Form| -> Result<_, String> {
        let p = &pins.iter().find(|p| p.pin.label == f.label()).ok_or("the system is not pinned")?.pin;
        let (st, k) = shapes(p.prefix()).ok_or("the pin's prefix does not parse")?;
        let [r] = &<[Params; 1]>::try_from(k).map_err(|_| "an outer system has one shape")?;
        let (terms, key) = (p.terms(), &p.key[..]);
        Ok((st, r.clone(), Terms::decode(terms).map_err(|_| "the pin's list does not decode")?, key))
    };
    let both = |&(ln, k, _): &(usize, usize, u8)| -> Result<_, String> {
        let [small, fast] = [any_keys::ParamSet::Small, any_keys::ParamSet::Fast]
            .map(|param_set| any_keys::Form { ln, k, param_set });
        let ((st, r, held, key), (_, other, _, other_key)) = (parts(small)?, parts(fast)?);
        let q = any_keys::AnyKeysProver::build(small, st, r, &|_, _| held.clone())?
            .with_set(fast.param_set, other)?;
        let same = q.sys.key[..] == *key && q.at(fast.param_set).is_some_and(|x| x.2[..] == *other_key);
        same.then_some(q).ok_or("the system built from the pin has another key".into())
    };
    let pinned = any_keys::CIRCUITS.iter().filter(|c| pins.iter().any(|p| p.class == c.2));
    if rayon::current_thread_index().is_none() {
        return pinned.map(both).collect();
    }
    let (short, long): (Vec<_>, Vec<_>) = pinned.partition(|c| c.1 == 1);
    let named = |c: &&(usize, usize, u8)| ((c.0, c.1), both(c));
    let (long, mut all): (Vec<_>, Vec<_>) = rayon::join(
        || long.par_iter().with_max_len(1).map(named).collect(),
        || short.iter().map(named).collect(),
    );
    all.extend(long);
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// The middle system of a class, and the outer systems over it.
#[cfg(not(feature = "module"))]
pub fn pinned_tree(class: tree::Class) -> Result<(tree::MiddleProver, Vec<tree::TreeProver>), String> {
    use aggregate_verify::prover as pins;
    let parts = |label: u64| -> Result<_, String> {
        let mut all = pins::pins_middle().iter().chain(pins::pins_tree().iter().map(|p| &p.pin));
        let p = all.find(|p| p.label == label).ok_or("the system is not pinned")?;
        let (st, k) = shapes(p.prefix()).ok_or("the pin's prefix does not parse")?;
        let [params] = <[Params; 1]>::try_from(k).map_err(|_| "a system of the tree has one shape")?;
        let (terms, key) = (p.terms(), &p.key[..]);
        let held = Terms::decode(terms).map_err(|_| "the pin's list does not decode")?;
        Ok((st, params, held, key))
    };
    let same = |built: &[u64], key: &[u64]| {
        (built == key).then_some(()).ok_or("the system built from the pin has another key")
    };
    let (st, m, held, key) = parts(class.label())?;
    let middle = tree::MiddleProver::build(class, st, m, &|_, _| held.clone())?;
    same(&middle.sys.key, key)?;
    let top = |k: usize| -> Result<_, String> {
        let form = |param_set| tree::Form { class, k, param_set };
        let (st, r, held, key) = parts(form(tree::ParamSet::Small).label())?;
        let top = tree::TreeProver::build(form(tree::ParamSet::Small), &middle, st, r, &|_, _| held.clone())?;
        same(&top.sys.key, key)?;
        let (_, r, _, key) = parts(form(tree::ParamSet::Fast).label())?;
        let top = top.with_set(tree::ParamSet::Fast, r)?;
        same(top.at(tree::ParamSet::Fast).ok_or("no fast set")?.2, key)?;
        Ok(top)
    };
    let tops = tree::CHILDREN.into_iter().map(top).collect::<Result<_, _>>()?;
    Ok((middle, tops))
}

#[cfg(test)]
mod audit;
