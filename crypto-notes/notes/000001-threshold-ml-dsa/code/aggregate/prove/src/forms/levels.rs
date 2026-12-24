//! Parameters of the commitment for the systems' shapes, as pins give them. Nothing rests on this module: a
//! system's key hashes the parameters, and its builder checks them.

use crate::outer::layout::Layout;
use crate::outer::params::Frame;
use crate::outer::params::LEVEL3_QUERIES;
use crate::outer::params::Level;
use crate::outer::params::OUTER_QUERIES;
use crate::outer::params::Params;
use crate::outer::params::ProofFormat;

/// Parameters of the outer format from gm and (k, rate, grind, queries) for each level.
pub(crate) fn outer_params(lay: Layout, class: u8, gm: usize, levels: &[[usize; 4]]) -> Params {
    let level = |&[k, rate, grind, t]: &[usize; 4]| Level { k, rate, fam: vec![0; t], grind, ecap: 0 };
    Params {
        lay,
        levels: levels.iter().map(level).collect(),
        format: ProofFormat::Outer(Frame { class, gm }),
    }
}
/// outer_params from a pin written "gm:k,rate,grind,t:...". None where the text does not parse or the
/// parameters are not valid. The system's ledger judges them.
pub fn outer_spec(lay: Layout, class: u8, spec: &str) -> Option<Params> {
    let (gm, rest) = spec.split_once(':')?;
    let level = |l: &str| {
        let v: Vec<usize> = l.split(',').map(|x| x.trim().parse().ok()).collect::<Option<_>>()?;
        <[usize; 4]>::try_from(v).ok().filter(|l| l[3] <= OUTER_QUERIES)
    };
    let levels: Vec<_> = rest.split(':').map(level).collect::<Option<_>>()?;
    Some(outer_params(lay, class, gm.trim().parse().ok()?, &levels)).filter(Params::valid)
}

/// Parameters of the category 3 format from a pin written "k,rate,grind,t:...". None where the text does not
/// parse or the parameters are not valid. The system's ledger judges them.
pub fn level3_spec(lay: Layout, class: u8, spec: &str) -> Option<Params> {
    let level = |l: &str| {
        let v: Vec<usize> = l.split(',').map(|x| x.trim().parse().ok()).collect::<Option<_>>()?;
        let [k, rate, grind, t] = <[usize; 4]>::try_from(v).ok()?;
        (t <= LEVEL3_QUERIES).then(|| Level { k, rate, fam: vec![0; t], grind, ecap: 0 })
    };
    let levels = spec.split(':').map(level).collect::<Option<_>>()?;
    Some(Params { lay, levels, format: ProofFormat::Level3(class) }).filter(Params::valid)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_count_of_queries_is_bounded_before_it_is_used() {
        let lay = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        assert!(outer_spec(lay, 16, &format!("9:6,2,20,{}", usize::MAX)).is_none())
    }
    #[test]
    fn a_huge_fold_or_rate_is_refused() {
        let lay = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        let valid =
            |k: usize, rate: usize| outer_spec(lay, 16, &format!("9:{k},{rate},20,9:4,2,20,9")).is_some();
        assert_eq!([valid(6, 2), valid(usize::MAX, 2), valid(6, usize::MAX)], [true, false, false])
    }
}
