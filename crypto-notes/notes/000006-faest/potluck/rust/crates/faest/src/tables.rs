//! The CRT tables of Section 6.2.
//!
//! The specification does not print them, so they are regenerated from its Appendix B by
//! `tools/crt_tables.py`. They equal the tables of the FAEST team's code, version 3.0.3.

use crate::params::{EM_128F, Params};
use std::sync::OnceLock;
use tf_core::{BitMatrix, Gf128};

/// Public linear maps. In each matrix a row is an output bit and a lane is an input bit.
pub struct Tables {
    /// The modulus `M_i` of each vector; bit `t` is the coefficient of `x^t`.
    pub moduli: Vec<u16>,
    /// `W_crt`, 128 by `n_delta`: from residues to a field element.
    pub w_crt: BitMatrix,
    /// 128 by 128: `W_crt` on the residues, plus the last `w_grind` bits times `M_tree`.
    pub w_mask: BitMatrix,
    /// `W_tree`, 128 by `n_delta`.
    pub w_tree: BitMatrix,
    /// `W_gate`, 128 by `N_MULT`.
    pub w_gate: BitMatrix,
    /// `F`, `N_MULT` by 128: each gate's input from the mask.
    pub f: BitMatrix,
    /// `G`, `N_MULT` by `n_delta`: each gate's input from the challenge.
    pub g: BitMatrix,
}

mod fast {
    include!("../tables/128-17-8.rs");
}
mod small {
    include!("../tables/128-11-7.rs");
}

pub(crate) fn of(params: &Params) -> &Tables {
    static FAST: OnceLock<Tables> = OnceLock::new();
    static SMALL: OnceLock<Tables> = OnceLock::new();
    if params.tau == EM_128F.tau {
        FAST.get_or_init(|| {
            build(&fast::MODULI, &fast::W_MASK, &fast::W_TREE, &fast::W_GATE, &fast::F, &fast::G)
        })
    } else {
        SMALL.get_or_init(|| {
            build(&small::MODULI, &small::W_MASK, &small::W_TREE, &small::W_GATE, &small::F, &small::G)
        })
    }
}

/// The `W` matrices are listed by columns, `F` and `G` by rows.
fn build(
    moduli: &[u16],
    w_mask: &[u128],
    w_tree: &[u128],
    w_gate: &[u128],
    f: &[u128],
    g: &[u128],
) -> Tables {
    let (w_mask, n_delta) = (rows(w_mask).transpose(), w_tree.len());
    Tables {
        moduli: moduli.to_vec(),
        w_crt: w_mask.slice_lanes(0..n_delta),
        w_mask,
        w_tree: rows(w_tree).transpose(),
        w_gate: rows(w_gate).transpose(),
        f: rows(f),
        g: rows(g).slice_lanes(0..n_delta),
    }
}

fn rows(words: &[u128]) -> BitMatrix {
    let mut elements = Vec::with_capacity(words.len());
    for i in 0..words.len() {
        elements.push(Gf128::new(words[i]));
    }
    BitMatrix::from_elements(&elements)
}
