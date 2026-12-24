//! The segment relation R0 to R9 as a circuit of BLAKE3 calls, with ternary trees.
pub mod few;
pub mod ledger;
pub mod relation;
pub mod run;
pub mod tree;

/// Hash domains. A call's tweak is `base::app(domain, index)`.
pub mod dom {
    macro_rules! doms { ($($n:ident),*) => { #[allow(non_camel_case_types, dead_code)] enum E { First = 99, $($n),* } $(pub const $n: u64 = E::$n as u64;)* } }
    doms!(
        ANC, SCHED, CT, RT, MAP, TAB, RCD, BM, LS, ST, ID, NXT, NF, MSG, LAB, LOT, ADDR, OWN, NOTE, RHO, BL, REC, STMT,
        GAMMA, FEW_SK, FEW_LEAF, FEW_NODE, FEW_ROOTS, FEW_TOP, FEW_DIG, FEW_R
    );
}
