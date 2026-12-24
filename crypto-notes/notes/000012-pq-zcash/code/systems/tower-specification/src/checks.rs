//! Names of the checks, as in the Lean model. Any of them can be switched off for a negative test.
//! The names that begin with I_ stand for inputs of hashes; switching one off replaces the input by 0.

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Ck(pub u8);

macro_rules! checks {
    ($($id:ident = $name:literal),* $(,)?) => {
        #[allow(non_camel_case_types)]
        enum Order { $($id),* }
        $(pub const $id: Ck = Ck(Order::$id as u8);)*
        const NAMES: &[&str] = &[$($name),*];
    };
}
checks! {
    ANC = "anc", XE = "xe", LINK = "link", CELL = "cell", NEW1 = "new1", NEW_OK = "newOk", KEEP = "keep", RHO = "rho",
    CLR_U = "clrU", HAS_U = "hasU", X1 = "x1", WMAX = "wmax", CAPW = "capw", FEE = "fee", CM_F = "cmF", RNG = "rng",
    G0 = "g0", G1 = "g1", PATH = "path", CLR = "clr", KIND = "kind", VZERO = "vzero", GAP_IN = "gapIn", GAP_LO = "gapLo", GAP_HI = "gapHi",
    GAP_MK = "gapMk", GAP_AT = "gapAt", COVER = "cover", S_OPEN = "sOpen", S_LO = "sLo", S_HI = "sHi", S_SIG = "sSig",
    LIFT_AN = "liftAn", LIFT_IN = "liftIn", COUNT = "count", NODUP = "nodup", VBAL = "vbal", BRANCH = "branch",
    EXPIRY = "expiry", IDX = "idx", KNOWN = "known", AGE = "age", P0 = "p0", P1 = "p1", ROOM = "room",
    COVER_V = "coverV", COVER_S = "coverS", LN_ONCE = "lnOnce", LN_FUND = "lnFund", LN_POOL = "lnPool", MINT = "mint",
    ONE = "one", D_CELL = "dCell", D_LEN = "dLen", D_TMP = "dTmp", D_NET = "dNet", D_VIRT = "dVirt", D_SOME = "dSome",
    W_PK = "wPk", W_LEAF = "wLeaf", W_SPENT = "wSpent", SHAPE = "shape",
    I_PK_O = "i_pk_o", I_MK_NK = "i_mk_nk", I_MK_PSI = "i_mk_psi", I_PSI = "i_psi", I_PAD_RHO = "i_pad_rho",
    I_A = "i_a", I_A_KIND = "i_a_kind", I_F_K = "i_f_k", I_F_W = "i_f_w", I_F_CAP = "i_f_cap", I_L_S = "i_L_s",
    I_L_RHO = "i_L_rho", I_L_OWED = "i_L_owed", I_L_X = "i_L_x", I_RK_O = "i_rk_o", I_AL_RNG = "i_al_rng",
    I_CMF_A = "i_cmF_A", I_M_MEMO = "i_m_memo", I_M_VBAL = "i_m_vbal", I_M_CTX = "i_m_ctx", I_M_LANE = "i_m_lane",
    I_M_N = "i_m_n", I_MSG_RNG = "i_msg_rng", I_AN_E = "i_an_e", I_NF_J = "i_nf_j",
}

/// The check with number i, written (i) in the specification.
pub const fn slot(i: u8) -> Ck {
    Ck(128 + i)
}

impl std::fmt::Debug for Ck {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        if self.0 >= 128 {
            write!(f, "({})", self.0 - 128)
        } else {
            write!(f, "{}", NAMES[self.0 as usize])
        }
    }
}

/// Passed, or the first check that failed.
pub type Verdict<T = ()> = Result<T, Ck>;
