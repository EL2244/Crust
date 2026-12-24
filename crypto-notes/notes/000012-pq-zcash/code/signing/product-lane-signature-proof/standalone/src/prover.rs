//! The prover's committed table, and the faults that tests can plant in it.
use crate::code::Row;
use crate::field::F;
use crate::oracle::{Coins, Nonce};
use crate::ring::E;
use crate::setup::Setup;

/// All empty for an honest prover.
#[derive(Clone, Default)]
pub struct Faults {
    /// Skip the test of the witness and the check of the finished proof.
    pub unchecked: bool,
    /// A wrong product in this triple over F, or in the one over E.
    pub triple: Option<usize>, pub triple_e: bool,
    /// One added to the true value of the message under this pad in F or in E.
    pub message: Option<usize>, pub message_e: Option<usize>,
    /// Bits flipped in the late words, in e_0 or in the pin's answer.
    pub late: [u64; 2], pub e0: bool, pub pin: bool,
    /// The folded row is changed so that it passes the check of step 8.
    pub fold: bool,
    /// At the end of each sumcheck, a false value that makes its final test hold: factor number 0, 1 or 2 and then s_0. With 3, a false v_o.
    pub lie: Option<usize>,
    /// The last round of step 6 is shifted by the sum of the earlier zero claims, so that all of them add to zero.
    pub cancel: bool,
    /// A bit flipped in this node of level 8 of the trees.
    pub node: Option<usize>,
    /// Another nonce rule at this call of the transcript.
    pub nonce: Option<(u64, Nonce)>,
    /// When reading another proof, set each pad so that the message agrees.
    pub adapt: bool,
}

pub struct Prover {
    /// The words b_w, the masks included.
    pub b: Vec<u64>,
    /// The rows of W, the two components of G, and U_0.
    pub rows: Vec<Row>,
    pub faults: Faults,
}
impl Prover {
    /// Draws, in this order, the pads in E, the masks, u_0 and u_1, and the other uniform entries row by row.
    pub fn new(st: &Setup, witness: &[u64], coins: &mut Coins, faults: Faults) -> Prover {
        let rel = &st.instance.relation;
        let mut p = Prover { b: witness.to_vec(), rows: vec![[0; 256]; st.rows + 3], faults };
        for k in 0..18 { let e = coins.e(); p.set_pad_e(st, k, e); }
        p.b.extend(coins.words(128 * st.rows - rel.words));
        p.b[rel.late..rel.late + 2].copy_from_slice(&coins.words(2));
        for (r, (row, width)) in p.rows.iter_mut().zip(st.widths()).enumerate() {
            let from = if r < st.rows { 128 } else { 0 };
            row[from..width].copy_from_slice(&coins.words(width - from));
        }
        p.products(st);
        for w in 0..128 * st.rows { p.rows[w / 128][w % 128] = p.b[w]; }
        p
    }
    /// Sets the third pad of every triple, in F and in E.
    pub fn products(&mut self, st: &Setup) {
        for (n, &k) in st.triples.iter().enumerate() { let error = F::k((self.faults.triple == Some(n)) as u64); self.set_pad(st, k + 2, self.pad(st, k) * self.pad(st, k + 1) + error); }
        self.set_pad_e(st, 18, self.pad_e(st, 16) * self.pad_e(st, 17) + E::ONE.scale(self.faults.triple_e as u32));
    }
    pub fn pad(&self, st: &Setup, k: usize) -> F { F([0, 1].map(|i| { let (r, c) = st.zone_entry(2 * k + i); self.rows[r][c] })) }
    pub fn set_pad(&mut self, st: &Setup, k: usize, v: F) { for i in 0..2 { let (r, c) = st.zone_entry(2 * k + i); self.rows[r][c] = v.0[i]; } }
    pub fn pad_e(&self, st: &Setup, k: usize) -> E { E(st.instance.relation.pads.values(&self.b)[6 * k..6 * k + 6].try_into().unwrap()) }
    pub fn set_pad_e(&mut self, st: &Setup, k: usize, v: E) {
        let pads = &st.instance.relation.pads;
        for j in 0..6 { pads.set(&mut self.b, 6 * k + j, v.0[j] as u64); }
        for w in pads.at / 64..pads.at / 64 + 46 { self.rows[w / 128][w % 128] = self.b[w]; }
    }
    pub fn g(&self, st: &Setup, p: usize) -> F { F([self.rows[st.rows][p], self.rows[st.rows + 1][p]]) }
    pub fn set_g(&mut self, st: &Setup, p: usize, v: F) { (self.rows[st.rows][p], self.rows[st.rows + 1][p]) = (v.0[0], v.0[1]); }
}
