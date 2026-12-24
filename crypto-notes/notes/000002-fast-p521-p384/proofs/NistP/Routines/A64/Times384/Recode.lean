import NistP.Cores.A64P384.Recode
/-! # The recoding of the scalar -/
set_option exponentiation.threshold 800
namespace NistP.Routines.A64.Times384
open Isa NistP.Word NistP.Arith NistP.Shell NistP.Cores NistP.Cores.P384Adx NistP.Cores.A64P384

/-- The odd one of `k` and `n - k`, then `n + 102` in place of `n - 102` with the other sign, and the shift. -/
def recodeFn : Fn := ⟨6, [
   .op .sub (.c 0xecec196accc52973) (.n 0) (.c 0), .op (.borrow 64) (.c 0xecec196accc52973) (.n 0) (.c 0),
   .op .sbb (.c 0x581a0db248b0a77a) (.n 1) (.n 7), .op (.borrow 64) (.c 0x581a0db248b0a77a) (.n 1) (.n 7),
   .op .sbb (.c 0xc7634d81f4372ddf) (.n 2) (.n 9), .op (.borrow 64) (.c 0xc7634d81f4372ddf) (.n 2) (.n 9),
   .op .sbb (.c 0xffffffffffffffff) (.n 3) (.n 11), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 3) (.n 11),
   .op .sbb (.c 0xffffffffffffffff) (.n 4) (.n 13), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 4) (.n 13),
   .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 15), .cat [⟨.n 0, 0, 1⟩], .op .eqz (.n 17) (.c 0) (.c 0),
   .op .sub (.c 0) (.n 18) (.c 0), .op .ltu (.n 18) (.c 1) (.c 0),
   .op .mux (.n 20) (.n 0) (.n 6), .op .mux (.n 20) (.n 1) (.n 8), .op .mux (.n 20) (.n 2) (.n 10),
   .op .mux (.n 20) (.n 3) (.n 12), .op .mux (.n 20) (.n 4) (.n 14), .op .mux (.n 20) (.n 5) (.n 16),
   .op .xor (.n 21) (.c 0xecec196accc5290d) (.c 0), .op .xor (.n 22) (.c 0x581a0db248b0a77a) (.c 0), .op .xor (.n 23) (.c 0xc7634d81f4372ddf) (.c 0),
   .op .xor (.n 24) (.c 0xffffffffffffffff) (.c 0), .op .xor (.n 25) (.c 0xffffffffffffffff) (.c 0), .op .xor (.n 26) (.c 0xffffffffffffffff) (.c 0),
   .op .or (.n 27) (.n 28) (.c 0), .op .or (.n 29) (.n 33) (.c 0), .op .or (.n 30) (.n 34) (.c 0), .op .or (.n 31) (.n 35) (.c 0), .op .or (.n 32) (.n 36) (.c 0),
   .op .eqz (.n 37) (.c 0) (.c 0), .op .xor (.n 19) (.c 0xffffffffffffffff) (.c 0), .op .ltu (.n 38) (.c 1) (.c 0),
   .op .mux (.n 40) (.n 19) (.n 39), .op .mux (.n 40) (.c 0) (.c 0xcc), .op .add (.n 21) (.n 42) (.c 0),
   .cat [⟨.n 43, 1, 63⟩, ⟨.n 22, 0, 1⟩], .cat [⟨.n 22, 1, 63⟩, ⟨.n 23, 0, 1⟩],
   .cat [⟨.n 23, 1, 63⟩, ⟨.n 24, 0, 1⟩], .cat [⟨.n 24, 1, 63⟩, ⟨.n 25, 0, 1⟩],
   .cat [⟨.n 25, 1, 63⟩, ⟨.n 26, 0, 1⟩], .cat [⟨.n 26, 1, 63⟩, ⟨.c 1, 0, 1⟩]],
  [.n 44, .n 45, .n 46, .n 47, .n 48, .n 49, .n 41]⟩

theorem recode_words (F : Calls) (x : List W) (lt : wv (sub x 0 6) < params384.n) :
    wv (sub (recodeFn.eval F x) 0 6) = Models.Portable.halved 384 (Models.Portable.recode params384.n (wv (sub x 0 6))).1 ∧
      (recodeFn.eval F x).getD 6 0 = ones (Models.Portable.recode params384.n (wv (sub x 0 6))).2 := by
  have hin := fun i h => recodeFn.nodes_in F x i h
  have hs := recodeFn.nodes_sat F x (by decide +kernel)
  unfold Fn.eval
  generalize recodeFn.nodes F.fn x = σ at hin hs
  have e0 : sub x 0 6 = seg σ 0 6 := seg_congr fun k hk => (hin _ (show 0 + k < 6 by omega)).symm
  rw [e0] at lt ⊢
  simp only [recodeFn, Sat, Stmt.Sat, Stmt.width, atom_c, atom_n, Nat.reduceAdd] at hs
  obtain ⟨d0, b0, d1, b1, d2, b2, d3, b3, d4, b4, d5, s, y, m, c, k0, k1, k2, k3, k4, k5, x0, x1, x2, x3, x4, x5, o1, o2, o3, o4, o5, z, m', c', t, d, a, h0, h1, h2, h3, h4, h5, -⟩ := hs
  have hn : params384.n = 39402006196394479212279040100143613805079739270465446667946905279627659399113263569398956308152294913554433653942643 := rfl
  obtain ⟨eK, em⟩ : wv (seg σ 21 6) = (makeOdd params384.n (wv (seg σ 0 6))).1 ∧ σ 19 = ones (makeOdd params384.n (wv (seg σ 0 6))).2 := by
    have d0 : σ 6 = Op.eval .sbb 0xecec196accc52973 (σ 0) 0 := d0.trans (by simp [Op.eval])
    have p0 := sbb_pair d0 b0 (by decide)
    have p1 := sbb_pair d1 b1 p0.2
    have p2 := sbb_pair d2 b2 p1.2
    have p3 := sbb_pair d3 b3 p2.2
    have p4 := sbb_pair d4 b4 p3.2
    have p5 := sbb_pair d5 rfl p4.2
    have par : wv (seg σ 0 6) % 2 = (σ 0).toNat % 2 := by simp only [seg, val, Nat.reducePow]; omega
    have s : σ 17 = .ofNat 64 ((σ 0).toNat % 2) := by rw [s]; simp [catEval, catNat, atom_n]
    unfold makeOdd
    rw [par]
    rcases Nat.mod_two_eq_zero_or_one (σ 0).toNat with h | h <;> rw [h] at s ⊢ <;> rw [y, s] at m c <;> rw [c] at k0 k1 k2 k3 k4 k5
    · refine ⟨?_, m⟩
      replace k0 : σ 21 = σ 6 := k0; replace k1 : σ 22 = σ 8 := k1; replace k2 : σ 23 = σ 10 := k2
      replace k3 : σ 24 = σ 12 := k3; replace k4 : σ 25 = σ 14 := k4; replace k5 : σ 26 = σ 16 := k5
      have := (σ 6).isLt; have := (σ 8).isLt; have := (σ 10).isLt; have := (σ 12).isLt; have := (σ 14).isLt; have := (σ 16).isLt
      simp only [Nat.zero_ne_one, ite_false, seg, Nat.reduceAdd, Nat.zero_add, k0, k1, k2, k3, k4, k5, val, hn, Nat.reducePow, BitVec.reduceToNat] at *
      omega
    · refine ⟨?_, m⟩
      replace k0 : σ 21 = σ 0 := k0; replace k1 : σ 22 = σ 1 := k1; replace k2 : σ 23 = σ 2 := k2
      replace k3 : σ 24 = σ 3 := k3; replace k4 : σ 25 = σ 4 := k4; replace k5 : σ 26 = σ 5 := k5
      simp only [ite_true, seg, Nat.reduceAdd, Nat.zero_add, k0, k1, k2, k3, k4, k5]
  rw [show Models.Portable.recode params384.n (wv (seg σ 0 6)) = avoid params384.n (params384.n - 102) (makeOdd params384.n (wv (seg σ 0 6))) from
    (ite_eq_left (by decide +kernel)).trans (by rw [show badScalar params384.n 6 = params384.n - 102 by decide +kernel])]
  generalize makeOdd params384.n (wv (seg σ 0 6)) = q at eK em
  have x0 := xor_zero x0; have x1 := xor_zero x1; have x2 := xor_zero x2; have x3 := xor_zero x3; have x4 := xor_zero x4; have x5 := xor_zero x5
  have o1 := or_zero o1; have o2 := or_zero o2; have o3 := or_zero o3; have o4 := or_zero o4; have o5 := or_zero o5
  have sh := P384Adx.shifted (half_nodes h0) (half_nodes h1) (half_nodes h2) (half_nodes h3) (half_nodes h4) (half_top h5)
  change wv [σ 44, σ 45, σ 46, σ 47, σ 48, σ 49] = _ ∧ σ 41 = _
  have := (σ 21).isLt; have := (σ 22).isLt; have := (σ 23).isLt; have := (σ 24).isLt; have := (σ 25).isLt; have := (σ 26).isLt
  simp only [BitVec.reduceToNat] at x0 x1 x2 x3 x4 x5
  have hit : σ 37 = 0 ↔ q.1 = params384.n - 102 := by
    rw [← eK, BitVec.toNat_eq, show (0 : W).toNat = 0 from rfl, o5, o4, o3, o2, o1, x0, x1, x2, x3, x4, x5, hn]
    simp only [seg, val, Nat.reduceAdd, Nat.reducePow]
    omega
  rw [sh, avoid, Models.Portable.halved]
  by_cases e : q.1 = params384.n - 102
  · have z : σ 38 = 1 := by rw [z, hit.2 e]; rfl
    have d : σ 42 = 204 := by rw [d, c', z]; rfl
    have a : (σ 43).toNat = (σ 21).toNat + 204 := by
      have : (σ 21).toNat = 0xecec196accc5290d := by rw [e, hn] at eK; simp only [seg, val, Nat.reduceAdd, Nat.reducePow] at eK; omega
      rw [a, d]; simp only [Op.eval, BitVec.toNat_add, BitVec.reduceToNat]; omega
    rw [ite_eq_left e]
    refine ⟨?_, by rw [t, c', z, m', em]; cases q.2 <;> rfl⟩
    rw [e, hn] at eK
    simp only [seg, val, Nat.reduceAdd, Nat.reducePow, hn, a] at eK ⊢
    omega
  · have z : σ 38 = 0 := by
      rw [z]; simp only [Op.eval, mt hit.1 e]; rfl
    have d : σ 42 = 0 := by rw [d, c', z]; rfl
    have a : σ 43 = σ 21 := by rw [a, d]; simp [Op.eval]
    rw [ite_eq_right e, a, ← eK]
    exact ⟨rfl, by rw [t, c', z, em]; rfl⟩

theorem recode_meets (F : Calls) :
    Meets params384.p (baseIn params384.n fmt384) A64P384.digitsSide (recodeFn.eval F) (Recodes (Models.Portable.recode params384.n)) :=
  recodes_of (fun k hk => by
    have := makeOdd_le hk
    have b : badScalar params384.n 6 = params384.n - 102 := by decide +kernel
    have : 102 < params384.n := by decide +kernel
    unfold Models.Portable.recode avoid
    split
    · split
      · simp only [b]; omega
      · assumption
    · assumption) (recode_words F)

end NistP.Routines.A64.Times384
