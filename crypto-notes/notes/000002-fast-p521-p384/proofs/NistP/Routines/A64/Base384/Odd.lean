import NistP.Cores.A64P384.Recode
/-! # The odd one of k and n − k, as the code finds it and as `signsFn` does -/
namespace NistP.Routines.A64.Base384
open Isa NistP.Word NistP.Arith NistP.Cores.A64P384 NistP.Cores.P384Adx

def oddFn : Fn := ⟨6, [
   .op .sub (.c 0xecec196accc52973) (.n 0) (.c 0), .op (.borrow 64) (.c 0xecec196accc52973) (.n 0) (.c 0),
   .op .sbb (.c 0x581a0db248b0a77a) (.n 1) (.n 7), .op (.borrow 64) (.c 0x581a0db248b0a77a) (.n 1) (.n 7),
   .op .sbb (.c 0xc7634d81f4372ddf) (.n 2) (.n 9), .op (.borrow 64) (.c 0xc7634d81f4372ddf) (.n 2) (.n 9),
   .op .sbb (.c 0xffffffffffffffff) (.n 3) (.n 11), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 3) (.n 11),
   .op .sbb (.c 0xffffffffffffffff) (.n 4) (.n 13), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 4) (.n 13),
   .op .sbb (.c 0xffffffffffffffff) (.n 5) (.n 15), .op (.borrow 64) (.c 0xffffffffffffffff) (.n 5) (.n 15),
   .cat [⟨.n 0, 0, 1⟩], .op .eqz (.n 18) (.c 0) (.c 0), .op .sub (.c 0) (.n 19) (.c 0), .op .ltu (.n 19) (.c 1) (.c 0),
   .op .mux (.n 21) (.n 0) (.n 6), .op .mux (.n 21) (.n 1) (.n 8), .op .mux (.n 21) (.n 2) (.n 10),
   .op .mux (.n 21) (.n 3) (.n 12), .op .mux (.n 21) (.n 4) (.n 14), .op .mux (.n 21) (.n 5) (.n 16)],
  [.n 22, .n 23, .n 24, .n 25, .n 26, .n 27, .n 20, .c 1, .c 0, .c 0]⟩

/-- The lowest bit is written as the 1 that it is. -/
def oddAlt : Fn := ⟨6, oddBody ++ [.cat [⟨.c 1, 0, 1⟩, ⟨.n 21, 1, 63⟩]], [.n 27, .n 22, .n 23, .n 24, .n 25, .n 26, .n 7, .c 1, .c 0, .c 0]⟩

theorem low_bit (σ : Nat → W) (w : W) (h : σ 0 = w) : (catEval σ [⟨.n 0, 0, 1⟩]).toNat = w.toNat % 2 := by
  simp only [catEval, catNat, atom_n, h, BitVec.toNat_ofNat]; omega

theorem odd_again (σ : Nat → W) {w : W} (h : w.toNat % 2 = 1) (hw : σ 21 = w) : catEval σ [⟨.c 1, 0, 1⟩, ⟨.n 21, 1, 63⟩] = w := by
  have := w.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [catEval, catNat, atom_n, atom_c, hw, BitVec.toNat_ofNat, show (1 : W).toNat = 1 from rfl]; omega

theorem less_even {w : W} (h : w.toNat % 2 = 0) : (Op.eval .sub 0xecec196accc52973 w 0).toNat % 2 = 1 := by
  have := w.isLt
  have p := sbb_pair (a := 0xecec196accc52973) (b := w) (c := 0) (r := Op.eval .sub 0xecec196accc52973 w 0) (by simp [Op.eval]) rfl (by decide)
  have c : (0xecec196accc52973 : W).toNat % 2 = 1 := by decide
  have z : (0 : W).toNat = 0 := rfl
  omega

theorem pick0 (x y : W) : Op.eval .mux (Op.eval .ltu (Op.eval .eqz 0 0 0) 1 0) x y = y := rfl
theorem pick1 (x y : W) : Op.eval .mux (Op.eval .ltu (Op.eval .eqz 1 0 0) 1 0) x y = x := rfl

theorem odd_alt (F : Calls) (x : List W) : oddFn.eval F x = oddAlt.eval F x := by
  have i1 := fun i h => oddFn.nodes_in F x i h
  have s1 := oddFn.nodes_sat F x rfl
  have i2 := fun i h => oddAlt.nodes_in F x i h
  have s2 := oddAlt.nodes_sat F x rfl
  unfold Fn.eval
  generalize oddFn.nodes F.fn x = σ at i1 s1
  generalize oddAlt.nodes F.fn x = τ at i2 s2
  have e (i) (h : i < 6) : σ i = τ i := (i1 i h).trans (i2 i h).symm
  simp only [oddFn, oddAlt, oddBody, List.cons_append, List.nil_append, Sat, Stmt.Sat, Stmt.width, atom_c, atom_n, Nat.reduceAdd, e, Nat.reduceLT] at s1 s2
  obtain ⟨d0, b0, d1, b1, d2, b2, d3, b3, d4, b4, d5, -, l, z, m, c, k0, k1, k2, k3, k4, k5, -⟩ := s1
  obtain ⟨s', m', d0', b0', d1', b1', d2', b2', d3', b3', d4', b4', d5', z', c', j0, j1, j2, j3, j4, j5, t, -⟩ := s2
  rw [← b0', ] at b0; rw [← d0'] at d0
  rw [b0, ← d1'] at d1; rw [b0, ← b1'] at b1; rw [b1, ← d2'] at d2; rw [b1, ← b2'] at b2; rw [b2, ← d3'] at d3; rw [b2, ← b3'] at b3
  rw [b3, ← d4'] at d4; rw [b3, ← b4'] at b4; rw [b4, ← d5'] at d5
  rw [s', even_mask] at m'
  rw [c', z', m', mux_ones] at j0 j1 j2 j3 j4 j5
  have low : (σ 18).toNat = (τ 0).toNat % 2 := by rw [l]; exact low_bit _ _ (e 0 (by decide))
  have one {w : W} (h : w.toNat % 2 = 1) (hw : τ 21 = w) : τ 27 = w := by rw [t]; exact odd_again _ h hw
  change [σ 22, σ 23, σ 24, σ 25, σ 26, σ 27, σ 20, 1, 0, 0] = [τ 27, τ 22, τ 23, τ 24, τ 25, τ 26, τ 7, 1, 0, 0]
  rcases Nat.mod_two_eq_zero_or_one (τ 0).toNat with h | h
  · have : σ 18 = 0 := BitVec.eq_of_toNat_eq (low.trans h)
    rw [c, z, this] at k0 k1 k2 k3 k4 k5
    simp only [h, ne_eq, Nat.zero_ne_one, not_false_eq_true, decide_true, ite_true] at j0 j1 j2 j3 j4 j5 m'
    rw [one (w := τ 8) (d0' ▸ less_even h) j0, k0, k1, k2, k3, k4, k5, j1, j2, j3, j4, j5, m, z, this, m', d0, d1, d2, d3, d4, d5]; simp only [pick0]; congr 6
  · have : σ 18 = 1 := BitVec.eq_of_toNat_eq (low.trans h)
    rw [c, z, this] at k0 k1 k2 k3 k4 k5
    simp only [h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false] at j0 j1 j2 j3 j4 j5 m'
    rw [one h j0, k0, k1, k2, k3, k4, k5, j1, j2, j3, j4, j5, m, z, this, m']; simp only [pick1]; congr 6

end NistP.Routines.A64.Base384
