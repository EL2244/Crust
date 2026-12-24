import NistP.Cores.P521Ifma256.Scalar
/-! # The scalar of [k]G: k plus a constant -/
set_option exponentiation.threshold 600
namespace NistP.Cores.P521Ifma256
open Isa NistP.Arith

/-- The words of the sum of nine input words and nine constant words. -/
def addFn (c0 c1 c2 c3 c4 c5 c6 c7 c8 : W) : Fn :=
  ⟨9, [.op .add (.n 0) (.c c0) (.c 0), .op (.carry 64) (.n 0) (.c c0) (.c 0),
    .op .adc (.n 1) (.c c1) (.n 10), .op (.carry 64) (.n 1) (.c c1) (.n 10),
    .op .adc (.n 2) (.c c2) (.n 12), .op (.carry 64) (.n 2) (.c c2) (.n 12),
    .op .adc (.n 3) (.c c3) (.n 14), .op (.carry 64) (.n 3) (.c c3) (.n 14),
    .op .adc (.n 4) (.c c4) (.n 16), .op (.carry 64) (.n 4) (.c c4) (.n 16),
    .op .adc (.n 5) (.c c5) (.n 18), .op (.carry 64) (.n 5) (.c c5) (.n 18),
    .op .adc (.n 6) (.c c6) (.n 20), .op (.carry 64) (.n 6) (.c c6) (.n 20),
    .op .adc (.n 7) (.c c7) (.n 22), .op (.carry 64) (.n 7) (.c c7) (.n 22),
    .op .adc (.n 8) (.c c8) (.n 24)],
   [.n 9, .n 11, .n 13, .n 15, .n 17, .n 19, .n 21, .n 23, .n 25]⟩

open Shell in
theorem addFn_num (F : Calls) (c0 c1 c2 c3 c4 c5 c6 c7 c8 : W) (ht : c8.toNat < 2 ^ 32) (x : List W)
    (hi : wordsNat ((List.range 9).map (x.getD · 0)) < 2 ^ 521) :
    wordsNat ((addFn c0 c1 c2 c3 c4 c5 c6 c7 c8).eval F x) =
      wordsNat ((List.range 9).map (x.getD · 0)) + wordsNat [c0, c1, c2, c3, c4, c5, c6, c7, c8] := by
  have s := (addFn c0 c1 c2 c3 c4 c5 c6 c7 c8).nodes_sat F x rfl
  have i : ∀ j, j < 9 → x.getD j 0 = (addFn c0 c1 c2 c3 c4 c5 c6 c7 c8).nodes F.fn x j :=
    fun j hj => ((addFn c0 c1 c2 c3 c4 c5 c6 c7 c8).nodes_in F x j hj).symm
  rw [Fn.eval]
  generalize (addFn c0 c1 c2 c3 c4 c5 c6 c7 c8).nodes F.fn x = σ at s i
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, i 0 (by decide), i 1 (by decide), i 2 (by decide), i 3 (by decide), i 4 (by decide), i 5 (by decide),
    i 6 (by decide), i 7 (by decide), i 8 (by decide), wordsNat] at hi ⊢
  simp only [addFn, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, List.map_cons, List.map_nil, wordsNat] at s ⊢
  obtain ⟨a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, -⟩ := s
  have a0' : σ 9 = Op.eval .adc (σ 0) c0 0 := by rw [a0]; simp [Op.eval]
  have d0 := n_adc_carry a0' b0 (by decide)
  have d1 := n_adc_carry a1 b1 d0.2
  have d2 := n_adc_carry a2 b2 d1.2
  have d3 := n_adc_carry a3 b3 d2.2
  have d4 := n_adc_carry a4 b4 d3.2
  have d5 := n_adc_carry a5 b5 d4.2
  have d6 := n_adc_carry a6 b6 d5.2
  have d7 := n_adc_carry a7 b7 d6.2
  have d8 := n_adc a8 d7.2
  obtain ⟨A, hA, -⟩ := low8 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)
  have top : (σ 8).toNat < 2 ^ 9 := by rw [hA] at hi; clear * - hi; omega
  have l7 := d7.2
  rw [Nat.mod_eq_of_lt (by clear * - top ht l7; omega)] at d8
  replace d0 := d0.1; replace d1 := d1.1; replace d2 := d2.1; replace d3 := d3.1
  replace d4 := d4.1; replace d5 := d5.1; replace d6 := d6.1; replace d7 := d7.1
  rw [show (0 : W).toNat = 0 from rfl] at d0
  zify at d0 d1 d2 d3 d4 d5 d6 d7 d8 ⊢
  linear_combination d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + 2 ^ 192 * d3 + 2 ^ 256 * d4 + 2 ^ 320 * d5 + 2 ^ 384 * d6 +
    2 ^ 448 * d7 + 2 ^ 512 * d8

/-- The words of `k + c`; `t` is the top word of `c`. -/
def offsetFn (t : W) : Fn :=
  addFn 0xa2482470b763cdfb#64 0xe2251b23bb31dc28#64 0x4019ff5b847b2d17#64 0xd73cbc3e206834ca#64 2#64 0#64 0#64 0#64 t

/-- `(2 ^ L - 1 - n) / 2` for `L = 523` (`t = 0x300`) or `L = 524` (`t = 0x700`). -/
def offset (t : W) : Nat :=
  wordsNat [0xa2482470b763cdfb#64, 0xe2251b23bb31dc28#64, 0x4019ff5b847b2d17#64, 0xd73cbc3e206834ca#64, 2#64, 0#64, 0#64, 0#64, t]

theorem offset_523 : offset 0x300 = (2 ^ 523 - 1 - params521.n) / 2 := by decide +kernel
theorem offset_524 : offset 0x700 = (2 ^ 524 - 1 - params521.n) / 2 := by decide +kernel

theorem offsetFn_num (F : Calls) (t : W) (ht : t.toNat < 2 ^ 32) (x : List W) (h : (baseIn params521.n fmt521).InRange x) :
    wordsNat ((offsetFn t).eval F x) = (((baseIn params521.n fmt521).res params521.p x).getD 0 0).val + offset t := by
  obtain ⟨e, -, hi⟩ := baseIn_val h
  rw [e]
  exact addFn_num F _ _ _ _ _ _ _ _ t ht x (hi.trans (by decide +kernel))

end NistP.Cores.P521Ifma256
