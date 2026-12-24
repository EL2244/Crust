import NistP.Cores.P521Ifma256.Scalar
import NistP.Routines.Ifma521.OddDefs
import NistP.Word.NormSound
/-! # The scalar of [k]P: m + 2^521 -/
set_option exponentiation.threshold 600
namespace NistP.Routines.Ifma521
open Isa NistP.Arith NistP.Word NistP.Cores NistP.Cores.P521Ifma256

open Shell in
theorem odd_num (F : Calls) {h : Fn} (ok : oddOk h = true) (x : List W) (hx : (baseIn params521.n fmt521).InRange x) :
    wordsNat (h.eval F x) = oddNum (((baseIn params521.n fmt521).res params521.p x).getD 0 0).val := by
  obtain ⟨e, -, hi⟩ := baseIn_val hx
  rw [e, sameByCases_sound ok]
  have s := oddFn.nodes_sat F x (by decide)
  have i := fun j hj => (oddFn.nodes_in F x j hj).symm
  rw [Fn.eval]
  generalize oddFn.nodes F.fn x = σ at s i
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, i 0 (by decide), i 1 (by decide), i 2 (by decide), i 3 (by decide), i 4 (by decide), i 5 (by decide),
    i 6 (by decide), i 7 (by decide), i 8 (by decide), wordsNat] at hi ⊢
  simp only [oddFn, Sat, Stmt.Sat, Stmt.width, Atom.eval, Nat.reduceAdd, List.map_cons, List.map_nil, wordsNat] at s ⊢
  obtain ⟨f, m0, m1, m2, m3, m4, m8, a0, b0, a1, b1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, -⟩ := s
  have a0' : σ 16 = Op.eval .adc (σ 0) (σ 10) 0 := by rw [a0]; simp [Op.eval]
  have d0 := n_adc_carry a0' b0 (by decide)
  have d1 := n_adc_carry a1 b1 d0.2
  have d2 := n_adc_carry a2 b2 d1.2
  have d3 := n_adc_carry a3 b3 d2.2
  have d4 := n_adc_carry a4 b4 d3.2
  have d5 := n_adc_carry a5 b5 d4.2
  have d6 := n_adc_carry a6 b6 d5.2
  have d7 := n_adc_carry a7 b7 d6.2
  have d8 := n_adc a8 d7.2
  have g := n_cat f
  simp only [catNat, Atom.eval, Nat.shiftRight_eq_div_pow] at g
  obtain ⟨A, hA, -⟩ := low8 (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7)
  have top : (σ 8).toNat < 2 ^ 9 := by
    have : params521.n < 2 ^ 521 := by decide +kernel
    rw [hA] at hi; clear * - hi this; omega
  have l7 := d7.2
  replace d0 := d0.1; replace d1 := d1.1; replace d2 := d2.1; replace d3 := d3.1
  replace d4 := d4.1; replace d5 := d5.1; replace d6 := d6.1; replace d7 := d7.1
  clear hA hi a0 a0' b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 f i e
  unfold oddNum
  rcases n_mux m0 with ⟨z, -⟩ | ⟨z, -⟩
  · have e {r b c : W} (h : r = Op.eval .mux (σ 9) b c) : r = c := ((n_mux h).resolve_right fun h => by omega).2
    rw [e m0] at d0; rw [e m1] at d1; rw [e m2] at d2; rw [e m3] at d3; rw [e m4] at d4; rw [e m8] at d8
    rw [if_neg (by clear * - g z; omega), show 2 ^ 521 - params521.n = wordsNat [0x449048e16ec79bf7, 0xc44a36477663b851, 0x8033feb708f65a2f, 0xae79787c40d06994, 0x5] by decide +kernel]
    simp only [wordsNat, BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod] at d0 d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    rw [Nat.mod_eq_of_lt (by clear * - top l7; omega)] at d8
    zify at d0 d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    linear_combination d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + 2 ^ 192 * d3 + 2 ^ 256 * d4 + 2 ^ 320 * d5 + 2 ^ 384 * d6 + 2 ^ 448 * d7 + 2 ^ 512 * d8
  · have e {r b c : W} (h : r = Op.eval .mux (σ 9) b c) : r = b := ((n_mux h).resolve_left fun h => by omega).2
    rw [e m0] at d0; rw [e m1] at d1; rw [e m2] at d2; rw [e m3] at d3; rw [e m4] at d4; rw [e m8] at d8
    rw [if_pos (by clear * - g z; omega)]
    simp only [BitVec.toNat_ofNat, show (0 : W).toNat = 0 from rfl, BitVec.ofNat_eq_ofNat, Nat.reducePow, Nat.reduceMod] at d0 d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    rw [Nat.mod_eq_of_lt (by clear * - top l7; omega)] at d8
    zify at d0 d1 d2 d3 d4 d5 d6 d7 d8 ⊢
    linear_combination d0 + 2 ^ 64 * d1 + 2 ^ 128 * d2 + 2 ^ 192 * d3 + 2 ^ 256 * d4 + 2 ^ 320 * d5 + 2 ^ 384 * d6 + 2 ^ 448 * d7 + 2 ^ 512 * d8

end NistP.Routines.Ifma521
