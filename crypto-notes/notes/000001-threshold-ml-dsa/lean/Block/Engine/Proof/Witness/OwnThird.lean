import Block.Engine.Proof.Witness.OwnItems
import MoulinUnaided.Proof.EngineWitness.OwnThird
open Moulin MoulinBlock.Engine
noncomputable section
set_option maxRecDepth 4096
namespace MoulinBlock.Engine
export Moulin.Engine (Cong.trans cell_congr cell_uncell co_add co_eq_zero co_onCo co_poly cong_iff cong_near coprime_q
  invQ_mul len1_le natAbs_le_size size_mul_le size_near)
export MoulinUnaided.Engine (Witness.Mine.b3_one)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Witness.Mine
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Engine.fold lift uncell poly near

theorem reach_pm : reach 45 10561089071334944582554298238593092402 = 2595267036679635697925740050587580889910 := by
  decide +kernel
variable (h : τ.Sized j)
include h
theorem size_y (p : Fin 728) : size (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) ≤ 2 ^ 88 * q := by
  have h1 := size_near (τ.pm p) (τ.ow D p + τ.hm D p)
  have h2 := h.pm p
  have h3 : size (τ.ow D p) ≤ 16384 * (9 * 2 ^ 48) * (9 * 2 ^ 48) := (size_mul_le _ _).trans
    (Nat.mul_le_mul ((len1_le _).trans (Nat.mul_le_mul_left _ (size_phase h _))) (size_phase h _))
  have h4 := size_add_le (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.pm p) (τ.pm p)
  have h5 := size_sub_le (near (τ.pm p) (τ.ow D p + τ.hm D p)) (τ.ow D p)
  rw [sub_add_cancel] at h4
  rw [reach_pm] at h2
  simp only [q, Moulin.P] at h1 ⊢
  omega
theorem b3_co (hT : 2 ≤ D.T) {p : Fin 728} (hp : p ∈ D.pairs) {n : ℕ} (hn : n < 16384) :
    let m := τ.sent D j γ
    |δ D j m (keys τ j) p n - ζ D j m (keys τ j) p n * Q / q| ≤ 2 ^ 88 + Q / 2 ^ (40 + Nat.size (15 * D.T) + 1) ∧
      -Q * ζ D j m (keys τ j) p n ≡ co (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) n [ZMOD q] := by
  intro m
  obtain ⟨a, ha⟩ := (Int.modEq_iff_dvd.1 (invQ_mul coprime_q).symm)
  have hb : 45 ≤ 40 + Nat.size (15 * D.T) := by
    have := Nat.lt_size.2 (show 2 ^ 4 ≤ 15 * D.T by omega)
    omega
  have hy : |((co (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) n : ℤ) : ℚ)| ≤ 2 ^ 88 * ((q : ℤ) : ℚ) := by
    have := (natAbs_le_size _ n).trans (size_y (D := D) h p)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast this
  have hs : (2 : ℚ) ^ 88 * ((q : ℤ) : ℚ) / ((Q : ℤ) : ℚ) + ((q : ℤ) : ℚ) / (2 * ((2 ^ (40 + Nat.size (15 * D.T)) : ℤ) : ℚ)) < 1 / 2 := by
    have h1 : ((q : ℤ) : ℚ) / (2 * ((2 ^ (40 + Nat.size (15 * D.T)) : ℤ) : ℚ)) ≤ (q : ℤ) / (2 * 2 ^ 45) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two hb) zero_le_two)
    refine (add_le_add le_rfl h1).trans_lt ?_
    norm_num [Q, q, Moulin.P]
  have key := b3_one (A := Q) (B := q) (P := 2 ^ (40 + Nat.size (15 * D.T))) (i := invQ q) (a := a)
    (J := co (D.J (keys τ j).sk (lk D m (keys τ j)) p + if ∀ i ∈ D.t.old, j ≤ i then D.J0 p else 0) n)
    (by norm_num) (by norm_num) (by positivity) (by linear_combination ha) hy hs (δ := δ D j m (keys τ j) p n) (by
      have e : m (.x p) = _ := if_pos hp
      have e' (a b c d : O) : a - b + c + d = a + d + (c - b) := by ring
      rw [δ, e, e', co_onCo, if_pos hn, co_add _ (_ - _), funext (lk_eq h)]
      simp only [Int.cast_natCast, Int.cast_pow, Int.cast_ofNat])
  rw [pow_succ' (2 : ℚ) (40 + Nat.size (15 * D.T))]
  simpa only [ζ, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat] using key
theorem hm_cell (hT : 2 ≤ D.T) {p : Fin 728} (hp : p ∈ D.pairs) :
    cell (hm D j (τ.sent D j γ) (keys τ j) p) = cell (τ.hm D p) := by
  refine funext (cell_congr (Cong.trans (y := near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p)
    ((cong_iff _ _ _).2 fun n => ?_) (cong_by (cong_near (τ.pm p) (τ.ow D p + τ.hm D p)) (by ring))))
  by_cases hn : n < 16384
  · rw [hm, co_poly, if_pos ⟨one_dvd _, by simpa using hn⟩, Nat.div_one]
    exact (b3_co h hT hp hn).2
  · rw [co_eq_zero _ (not_lt.1 hn), co_eq_zero _ (not_lt.1 hn)]
theorem item3 (hT : 2 ≤ D.T) : Item3 D j (τ.sent D j γ) (keys τ j) := fun p hp =>
  ⟨fun c hc => by rw [hm_cell h hT hp, Tape.hm, cell_uncell, if_pos hc], fun _ hn => (b3_co h hT hp hn).1⟩
end MoulinBlock.Engine.Witness.Mine
