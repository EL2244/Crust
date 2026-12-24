import Ml87.Glaze.Moulin.Proof.Engine.FactsCell
import Ml87.Glaze.MoulinUnaided.Proof.EngineWitness.OwnItems
-- A copy of `MoulinUnaided.Proof.EngineWitness.OwnThird`, cut to what is used here, with no constant changed.
open Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Mine
open Classical Finset
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {γ : O}
attribute [local irreducible] cen pos upload onCo strand low Engine.fold lift uncell poly near

theorem b3_one {A B P i a y J : ℤ} {Y : ℚ} (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hi : i * B = 1 + A * a)
    (hy : |(y : ℚ)| ≤ Y * B) (hs : Y * B / A + B / (2 * P) < 1 / 2) {δ : ℚ}
    (hδ : δ = A * Int.fract (((rnd (P * ((J + y) * i % A)) A % P : ℤ) : ℚ) / P - (J * i : ℤ) / A)) :
    |δ - round (B * δ / A) * A / B| ≤ Y + A / (2 * P) ∧ -A * round (B * δ / A) ≡ y [ZMOD B] := by
  obtain ⟨x, hx⟩ : ∃ x, x = (J + y) * i % A := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = rnd (P * x) A := ⟨_, rfl⟩
  have hε := rnd_spec (P * x) hA
  rw [← hρ] at hε
  rw [← hx, ← hρ, Int.emod_def ρ P] at hδ
  rw [Int.emod_def] at hx
  generalize (J + y) * i / A = m at hx
  generalize ρ / P = n at hδ
  obtain ⟨ε, he⟩ : ∃ ε, ε = P * x - A * ρ := ⟨_, rfl⟩
  rw [← he] at hε
  have hA' : (0 : ℚ) < A := by exact_mod_cast hA
  have hB' : (0 : ℚ) < B := by exact_mod_cast hB
  have hP' : (0 : ℚ) < P := by exact_mod_cast hP
  have e1 : (ρ : ℚ) = (P * x - ε) / A := by rw [he]; push_cast; field_simp; ring
  have e2 : (i : ℚ) = (1 + A * a) / B := by rw [eq_div_iff hB'.ne']; exact_mod_cast hi
  have e3 : (x : ℚ) = (J + y) * i - A * m := by exact_mod_cast hx
  rw [Int.fract] at hδ
  generalize ⌊((ρ - P * n : ℤ) : ℚ) / P - (J * i : ℤ) / A⌋ = f at hδ
  have hε' : |(ε : ℚ)| ≤ A / 2 := by
    rw [abs_le, ← neg_div, div_le_iff₀ two_pos, le_div_iff₀ two_pos]
    exact ⟨by exact_mod_cast (by omega : -A ≤ ε * 2), by exact_mod_cast (by omega : ε * 2 ≤ A)⟩
  have h1 : |(y : ℚ) / B - ε / P| ≤ Y + A / (2 * P) := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_div, abs_of_pos hB', div_le_iff₀ hB']
    · rw [abs_div, abs_of_pos hP', ← div_div]; exact div_le_div_of_nonneg_right hε' hP'.le
  have e4 : B * δ / A = (y * a - B * (m + n + f) : ℤ) + B / A * (y / B - ε / P) := by
    rw [hδ]; push_cast; rw [e1, e3, e2]; field_simp; ring
  have h2 : |B / A * ((y : ℚ) / B - ε / P)| < 1 / 2 := by
    rw [abs_mul, abs_of_pos (div_pos hB' hA')]
    refine (mul_le_mul_of_nonneg_left h1 (div_pos hB' hA').le).trans_lt (Eq.trans_lt ?_ hs)
    field_simp
  have e5 : round (B * δ / A) = y * a - B * (m + n + f) := by
    rw [e4, round_intCast_add, round_eq_zero_iff.2 ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2⟩, add_zero]
  rw [e5]
  refine ⟨(congrArg abs ?_).trans_le h1, Int.modEq_iff_dvd.2 ⟨y * i - A * (m + n + f), by linear_combination (-y) * hi⟩⟩
  have e6 : δ = B * δ / A * A / B := by field_simp
  rw [e6, e4]; field_simp; ring
variable (h : τ.Sized j)
include h
theorem size_y (p : Fin 192) : size (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) ≤ 2 ^ 86 * q := by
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
theorem b3_co (hT : 2 ≤ D.T) {p : Fin 192} (hp : p ∈ D.pairs) {n : ℕ} (hn : n < 16384) :
    let m := τ.sent D j γ
    |δ D j m (keys τ j) p n - ζ D j m (keys τ j) p n * Q / q| ≤ 2 ^ 86 + Q / 2 ^ (40 + Nat.size (15 * D.T) + 1) ∧
      -Q * ζ D j m (keys τ j) p n ≡ co (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) n [ZMOD q] := by
  intro m
  obtain ⟨a, ha⟩ := (Int.modEq_iff_dvd.1 (invQ_mul coprime_q).symm)
  have hb : 45 ≤ 40 + Nat.size (15 * D.T) := by
    have := Nat.lt_size.2 (show 2 ^ 4 ≤ 15 * D.T by omega)
    omega
  have hy : |((co (near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p) n : ℤ) : ℚ)| ≤ 2 ^ 86 * ((q : ℤ) : ℚ) := by
    have := (natAbs_le_size _ n).trans (size_y (D := D) h p)
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast this
  have hs : (2 : ℚ) ^ 86 * ((q : ℤ) : ℚ) / ((Q : ℤ) : ℚ) + ((q : ℤ) : ℚ) / (2 * ((2 ^ (40 + Nat.size (15 * D.T)) : ℤ) : ℚ)) < 1 / 2 := by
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
theorem hm_cell (hT : 2 ≤ D.T) {p : Fin 192} (hp : p ∈ D.pairs) :
    cell (hm D j (τ.sent D j γ) (keys τ j) p) = cell (τ.hm D p) := by
  refine funext (cell_congr (Cong.trans (y := near (τ.pm p) (τ.ow D p + τ.hm D p) - τ.ow D p)
    ((cong_iff _ _ _).2 fun n => ?_) (cong_by (cong_near (τ.pm p) (τ.ow D p + τ.hm D p)) (by ring))))
  by_cases hn : n < 16384
  · rw [hm, co_poly, if_pos ⟨one_dvd _, by simpa using hn⟩, Nat.div_one]
    exact (b3_co h hT hp hn).2
  · rw [co_eq_zero _ (not_lt.1 hn), co_eq_zero _ (not_lt.1 hn)]
theorem item3 (hT : 2 ≤ D.T) : Item3 D j (τ.sent D j γ) (keys τ j) := fun p hp =>
  ⟨fun c hc => by rw [hm_cell h hT hp, Tape.hm, cell_uncell, if_pos hc], fun _ hn => (b3_co h hT hp hn).1⟩
end MoulinUnaided.Engine.Witness.Mine
