import Moulin.Proof.Engine.FactsCong
import Moulin.Proof.Engine.FactsPrime
import MoulinUnaided.Witness.EngineParty
open Moulin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Sum
open Classical Finset
variable {G : Setup} {ι : Type}
def δOf (b : ℕ) (χ J : ℤ) : ℚ := Q * Int.fract (χ / 2 ^ b - (J * invQ q : ℤ) / Q : ℚ)
def ζOf (b : ℕ) (χ J : ℤ) : ℤ := round (q * δOf b χ J / Q)
def Jof (D : Scene G) (j : Party G) (m : Engine.Field G → O) (k : Keys) (p : Fin 192) : O :=
  D.J k.sk (lk D m k) p + if ∀ i ∈ D.t.old, j ≤ i then D.J0 p else 0
theorem δ_eq (D : Scene G) (j : Party G) (m : Engine.Field G → O) (k : Keys) (p : Fin 192) (n : ℕ) :
    δ D j m k p n = δOf (40 + Nat.size (15 * D.T)) (co (m (.x p)) n) (co (Jof D j m k p) n) ∧
    ζ D j m k p n = ζOf (40 + Nat.size (15 * D.T)) (co (m (.x p)) n) (co (Jof D j m k p) n) := ⟨rfl, rfl⟩
theorem rnd_of_near {a b k : ℤ} (hb : 0 < b) (h : |(a : ℚ) / b - k| < 1 / 2) : rnd a b = k := by
  have hb' : (0 : ℚ) < b := by exact_mod_cast hb
  have e : (a : ℚ) / b - k = ((a - b * k : ℤ) : ℚ) / b := by push_cast; field_simp
  rw [e, abs_div, abs_of_pos hb', div_lt_iff₀ hb'] at h
  have h2 : 2 * |a - b * k| < b := by
    have : (2 : ℚ) * |((a - b * k : ℤ) : ℚ)| < b := by linarith
    exact_mod_cast this
  have := rnd_add k h2
  rwa [show b * k + (a - b * k) = a by ring] at this
theorem gap_small {T b : ℕ} (hT : T ≤ 128) (hb : 15 * 2 ^ 40 * T ≤ 2 ^ b) :
    (T : ℚ) * (q * (2 ^ 86 + Q / 2 ^ (b + 1)) / Q) + 2 ^ 131 / Q < 1 / 2 := by
  have hQ : (0 : ℚ) < Q := by norm_num
  have h1 : (T : ℚ) ≤ 128 := by exact_mod_cast hT
  have h2 : 15 * (2 : ℚ) ^ 40 * T ≤ 2 ^ b := by exact_mod_cast hb
  have h3 : (T : ℚ) / 2 ^ (b + 1) ≤ 1 / (30 * 2 ^ 40) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ 2 b]; linarith
  have e : (T : ℚ) * (q * (2 ^ 86 + Q / 2 ^ (b + 1)) / Q) = T * (q * 2 ^ 86 / Q) + q * (T / 2 ^ (b + 1)) := by
    field_simp
  have h4 : (T : ℚ) * (q * 2 ^ 86 / Q) ≤ 128 * (q * 2 ^ 86 / Q) := by gcongr
  have h5 : (q : ℚ) * (T / 2 ^ (b + 1)) ≤ q * (1 / (30 * 2 ^ 40)) := by gcongr
  have h6 : (128 : ℚ) * (q * 2 ^ 86 / Q) + q * (1 / (30 * 2 ^ 40)) + 2 ^ 131 / Q < 1 / 2 := by norm_num [q, P]
  linarith
theorem read_one {S : Finset ι} {b T : ℕ} (hS : #S ≤ T) (hT : T ≤ 128) (hb : 15 * 2 ^ 40 * T ≤ 2 ^ b) (χ J : ι → ℤ) (w : ℤ)
    (hJ : ∑ j ∈ S, J j ≡ w [ZMOD Q]) (hw : |w| ≤ 2 ^ 131)
    (hδ : ∀ j ∈ S, |δOf b (χ j) (J j) - ζOf b (χ j) (J j) * Q / q| ≤ 2 ^ 86 + Q / 2 ^ (b + 1)) :
    rnd (q * ∑ j ∈ S, χ j) (2 ^ b) * -Q ≡ w + ∑ j ∈ S, -Q * ζOf b (χ j) (J j) [ZMOD q] := by
  have hQ : (0 : ℚ) < Q := by norm_num
  have hq : (0 : ℚ) < q := by norm_num [q, P]
  have h1 : q * ((∑ j ∈ S, J j) * invQ q) ≡ w [ZMOD Q] := by
    have := (invQ_mul coprime_q).mul hJ
    rw [one_mul] at this
    rwa [mul_comm (invQ q), mul_assoc, mul_comm (invQ q)] at this
  obtain ⟨z, hz⟩ := h1.symm.dvd
  let f (j : ι) : ℤ := ⌊(χ j : ℚ) / 2 ^ b - (J j * invQ q : ℤ) / Q⌋
  let ε (j : ι) : ℚ := δOf b (χ j) (J j) - ζOf b (χ j) (J j) * Q / q
  have hχ (j : ι) : (q : ℚ) * χ j / 2 ^ b = ζOf b (χ j) (J j) + q * ε j / Q + q * (J j * invQ q : ℤ) / Q + q * f j := by
    simp only [ε, f, δOf, Int.fract]
    generalize (⌊(χ j : ℚ) / 2 ^ b - (J j * invQ q : ℤ) / Q⌋ : ℚ) = u
    generalize ((J j * invQ q : ℤ) : ℚ) = v
    generalize (Q : ℚ) = M at hQ; generalize (q : ℚ) = r at hq
    field_simp; ring
  have hz' : (q : ℚ) * ((∑ j ∈ S, J j : ℤ) * invQ q) / Q = z + w / Q := by
    have := congrArg (Int.cast : ℤ → ℚ) hz
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_natCast] at this
    rw [div_eq_iff hQ.ne', add_mul, div_mul_cancel₀ _ hQ.ne']; linarith
  have key : rnd (q * ∑ j ∈ S, χ j) (2 ^ b) = ∑ j ∈ S, ζOf b (χ j) (J j) + z + q * ∑ j ∈ S, f j := by
    refine rnd_of_near (by positivity) ?_
    have e : ((q * ∑ j ∈ S, χ j : ℤ) : ℚ) / ((2 ^ b : ℤ) : ℚ) - ((∑ j ∈ S, ζOf b (χ j) (J j) + z + q * ∑ j ∈ S, f j : ℤ) : ℚ) =
        ∑ j ∈ S, q * ε j / Q + w / Q := by
      have e1 : ((q * ∑ j ∈ S, χ j : ℤ) : ℚ) / ((2 ^ b : ℤ) : ℚ) = ∑ j ∈ S, (q : ℚ) * χ j / 2 ^ b := by
        push_cast; rw [mul_sum, sum_div]
      have e2 : ∑ j ∈ S, (q : ℚ) * (J j * invQ q : ℤ) / Q = z + w / Q := by
        rw [← hz', ← sum_div, ← mul_sum]; push_cast; rw [sum_mul]
      rw [e1, sum_congr rfl fun j _ => hχ j, sum_add_distrib, sum_add_distrib, sum_add_distrib, e2, ← mul_sum]
      push_cast; ring
    rw [e]
    refine lt_of_le_of_lt ?_ (gap_small hT hb)
    have hw' : |(w : ℚ) / Q| ≤ 2 ^ 131 / Q := by
      rw [abs_div, abs_of_pos hQ]; gcongr; exact_mod_cast hw
    have hε : |∑ j ∈ S, q * ε j / Q| ≤ T * (q * (2 ^ 86 + Q / 2 ^ (b + 1)) / Q) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul S _ (q * (2 ^ 86 + Q / 2 ^ (b + 1)) / Q : ℚ) fun j hj => ?_).trans ?_)
      · rw [abs_div, abs_mul, abs_of_pos hQ, abs_of_pos hq]; gcongr; exact hδ j hj
      · rw [nsmul_eq_mul]; gcongr
    exact (abs_add_le _ _).trans (add_le_add hε hw')
  rw [key, ← mul_sum]
  refine (Int.modEq_iff_dvd.2 ⟨(∑ j ∈ S, J j) * invQ q + Q * ∑ j ∈ S, f j, ?_⟩)
  linear_combination -hz
theorem products_cong {S : Finset ι} (T : ℕ) (hS : #S ≤ T) (hT : T ≤ 128) (χ J : ι → O) (w : O)
    (hJ : Cong Q (∑ j ∈ S, J j) w) (hw : size w ≤ 2 ^ 131)
    (hδ : ∀ j ∈ S, ∀ n < 16384, |δOf (40 + Nat.size (15 * T)) (co (χ j) n) (co (J j) n) -
      ζOf (40 + Nat.size (15 * T)) (co (χ j) n) (co (J j) n) * Q / q| ≤ 2 ^ 86 + Q / 2 ^ (40 + Nat.size (15 * T) + 1)) :
    Cong q (products T (∑ j ∈ S, χ j))
      (w + ∑ j ∈ S, poly 1 fun n => -Q * ζOf (40 + Nat.size (15 * T)) (co (χ j) n) (co (J j) n)) := by
  refine (cong_iff _ _ _).2 fun n => ?_
  by_cases hn : n < 16384
  · have hb : 15 * 2 ^ 40 * T ≤ 2 ^ (40 + Nat.size (15 * T)) := by
      have := (Nat.lt_size_self (15 * T)).le
      rw [pow_add]; omega
    have h := read_one hS hT hb (fun j => co (χ j) n) (fun j => co (J j) n) (co w n)
      (co_sum S J n ▸ (cong_iff _ _ _).1 hJ n)
      (by have := natAbs_le_size w n; rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans hw) fun j hj => hδ j hj n hn
    rw [products, co_onCo, if_pos hn, co_add, co_sum, co_sum]
    simpa only [co_poly, one_dvd, Nat.div_one, hn, and_self, if_true] using h
  · rw [co_eq_zero _ (not_lt.1 hn), co_eq_zero _ (not_lt.1 hn)]

end MoulinUnaided.Engine.Witness.Sum
