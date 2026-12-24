import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Signed
import Refine.Mldsa.Proof.Ring
/-! # The shift and the exponent -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed
namespace Accept
end Accept
open Accept

theorem IsBall.centre {c z} (hc : IsBall c z) : Mldsa.centre1 (rq c) = z := by
  rw [hc.2.1]
  refine Vector.ext fun i hi => ?_
  have := hc.2.2.1 i hi
  rw [co, getElem!_pos z i hi] at this
  simp only [Mldsa.centre1, toRq, Vector.getElem_map]
  rcases this with e | e | e <;> rw [e] <;> decide +kernel
theorem Ball.weight {z} (hz : Ball z) : ∑ j : Fin 256, z[j].natAbs ≤ 59 := by
  refine le_of_eq_of_le ?_ hz.2
  rw [← Fin.sum_univ_eq_sum_range fun i => (co z i).natAbs]
  exact sum_congr rfl fun i _ => by rw [co, getElem!_pos z i.val i.isLt]; rfl
theorem Accept.product_turn (z s : R) (i : ℕ) (hi : i < 256) :
    (Mldsa.intProduct z s)[i] = ∑ b ∈ range 256, turn z i b * co s b := by
  rw [Mldsa.intProduct, Vector.getElem_ofFn, ← Fin.sum_univ_eq_sum_range fun b => turn z i b * co s b]
  refine sum_congr rfl fun e _ => ?_
  have he := e.isLt
  rw [turn, co, co, co, getElem!_pos s e.val he]
  by_cases c : e.val ≤ i
  · have c' : e ≤ (⟨i, hi⟩ : Fin 256) := c
    rw [if_pos c, if_pos c', getElem!_pos z _ (by omega)]
    simp only [Fin.getElem_fin, Fin.sub_val_of_le c']
  · have c' : ¬ e ≤ (⟨i, hi⟩ : Fin 256) := c
    rw [if_neg c, if_neg c', getElem!_pos z _ (by omega)]
    have : ((⟨i, hi⟩ : Fin 256) - e).val = 256 + i - e.val := by rw [Fin.val_sub]; dsimp only; omega
    simp only [Fin.getElem_fin, this]
/-- challenge_times on polynomial l of v. -/
theorem times_spec {c z} (hc : IsBall c z) {n} {v : List SignedPoly} {X} (hv : Holds n v X) (hX : Within (256 * n) (2 ^ 24) X) {l} (hl : l < n) :
    mldsa.ring.challenge_times c v[l]! ⦃ r => ∀ i < 256, (r.val[i]!).val = times z X (256 * l + i) ⦄ := by
  have h1 : Mldsa.norm1 (Mldsa.centre1 (rq c)) ≤ 1 := by
    rw [hc.centre, Mldsa.norm1_le]
    intro j
    have := hc.2.2.1 j j.isLt
    rw [co, getElem!_pos z j.val j.isLt] at this
    rcases this with e | e | e <;> simp [e]
  have h2 : Mldsa.norm1 (si v[l]!) ≤ 2 ^ 24 := by
    rw [Mldsa.norm1_le]
    intro j
    have := abs_le.1 (hX (256 * l + j) (by have := j.isLt; omega))
    rw [Fin.getElem_fin, Mldsa.si_getElem _ _ j.isLt, hv.at hl j.isLt]
    omega
  refine spec_mono (Mldsa.challenge_times_spec c _ hc.1 h1 (by
    rw [hc.centre]; exact (Nat.mul_le_mul hc.2.2.weight h2).trans_lt (by norm_num))) fun r hr i hi => ?_
  rw [← Mldsa.si_getElem r i hi, hr, hc.centre, product_turn _ _ i hi, times,
    show (256 * l + i) % 256 = i by omega, show (256 * l + i) / 256 = l by omega]
  refine sum_congr rfl fun b hb => ?_
  have hb := mem_range.1 hb
  rw [co, getElem!_pos _ b hb, Mldsa.si_getElem _ _ hb, hv.at hl hb]
theorem turn_weight {z} (hz : Ball z) {i} (hi : i < 256) : ∑ b ∈ range 256, |turn z i b| ≤ 59 := by
  have : ∑ b ∈ range 256, |co z b| ≤ 59 := by
    have := (Nat.cast_le (α := ℤ)).2 hz.2
    rw [Nat.cast_sum] at this
    simp only [Int.natCast_natAbs] at this
    exact this
  refine le_of_eq_of_le ?_ this
  refine sum_nbij' (fun b => if b ≤ i then i - b else 256 + i - b) (fun a => if a ≤ i then i - a else 256 + i - a) ?_ ?_ ?_ ?_ ?_
  all_goals simp only [mem_range]
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb; split_ifs <;> omega
  · intro b hb; unfold turn; split_ifs <;> simp
theorem times_within {z} (hz : Ball z) {n b X} (hX : Within (256 * n) b X) : Within (256 * n) (59 * b) (times z X) := by
  intro p hp
  refine (abs_sum_le_sum_abs _ _).trans ?_
  push_cast
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (turn_weight hz (Nat.mod_lt p (by norm_num))) (Int.natCast_nonneg b))
  rw [sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hX _ (by have := mem_range.1 ha; omega)) (abs_nonneg _)
end Refine.RimeEarned
