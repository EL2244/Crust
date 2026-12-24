import Moulin.Proof.Lines.Chain.GateUnit
import Moulin.Proof.Lines.Chain.Spec
open Common
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss.Numbers (chance)
open scoped ENNReal

def close : Finset Fq := (Icc (-524288 : ℤ) 524288).image Int.cast

theorem card_close : #close ≤ 1048577 := by
  refine card_image_le.trans (le_of_eq ?_)
  rw [Int.card_Icc]
  rfl

theorem close_of_bucket (wt : Digits) (a b c d : Vec 6 Fq) (i : Fin (6 * 256))
    (h : bucket (wt + enc' 14 a + enc' 14 b) i = bucket (wt + enc' 14 c + enc' 14 d) i) : a i - c i + (b i - d i) ∈ close := by
  have lt (x : ZMod (2 ^ 14)) : x.val / 1024 < 16 := by have := ZMod.val_lt x; omega
  have round (w : Vec 6 Fq) : ∃ E : ℕ, enc' 14 w i = E ∧ 16760834 * E ≤ 32768 * (w i).val + 8380417 ∧
      32768 * (w i).val + 8380417 < 16760834 * E + 16760834 :=
    ⟨(32768 * (w i).val + 8380417) / 16760834, rfl, by omega, by omega⟩
  obtain ⟨Ea, ea, a1, a2⟩ := round a
  obtain ⟨Eb, eb, b1, b2⟩ := round b
  obtain ⟨Ec, ec, c1, c2⟩ := round c
  obtain ⟨Ed, ed, d1, d2⟩ := round d
  have e := congrArg ZMod.val h
  simp only [bucket, ZMod.val_natCast, Nat.mod_eq_of_lt (lt _), Pi.add_apply, ea, eb, ec, ed] at e
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((wt i + Ea + Eb + 512).val : ℤ) - (wt i + Ec + Ed + 512).val - (Ea + Eb - Ec - Ed)) (2 ^ 14)).1 (by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring)
  obtain ⟨m, hm⟩ := dvd
  generalize (wt i + Ea + Eb + 512).val = x at e hm
  generalize (wt i + Ec + Ed + 512).val = y at e hm
  have n1 : x ≤ y + 1023 := by omega
  have n2 : y ≤ x + 1023 := by omega
  clear e
  refine mem_image.2 ⟨((a i).val : ℤ) - (c i).val + ((b i).val - (d i).val) + (8380417 : ℕ) * m,
    mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_mul,
    add_zero]

theorem chance_mono {α : Type} (p : PMF α) {E E' : α → Prop} (h : ∀ x, E x → E' x) : chance p E ≤ chance p E' :=
  MeasureTheory.measure_mono (μ := p.toOuterMeasure) h

theorem chance_pairs {α K : Type} [Fintype K] (p : PMF α) (E : K → K → α → Prop) {c : ℝ≥0∞}
    (h : ∀ k k', k ≠ k' → chance p (E k k') ≤ c) :
    chance p (fun x => ∃ k k', k ≠ k' ∧ E k k' x) ≤ (Fintype.card K * Fintype.card K : ℕ) * c := by
  have cover : {x | ∃ k k', k ≠ k' ∧ E k k' x} ⊆ ⋃ y : K × K, {x | y.1 ≠ y.2 ∧ E y.1 y.2 x} :=
    fun x ⟨k, k', hk⟩ => Set.mem_iUnion.2 ⟨(k, k'), hk⟩
  refine (MeasureTheory.measure_mono (μ := p.toOuterMeasure) cover).trans
    ((MeasureTheory.measure_iUnion_fintype_le p.toOuterMeasure _).trans ?_)
  rw [← Fintype.card_prod, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y _ => ?_
  by_cases e : y.1 = y.2
  · simp [e]
  · exact (chance_mono p fun x hx => hx.2).trans (h _ _ e)

theorem chance_all {G S : Type} {n N Q : ℕ} [AddGroup G] [Fintype G] [AddGroup S] [Fintype S] (f : G →+ (Fin n → S))
    (hf : Function.Surjective f) (T : Finset S) (hT : #T ≤ N) (hQ : Fintype.card S = Q) :
    chance (unif G) (fun x => ∀ i, f x i ∈ T) ≤ (N ^ n : ℕ) / (Q ^ n : ℕ) := by
  have count := chance_onto f hf (Fintype.piFinset fun _ => T)
  simp only [Fintype.mem_piFinset] at count
  rw [count, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fun, hQ, Fintype.card_fin]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.pow_le_pow_left hT _)) _

theorem pair_le {k k' : Fin 8192} (h : k ≠ k') :
    chance (unif Mat) (fun A => ∃ wt, bucket (moved A wt k) = bucket (moved A wt k')) ≤
      (1048577 ^ (6 * 256) : ℕ) / (q ^ (6 * 256) : ℕ) := by
  have ne : (k.val : ZMod 512) ≠ (k'.val : ZMod 512) ∨ ((k.val / 512 : ℕ) : ZMod 512) ≠ ((k'.val / 512 : ℕ) : ZMod 512) := by
    by_contra e
    rw [not_or, not_not, not_not, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff'] at e
    exact h (Fin.ext (by omega))
  refine le_trans (chance_mono _ fun A ⟨wt, e⟩ i => ?_) (chance_all _ (gap_onto ne) close card_close (ZMod.card q))
  exact close_of_bucket wt _ _ _ _ i (congrFun e i)

theorem ratio_le {a n d k : ℕ} (hd : 0 < d) (h : a * n * 2 ^ k ≤ d) : (a : ℝ≥0∞) * (n / d) ≤ .ofReal (1 / 2 ^ k) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [← ENNReal.ofReal_natCast a, ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_div_of_pos hd',
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_div_iff₀ hd' (by positivity), one_mul]
  exact_mod_cast h

theorem apart : chance (unif Mat) (fun A => ¬ Chain.Apart A) ≤ .ofReal (1 / 2 ^ 4400) := by
  refine le_trans (chance_mono _ fun A hA => ?_) ((chance_pairs _ _ fun _ _ => pair_le).trans ?_)
  · by_contra e
    exact hA fun wt k k' hk hb => e ⟨k, k', hk, wt, hb⟩
  · rw [Fintype.card_fin]
    exact ratio_le (by positivity) (by decide +kernel)

end Moulin.Proof.Lines.Test
