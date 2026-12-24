import Ml87.Glaze.Groups.Renewal.Proof.Tie
/-! # Witnesses and controls for the test on dealt shares

All are at 17 of 25 on both sides, with 1,792 entries, on the key zero. -/
noncomputable section
namespace Glaze.Game.Joined.Renewal.Witness
open Finset Polynomial

/-- The first `k` places. -/
def upTo (k : ℕ) : Finset (Fin 25) := {i | i.val < k}
abbrev Dealt := Fin 25 → Fin 25 → Fin 1792 → Fp
/-- Place 17 deals the vector `o` to all, and the others deal zero. -/
def liar (o : Fin 1792 → Fp) : Dealt := fun i _ c => if i = 17 then o c else 0

theorem low_zero {R : Type} [Semiring R] : (0 : R[X]).degree < (17 : ℕ) := WithBot.bot_lt_coe _
theorem true_zero (A : Finset (Fin 25)) : OnKey 17 (0 : Fin 1792 → Fp) A 0 ∧ Parcels (n := 1792) 17 A 0 0 :=
  ⟨fun _ => ⟨0, low_zero, by simp, by simp⟩, fun _ _ _ => ⟨low_zero, by simp⟩⟩
theorem took_liar (o : Fin 1792 → Fp) : Took (upTo 17) univ 0 (liar o) := fun i hi _ _ _ => by
  rw [liar, if_neg (by rintro rfl; simp [upTo] at hi)]; simp
/-- Shares that are true for one key are false for another. -/
theorem one_key {s s' : Fin 1792 → Fp} {y : Fin 25 → Fin 1792 → Fp} (h : OnKey 17 s univ y) (h' : OnKey 17 s' univ y) : s = s' := funext fun c => by
  obtain ⟨f, deg, zero, val⟩ := h c
  obtain ⟨g, deg', zero', val'⟩ := h' c
  rw [← zero, ← zero', ← lam_zero (N := 25) (D := univ) (by norm_num) deg (by simp), ← lam_zero (N := 25) (D := univ) (by norm_num) deg' (by simp)]
  exact sum_congr rfl fun i hi => by rw [val i hi, val' i hi]
theorem liar_false {o : Fin 1792 → Fp} (ho : o ≠ 0) : ¬OnKey 17 0 univ (taken (upTo 18) (liar o)) := fun h => by
  have lam0 : lam (upTo 18) 17 ≠ 0 := prod_ne_zero_iff.2 fun u hu =>
    mul_ne_zero (pt_ne (by norm_num) u) (inv_ne_zero (sub_ne_zero.2 fun e => (mem_erase.1 hu).1 (pt_inj (by norm_num) e)))
  have := one_key h (s' := fun c => lam (upTo 18) 17 * o c) fun c => ⟨C _, degree_C_le.trans_lt (by norm_num), eval_C, fun j _ => by
    simp [taken, liar, show (17 : Fin 25) ∈ upTo 18 by decide]⟩
  exact ho (funext fun c => (mul_eq_zero.1 (congrFun this c).symm).resolve_left lam0)
theorem sent_liar {d : ℕ} (o : Fin 1792 → Fp) (θ : Fin d → Ext) (γ : Fin 1792 → Ext) (j : Fin 25) :
    sent (upTo 18) (liar o) θ γ j = dualWeight (upTo 18) θ 17 * ∑ c, o c • γ c := by
  rw [sent, sum_eq_single_of_mem 17 (by decide) fun i _ ne => by simp [liar, ne]]
  simp [liar]

theorem slips_liar {d : ℕ} {o : Fin 1792 → Fp} (ho : o ≠ 0) {θ : Fin d → Ext} {γ : Fin 1792 → Ext} (z : dualWeight (upTo 18) θ 17 * ∑ c, o c • γ c = 0) : Slips 17 17 (upTo 18) (liar o) θ γ :=
  ⟨0, upTo 17, 0, 0, univ, 0, by decide, by decide, (true_zero _).1, (true_zero _).2, by simp, took_liar o, fun j _ => ((sent_liar ..).trans z).symm, ⟨0, low_zero, by simp, by simp⟩, liar_false ho⟩

/-- **Witness.** Among 18 dealers, 17 are true and one deals a false parcel. The false shares pass with chance at least `p'⁻¹¹`. -/
theorem oneLiar : #(upTo 18) = 18 ∧ 1 / 1048573 ^ 11 ≤ chance fun z : (Fin (#(upTo 18) - 17) → Ext) × (Fin 1792 → Ext) => Slips 17 17 (upTo 18) (liar 1) z.1 z.2 := by
  refine ⟨by decide, ?_⟩
  have pos : (0 : ℝ) < Nat.card (Fin 1792 → Ext) := Nat.cast_pos.2 Nat.card_pos
  rw [chance, Nat.card_prod, Nat.card_fun (α := Fin _), card_ext, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin, show #(upTo 18) - 17 = 1 by decide, pow_one,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.card_le_card_of_injective (fun γ => ⟨(0, γ), slips_liar one_ne_zero (by simp [dualWeight])⟩)
    fun γ γ' e => congrArg (·.1.2) e)) (by positivity)

/-- **Control.** With 16 true dealers, the others shift the key unseen, however many they are: each list passes and the shares are false. At 17 dealers this is one false dealer at `a = 0`. -/
theorem fewTrue (D : Finset (Fin 25)) (hD : 17 ≤ #D) : ∃ G : Dealt, Took (upTo 16) univ 0 G ∧ (∀ (θ : Fin (#D - 17) → Ext) γ, Passes 17 (sent D G θ γ)) ∧ ¬OnKey 17 0 univ (taken D G) := by
  set V : Fp[X] := ∏ u ∈ upTo 16, (X - C (pt u))
  have deg : V.degree < 17 := by
    rw [degree_prod]; simp only [degree_X_sub_C, sum_const, show #(upTo 16) = 16 by decide]; norm_num
  obtain ⟨pass, on⟩ := honest 25 25 1792 17 17 D (fun _ => V.eval 0) (fun i _ => V.eval (pt i)) (fun i _ => C (V.eval (pt i))) (fun i _ _ => V.eval (pt i)) (by norm_num) hD
    (fun _ => ⟨V, deg, rfl, fun _ _ => rfl⟩) (fun _ _ _ => ⟨degree_C_le.trans_lt (by norm_num), eval_C⟩) fun _ _ _ _ _ => eval_C.symm
  refine ⟨_, fun i hi _ _ _ => ?_, pass, fun h => ?_⟩
  · rw [eval_prod, prod_eq_zero hi (by simp)]; simp
  · refine prod_ne_zero_iff.2 (fun u _ => ?_) ((eval_prod ..).symm.trans (congrFun (one_key on h) 0))
    simpa using pt_ne (by norm_num) u

/-- **Control.** If (R5) drops the point `(0, 0)`, the list of one false dealer among 18 lies on a polynomial of low degree for all `θ` and `γ`. -/
theorem noZero {d : ℕ} (θ : Fin d → Ext) (γ : Fin 1792 → Ext) :
    (∃ f : Ext[X], f.degree < 17 ∧ ∀ l, f.eval (algebraMap Fp Ext (pt l)) = sent (upTo 18) (liar 1) θ γ l) ∧ ¬OnKey 17 0 univ (taken (upTo 18) (liar 1)) :=
  ⟨⟨C _, degree_C_le.trans_lt (by norm_num), fun l => eval_C.trans (sent_liar ..).symm⟩, liar_false one_ne_zero⟩

/-- **Control.** A false dealer among 18 that sees `γ` before it deals passes for all `θ`. -/
theorem seesFirst (γ : Fin 1792 → Ext) : ∃ G : Dealt, ∀ (d : ℕ) (θ : Fin d → Ext), Slips 17 17 (upTo 18) G θ γ := by
  have := Module.Finite.of_finite (R := Fp) (M := Ext)
  obtain ⟨o, zero, ne⟩ := (Submodule.ne_bot_iff _).1 ((Fintype.linearCombination Fp γ).ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_fin_fun, (AdjoinRoot.powerBasis' monic_modulus).finrank, AdjoinRoot.powerBasis'_dim, degree_modulus]; norm_num))
  exact ⟨liar o, fun d θ => slips_liar ne (by rw [← Fintype.linearCombination_apply, LinearMap.mem_ker.1 zero, mul_zero])⟩

end Glaze.Game.Joined.Renewal.Witness
