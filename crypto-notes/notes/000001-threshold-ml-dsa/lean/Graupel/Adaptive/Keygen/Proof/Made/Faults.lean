import Graupel.Adaptive.Keygen.Proof.Made.Plan
/-! # Keys from the KEM: failures, repeats and the counts of calls -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Made
open Classical Finset Function Common Common.Threshold Common.Channels
open Net (Seat)
open scoped ENNReal

/-! ## Failures and repeats -/
theorem family_update {ι α : Type} [Fintype ι] [DecidableEq ι] (p : ι → PMF α) (i : ι) (g : (ι → α) → ℝ≥0∞) :
    mean (family p) g = mean (p i) fun a => mean (family p) fun v => g (update v i a) := by
  have e (h : (ι → α) → ℝ≥0∞) : mean (family p) h =
      mean (each _ fun i => p ((Fintype.equivFin ι).symm i)) fun v => h (v ∘ Fintype.equivFin ι) := mean_map ..
  simp only [e]
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  refine mean_congr _ fun a _ => mean_congr _ fun v _ => congrArg g (funext fun j => ?_)
  by_cases c : j = i
  · subst c; simp
  · rw [update_of_ne c, comp_apply, update_of_ne ((Fintype.equivFin ι).injective.ne c)]; rfl
variable {N n : ℕ} {K₀ : Type} [Fintype K₀] [Inhabited K₀] {κ : Capsule K₀}
omit [Fintype K₀] [Inhabited K₀]
theorem mean_capsules (φ : Drawn n κ N → ℝ≥0∞) : mean (drawn n κ) φ =
    mean (family fun _ => κ.keygen) fun k => mean (capsules n κ fun j => (k j).1) fun cap => φ (k, cap) :=
  (mean_bind ..).trans (mean_congr _ fun _ _ => (mean_bind ..).trans (mean_congr _ fun _ _ => mean_pure ..))
theorem fails (s : Slot N n) : mean (drawn n κ) (fun d => ind (κ.decaps (d.1 s.2.2).2 (d.2 s).1 ≠ (d.2 s).2)) = .ofReal κ.failure := by
  rw [Capsule.failure, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_capsules, family_update _ s.2.2]
  refine (mean_congr _ fun k _ => ?_).trans (mean_bind ..).symm
  refine Eq.trans ?_ (mean_bind ..).symm
  refine (mean_congr _ fun keys _ => ?_).trans (mean_const ..)
  rw [capsules, family_update _ s]
  simp only [update_self, mean_const]
  exact mean_congr _ fun c _ => (mean_pure _ ind).symm
theorem repeated {s s' : Slot N n} (ne : s ≠ s') (e : s.2.2 = s'.2.2) :
    mean (drawn n κ) (fun d => ind ((d.2 s).1 = (d.2 s').1)) = .ofReal (repeats κ) := by
  rw [repeats, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), ← mean_ind_true, mean_capsules, family_update _ s.2.2]
  refine (mean_congr _ fun k _ => ?_).trans (mean_bind ..).symm
  refine Eq.trans ?_ (mean_bind ..).symm
  refine (mean_congr _ fun keys _ => ?_).trans (mean_const ..)
  rw [capsules, family_update _ s]
  simp only [update_self]
  refine mean_congr _ fun c _ => Eq.trans ?_ (mean_bind ..).symm
  rw [family_update _ s', ← e]
  simp only [update_self, update_of_ne ne.symm, mean_const]
  exact mean_congr _ fun c _ => (mean_pure _ ind).symm
theorem faults : Faults := fun N n K₀ _ _ κ => by
  have card : (Fintype.card (Slot N n) : ℝ≥0∞) = .ofReal (N ^ 2 * n) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have r0 : 0 ≤ repeats κ := ENNReal.toReal_nonneg
  have bad (d : Drawn n κ N) (h : ¬ Good d) : (∃ s ∈ (univ : Finset (Slot N n)), κ.decaps (d.1 s.2.2).2 (d.2 s).1 ≠ (d.2 s).2) ∨
      ∃ y ∈ (univ : Finset (Slot N n × Slot N n)), (y.1 ≠ y.2 ∧ y.1.2.2 = y.2.2.2) ∧ (d.2 y.1).1 = (d.2 y.2).1 := by
    by_contra no
    push Not at no
    exact h ⟨fun s => no.1 s (mem_univ _), fun s s' a b => by_contra fun c => no.2 (s, s') (mem_univ _) ⟨c, a⟩ b⟩
  refine (mean_mono _ fun d _ => ind_mono (bad d)).trans ((mean_ind_or_le ..).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (q := repeats κ) (by positivity),
    ENNReal.ofReal_pow (p := N ^ 2 * n) (by positivity), ← card]
  refine add_le_add ((mean_ind_exists_le ..).trans ?_) ((mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (.ofReal (repeats κ)) fun y _ => ?_).trans ?_))
  · simp only [fails, sum_const, card_univ, nsmul_eq_mul, le_refl]
  · by_cases c : y.1 ≠ y.2 ∧ y.1.2.2 = y.2.2.2
    · exact (mean_mono _ fun _ _ => ind_mono And.right).trans (repeated c.1 c.2).le
    · exact mean_le _ fun _ _ => (ind_neg fun e => c e.1).trans_le zero_le
  · rw [card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul, sq]

/-! ## A call names one capsule at most -/
variable {T : ℕ} {J : Rounds.Joint N} {E : Evaluator} {F : Primitives E}
theorem tally_le (cap : Slot N n → κ.CT × K₀) (C) (u : Marks N n) (x : Call T J F n κ) :
    ∑ s, (mark cap C s (u s) x).1 ≤ ∑ s, (u s).1 + (match x with | .half .. => true | _ => false : Bool).toNat := by
  cases x with
  | half a l =>
    by_cases e : ∃ s : Slot N n, ∀ y : Slot N n, y.2.2 = l.2.1 ∧ (cap y).1 = l.2.2.1 ↔ y = s
    · obtain ⟨s, e⟩ := e
      refine (sum_le_sum (g := fun y => (u y).1 + if y = s then 1 else 0) fun y _ => ?_).trans (by simp [sum_add_distrib])
      simp only [mark]
      split_ifs with a b
      exacts [le_rfl, absurd ((e y).1 ((a.1 y).2 rfl)) b, Nat.le_succ _, le_rfl]
    · exact (sum_congr rfl fun s _ => congrArg Prod.fst (if_neg fun a => e ⟨s, a.1⟩)).trans_le (Nat.le_succ _)
  | _ => exact le_rfl
theorem tallies : Tallies := fun T N J loads E F c n K₀ _ _ κ A _ q d h => by
  refine le_antisymm (mean_le _ fun K _ => mean_le _ fun s _ => mean_le _ fun r hr => (ind_neg (not_not.2 ?_)).le) zero_le
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, -, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve, PMF.mem_support_map_iff] at hy
  obtain ⟨w, hw, rfl⟩ := hy
  obtain ⟨m, e⟩ := lawWith_inv_calls (Inv := fun m (u : Laid T J F n κ × _) => ∑ s, (u.1.1.2 s).1 + m ≤ q) (fun x u m l i y hy => by
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨v, -, rfl⟩ := mem_lawWith_map.1 hv
    have := tally_le d.2 u.1.1.1.fallen u.1.1.2 x
    cases x <;> simp only [Bool.toNat_true, Bool.toNat_false] at this l ⊢ <;> omega) (h _) (by simp) w hw
  exact le_self_add.trans e
end Graupel.Adaptive.Keygen.Made
