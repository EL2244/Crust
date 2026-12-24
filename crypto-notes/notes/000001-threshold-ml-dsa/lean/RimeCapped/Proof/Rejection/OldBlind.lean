import RimeCapped.Proof.Rejection.OldHighs
import Common.Tools.Encoding
/-! # An engine that holds the law of index and refinement in place of their values -/
noncomputable section
namespace RimeCapped.Reject.Old
open Classical Finset Function Real Common Row Early
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat}

abbrev Held (ρ : Row) := ρ.Index × Vec 6 ℤ
def drawn (L : Reads ρ) : PMF (ρ.Low × Held ρ) := L.index.map fun k => (low k, k, 0)
def refined (L : Reads ρ) (I : Places ρ.m) (h : PMF (Held ρ)) : PMF (Bool × Held ρ) :=
  h.bind fun v => (L.finer v.1 I).map fun r => (r.isSome, v.1, r.getD 0)
/-- The hidden value is the law of index and refinement, given what was shown. -/
def blind (L : Reads ρ) : Engine ρ where
  H := PMF (Held ρ)
  draw := ((drawn L).map Prod.fst).map fun l => (l, after (drawn L) l)
  refine _ I h := ((refined L I h).map Prod.fst).map fun b => (b, after (refined L I h) b)
  shown _ _ h := h.map Prod.fst
  reveal _ _ h := h.bind fun v => (unif Out).map fun o => (v.1, v.2, o, .pure (0, 0))
  flag I w c h := (L.flag I w c).map fun b => if b then some h else none
  release I w c _ := L.release I w c
theorem eq_bind_after {α β : Type} (J : PMF (α × β)) :
    J = ((J.map Prod.fst).map fun a => (a, after J a)).bind fun r => r.2.map (r.1, ·) :=
  (bind_after J).symm.trans (by rw [PMF.bind_map (J.map Prod.fst)]; rfl)
theorem refines (L : Reads ρ) : Refines L.engine (blind L) (fun _ h => h) fun _ _ => True where
  draw := eq_bind_after (drawn L)
  drawOk _ _ := trivial
  refine _ I h _ := eq_bind_after (refined L I h)
  refineOk _ _ _ _ _ _ := trivial
  shownFresh _ _ _ := rfl
  shownDropped _ _ _ _ := rfl
  reveal _ _ (h : PMF (Held ρ)) _ := show (h.bind fun v => (unif Out).map fun o => (v.1, v.2, o, ((0, 0) : Held ρ))) =
      (h.bind fun v => (unif Out).map fun o => (v.1, v.2, o, PMF.pure ((0, 0) : Held ρ))).bind fun r => r.2.2.2.map (r.1, r.2.1, r.2.2.1, ·) from
    ext_mean fun φ => by simp
  revealOk _ _ _ _ _ _ := trivial
  flag I w c (h : PMF (Held ρ)) _ := show (h.bind fun v => (L.flag I w c).map fun b => if b then some v else none) =
      ((L.flag I w c).map fun b => if b then some h else none).bind fun r => r.elim (.pure none) fun h' => h'.map some from
    ext_mean fun φ => by
      simp only [mean_bind, mean_map]
      rw [mean_comm]
      refine congrArg _ (funext fun b => ?_)
      cases b <;> simp
  flagOk _ _ _ _ _ _ _ := trivial
  release _ _ _ _ _ := PMF.bind_const ..

variable (x : Pair) (accept : ℝ → PMF Bool)
/-- The law of an exact index, given its value modulo L. -/
def Fresh (A : Mat) (l : ρ.Low) (h : PMF (Held ρ)) : Prop := ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
  ∀ φ, c * mean h φ = mean (exactReads A x accept).index fun k => ind (low k = l) * φ (k, 0)
/-- Each string of high bits has a small chance. -/
def Rare (κ : Choice) (A : Mat) (I : Places ρ.m) (h : PMF (Held ρ)) : Prop :=
  ∀ e up fine w, mean h (fun v => ind (highs A e I (v.1 + up) (steps I v.2 + fine) = w)) ≤ topMass ρ κ
theorem fresh_draw : ∀ r ∈ (blind (exactReads (ρ := ρ) A x accept)).draw.support, Fresh x accept A r.1 r.2 := fun r hr => by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨_, hl, PMF.apply_ne_top _ _, fun φ => (mul_mean_after _ l φ).trans (mean_map ..)⟩
theorem rare_refine (S : Signer ρ κ A) (hL : (ρ.L : ℕ) ∣ 523776) {l : ρ.Low} {h : PMF (Held ρ)} (hh : Fresh x accept A l h)
    (I : Places ρ.m) : ∀ r ∈ ((blind (exactReads A x accept)).refine l I h).support, r.1 = true → Rare κ A I r.2 := by
  intro r hr ht e up fine w
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain rfl : b = true := ht
  obtain ⟨c, c0, c1, hc⟩ := hh
  set J := refined (exactReads A x accept) I h with hJ
  have E (φ : Held ρ → ℝ≥0∞) : c * J.map Prod.fst true * mean (after J true) φ =
      mean (full A I) fun v => ind (low v.2.1 = l ∧ v.2.2.isSome) * φ (v.2.1, v.2.2.getD 0) := by
    rw [mul_assoc, mul_mean_after, hJ, refined, mean_bind, hc,
      mean_full x accept I fun k r => ind (low k = l ∧ r.isSome) * φ (k, r.getD 0)]
    refine congrArg _ (funext fun k => ?_)
    simp only [mean_map, ind_and, mul_assoc, mean_mul]
  have E1 := E fun _ => 1
  simp only [mean_const, mul_one] at E1
  refine (ENNReal.mul_le_mul_iff_right (mul_ne_zero c0 hb) (ENNReal.mul_ne_top c1 (PMF.apply_ne_top _ _))).1 ?_
  refine (E _).le.trans ?_
  rw [E1, mul_comm _ (topMass ρ κ)]
  simpa only [← ind_and] using highs_rare S hL x accept l e I up fine w
/-- The challenge input lies in a list with a chance of at most its length times the bound. -/
theorem Rare.met {I : Places ρ.m} {h : PMF (Held ρ)} (hh : Rare κ A I h) (e : Fin ρ.J) (aim : Core.Aim ρ) (met : List Bytes) :
    mean h (fun v => ind (aim.mu ++ w1Encode (highs A e I (v.1 + aim.up) (steps I v.2 + aim.fine)) ∈ met)) ≤ met.length * topMass ρ κ := by
  have := mean_ind_mem_le (h.map fun v => aim.mu ++ w1Encode (highs A e I (v.1 + aim.up) (steps I v.2 + aim.fine))) (ε := topMass ρ κ)
    (fun y => ?_) {y | y ∈ met} met.length ?_
  · simpa only [mean_map, Set.mem_setOf_eq] using this
  · rw [← mean_ind_eq, mean_map]
    by_cases c : ∃ w, aim.mu ++ w1Encode w = y
    · obtain ⟨w, rfl⟩ := c
      exact (mean_ind_mono _ fun v _ e => w1Encode_injective (List.append_cancel_left e)).trans (hh e _ _ w)
    · exact ((mean_ind_eq_zero ..).2 fun v _ e => c ⟨_, e⟩).le.trans zero_le
  · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast List.toFinset_card_le met
end RimeCapped.Reject.Old
