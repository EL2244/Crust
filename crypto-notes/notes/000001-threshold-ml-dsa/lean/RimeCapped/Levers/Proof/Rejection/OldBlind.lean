import RimeCapped.Levers.Proof.Rejection.OldHighs
import RimeCapped.Proof.Rejection.OldBlind
/-! # An engine that holds the law of index and refinement in place of their values -/
noncomputable section
namespace RimeCapped.Levers.Reject.Old
open Classical Finset Function Real Common Levers.Row RimeCapped.Early RimeCapped.Reject
open RimeCapped.Reject.Old (eq_bind_after)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat}

abbrev Held (ρ : Row) := ρ.Index × Vec 6 ℤ
def drawn (L : Reads ρ) : PMF (ρ.Low × Held ρ) := L.index.map fun k => (low k, k, 0)
def refined (L : Reads ρ) (I : ρ.Places) (h : PMF (Held ρ)) : PMF (Bool × Held ρ) :=
  h.bind fun v => (L.finer v.1 I).map fun r => (r.isSome, v.1, r.getD 0)
/-- The hidden value is the law of index and refinement, given what was shown. -/
def blind (L : Reads ρ) : Engine ρ where
  H := PMF (Held ρ)
  draw := ((drawn L).map Prod.fst).map fun l => (l, after (drawn L) l)
  refine _ I h := ((refined L I h).map Prod.fst).map fun b => (b, after (refined L I h) b)
  shown _ _ h := h.map Prod.fst
  reveal _ _ _ h := h.bind fun v => (unif (Deal ρ)).map fun o => (v.1, v.2, o, .pure (0, 0))
  flag I w c h := (L.flag I w c).map fun b => if b then some h else none
  release I w c _ := L.release I w c
theorem refines (L : Reads ρ) : Refines L.engine (blind L) (fun _ h => h) fun _ _ => True where
  draw := eq_bind_after (drawn L)
  drawOk _ _ := trivial
  refine _ I h _ := eq_bind_after (refined L I h)
  refineOk _ _ _ _ _ _ := trivial
  shownFresh _ _ _ := rfl
  shownDropped _ _ _ _ := rfl
  reveal _ _ _ (h : PMF (Held ρ)) _ := show (h.bind fun v => (unif (Deal ρ)).map fun o => (v.1, v.2, o, ((0, 0) : Held ρ))) =
      (h.bind fun v => (unif (Deal ρ)).map fun o => (v.1, v.2, o, PMF.pure ((0, 0) : Held ρ))).bind fun r => r.2.2.2.map (r.1, r.2.1, r.2.2.1, ·) from
    ext_mean fun φ => by simp
  revealOk _ _ _ _ _ _ _ := trivial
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
/-- The law of an exact index, given its value modulo the cells. -/
def Fresh (A : Mat) (l : ρ.Low) (h : PMF (Held ρ)) : Prop := ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
  ∀ φ, c * mean h φ = mean (exactReads A x accept).index fun k => ind (low k = l) * φ (k, 0)
/-- Each candidate takes each string with a small chance. -/
def Rare (κ : Choice) (I : ρ.Places) (h : PMF (Held ρ)) : Prop :=
  ∀ o up fine n w, mean h (fun v => ind (candidate I (position o I (v.1 + up) (steps I v.2 + fine)) n = w)) ≤ topMass ρ κ
theorem fresh_draw : ∀ r ∈ (blind (exactReads (ρ := ρ) A x accept)).draw.support, Fresh x accept A r.1 r.2 := fun r hr => by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨_, hl, PMF.apply_ne_top _ _, fun φ => (mul_mean_after _ l φ).trans (mean_map ..)⟩
theorem rare_refine (S : Signer ρ κ A) (fit : Fit ρ κ) {l : ρ.Low} {h : PMF (Held ρ)} (hh : Fresh x accept A l h)
    (I : ρ.Places) : ∀ r ∈ ((blind (exactReads A x accept)).refine l I h).support, r.1 = true → Rare κ I r.2 := by
  intro r hr ht o up fine n w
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
  simpa only [← ind_and] using highs_rare S fit x accept l o I up fine n w
/-- The input of a candidate lies in a list with a chance of at most its length times the bound. -/
theorem Rare.one {I : ρ.Places} {h : PMF (Held ρ)} (hh : Rare κ I h) (o : Vec 6 Fq) (aim : Core.Aim ρ) (met : List Bytes) (n : Fin ρ.G) :
    mean h (fun v => ind (inputs aim.mu I (place aim o I v.1 v.2) n ∈ met)) ≤ met.length * topMass ρ κ := by
  have := mean_ind_mem_le (h.map fun v => inputs aim.mu I (place aim o I v.1 v.2) n) (ε := topMass ρ κ)
    (fun y => ?_) {y | y ∈ met} met.length ?_
  · simpa only [mean_map, Set.mem_setOf_eq] using this
  · rw [← mean_ind_eq, mean_map]
    by_cases c : ∃ w, aim.mu ++ w1Encode w = y
    · obtain ⟨w, rfl⟩ := c
      exact (mean_ind_mono _ fun v _ e => w1Encode_injective (List.append_cancel_left e)).trans (hh o _ _ n w)
    · exact ((mean_ind_eq_zero ..).2 fun v _ e => c ⟨_, e⟩).le.trans zero_le
  · rw [← List.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast List.toFinset_card_le met
theorem Rare.met {I : ρ.Places} {h : PMF (Held ρ)} (hh : Rare κ I h) (o : Vec 6 Fq) (aim : Core.Aim ρ) (met : List Bytes) :
    mean h (fun v => ind (∃ n, inputs aim.mu I (place aim o I v.1 v.2) n ∈ met)) ≤ ρ.G * (met.length * topMass ρ κ) := by
  refine (mean_ind_mono _ fun v _ ⟨n, e⟩ => ⟨n, mem_univ n, e⟩).trans ((mean_ind_exists_le univ h _).trans ?_)
  exact (sum_le_card_nsmul _ _ _ fun n _ => hh.one o aim met n).trans (by simp)
end RimeCapped.Levers.Reject.Old
