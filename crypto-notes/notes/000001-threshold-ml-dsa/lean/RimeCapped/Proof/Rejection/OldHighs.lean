import RimeCapped.Proof.Rejection.Signer
import RimeCapped.Proof.Early.Filter
/-! # The high bits of a kept attempt are hard to name before Reveal -/
noncomputable section
namespace RimeCapped.Reject.Old
open Classical Finset Function Real Common Row
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat} {β γ : Type}

/-- Off the set I, the high bits are the top four bits of the index plus a value that the index modulo L fixes. -/
theorem highs_inj (hL : (ρ.L : ℕ) ∣ 523776) (e : Fin ρ.J) (I : Places ρ.m) {k k' : ρ.Index} (r : ρ.Fine) (hl : low k = low k')
    (hI : ∀ p ∈ I.1, k p = k' p) (h : highs A e I k r = highs A e I k' r) : k = k' := funext fun p => by
  by_cases hp : p ∈ I.1
  · exact hI p hp
  have d := dA_mul hL
  have a : (k p).val % ρ.L = (k' p).val % ρ.L := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrFun hl p)
  have t : (k p).val / ρ.L < 16 := Nat.div_lt_of_lt_mul ((k p).val_lt.trans_eq (mul_comm _ _))
  have t' : (k' p).val / ρ.L < 16 := Nat.div_lt_of_lt_mul ((k' p).val_lt.trans_eq (mul_comm _ _))
  have s (v : ℕ) : (ρ.dA : ℤ) * v = (ρ.dA * (v % ρ.L) : ℕ) + 523776 * (v / ρ.L : ℕ) := by
    rw [← Nat.mod_add_div v ρ.L, Nat.mod_add_div]
    exact_mod_cast (by rw [← d, mul_assoc, ← mul_add, Nat.mod_add_div] : ρ.dA * v = ρ.dA * (v % ρ.L) + 523776 * (v / ρ.L))
  have := congrFun h p
  simp only [highs, hp, false_and, filter_false, sum_empty, mul_zero, add_zero, ZMod.intCast_eq_intCast_iff', s, a, q] at this
  suffices e : (k p).val / ρ.L = (k' p).val / ρ.L from ZMod.val_injective _ (by
    rw [← Nat.mod_add_div (k p).val ρ.L, ← Nat.mod_add_div (k' p).val ρ.L, a, e])
  generalize (k p).val / ρ.L = u at *
  generalize (k' p).val / ρ.L = u' at *
  generalize ρ.dA * ((k' p).val % ρ.L) = b at *
  omega

/-- A mean splits along the values of a function. -/
theorem mean_split (p : PMF β) (f : β → γ) (φ : β → ℝ≥0∞) : mean p φ = mean (p.map f) fun c => mean (given p (f · = c)) φ := by
  have e (c : γ) : p.map f c * mean (given p (f · = c)) φ = mean p fun b => if f b = c then φ b else 0 := by
    rw [← mean_ind_eq, mean_map, mean_ind]
    exact (mul_mean_given p (f · = c) φ).trans (mean_congr _ fun b _ => by congr)
  rw [mean, mean, tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun b => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (f b) fun c hc => if_neg (Ne.symm hc), if_pos rfl]
theorem event_ne_zero {p : PMF β} {E : β → Prop} {b : β} (hb : b ∈ p.support) (h : E b) : p.toOuterMeasure {x | E x} ≠ 0 :=
  event_ne_zero_iff.2 ⟨b, h, hb⟩
theorem mem_given {p : PMF β} {E : β → Prop} {b : β} (hb : b ∈ p.support) (h : E b) : b ∈ (given p E).support := by
  rw [PMF.mem_support_iff, given_apply (event_ne_zero hb h), if_pos h]
  exact mul_ne_zero hb (ENNReal.inv_ne_zero.2 (event_ne_top _ _))
theorem mean_full (x : Pair) (accept : ℝ → PMF Bool) (I : Places ρ.m) (φ : ρ.Index → Option (Vec 6 ℤ) → ℝ≥0∞) :
    mean (full A I) (fun v => φ v.2.1 v.2.2) =
      mean (exactReads A x accept).index fun k => mean ((exactReads A x accept).finer k I) (φ k) := by
  rw [mean_split (full A I) (·.2.1), ← index_full x accept I]
  refine mean_congr _ fun k hk => ?_
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hk
  refine Eq.trans ?_ (mean_map' ..).symm
  exact mean_congr _ fun v' hv' => by rw [given_passes (event_ne_zero (E := (·.2.1 = v.2.1)) hv rfl) hv']

/-- The bound on each value of the top bits off I. -/
def topMass (ρ : Row) (κ : Choice) : ℝ≥0∞ := .ofReal (κ.e1 ^ 4 * 16 ^ (6 * ρ.m - 1536 : ℤ))
/-- Given the indices modulo L and a keep, each string of high bits has a small chance, whatever the others add. -/
theorem highs_rare (S : Signer ρ κ A) (hL : (ρ.L : ℕ) ∣ 523776) (x : Pair) (accept : ℝ → PMF Bool) (l : ρ.Low) (e : Fin ρ.J) (I : Places ρ.m)
    (up : ρ.Index) (fine : ρ.Fine) (w : Vec 6 (ZMod 16)) :
    mean (full A I) (fun v => ind ((low v.2.1 = l ∧ v.2.2.isSome) ∧ highs A e I (v.2.1 + up) (steps I (v.2.2.getD 0) + fine) = w)) ≤
      topMass ρ κ * mean (full A I) fun v => ind (low v.2.1 = l ∧ v.2.2.isSome) := by
  let f (v : Pair × ρ.Index × Option (Vec 6 ℤ)) := (low v.2.1, (fun p => if p ∈ I.1 then v.2.1 p else 0 : ρ.Index), v.2.2)
  have F (v v₀) : f v = f v₀ ↔ low v.2.1 = low v₀.2.1 ∧ (∀ p ∈ I.1, v.2.1 p = v₀.2.1 p) ∧ v.2.2 = v₀.2.2 := by
    simp only [f, Prod.mk.injEq, funext_iff (f := fun p => if p ∈ I.1 then v.2.1 p else 0)]
    refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun p => ?_
    by_cases c : p ∈ I.1 <;> simp [c]
  rw [mean_split _ f, ← mean_mul]
  refine le_trans (mean_mono (g' := fun c => topMass ρ κ * ind (c.1 = l ∧ c.2.2.isSome)) _ fun c hc => ?_) (mean_map ..).le
  obtain ⟨v₁, hv₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
  have z := event_ne_zero (E := (f · = f v₁)) hv₁ rfl
  by_cases c : ∃ v₀ ∈ (given (full A I) (f · = f v₁)).support, (low v₀.2.1 = l ∧ v₀.2.2.isSome) ∧
      highs A e I (v₀.2.1 + up) (steps I (v₀.2.2.getD 0) + fine) = w
  · obtain ⟨v₀, hv₀, ⟨h1, h2⟩, h3⟩ := c
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h2
    have e0 : f v₀ = f v₁ := given_passes z hv₀
    have m0 := support_given_subset hv₀
    have hi : idealFiner v₀.2.1 I (some r) ≠ 0 := fun c => by
      have := S.kept x accept v₀.2.1 I r
      rw [c, mul_zero, nonpos_iff_eq_zero] at this
      exact (PMF.mem_support_map_iff ..).2 ⟨v₀, mem_given (E := (·.2.1 = v₀.2.1)) m0 rfl, hr⟩ this
    rw [← e0, ind_pos (show (f v₀).1 = l ∧ (f v₀).2.2.isSome from ⟨h1, h2⟩), mul_one]
    refine le_trans ?_ (S.top v₀.2.1 I r hi)
    rw [map_apply', show (f · = f v₀) = fun v : Pair × ρ.Index × Option (Vec 6 ℤ) => low v.2.1 = low v₀.2.1 ∧ (∀ p ∈ I.1, v.2.1 p = v₀.2.1 p) ∧ v.2.2 = some r from
      funext fun v => propext (hr ▸ F v v₀)]
    refine mean_ind_mono _ fun v hv h => ?_
    obtain ⟨a1, a2, a3⟩ := given_passes (event_ne_zero m0 ⟨rfl, fun _ _ => rfl, hr⟩) hv
    refine add_right_cancel (b := up) (highs_inj (A := A) hL e I (steps I r + fine) (by rw [low_add, low_add, a1]) (fun p hp => ?_) ?_)
    · rw [Pi.add_apply, Pi.add_apply, a2 p hp]
    · have := h.2.trans h3.symm
      rwa [a3, hr] at this
  · exact ((mean_ind_eq_zero ..).2 fun v hv h => c ⟨v, hv, h⟩).le.trans zero_le
end RimeCapped.Reject.Old
