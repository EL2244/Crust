import Ogive.Proof.Attempt.LocalBase
import RimeCapped.Proof.Basics
/-! # The real attempt of three signers, along the list of its hidden groups -/
noncomputable section
namespace Ogive.Local
open Classical Function Common Real Three
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (Good ec)
open AllLive (wt shift)
variable {h : ℕ}

section
variable (ρ : Row) (κ : Choice) (kit : PMF ℕ) (A : Mat) (c : Challenge) (X : Fin h → Pair) (n' : ℤ) (e : Fin h → Fin 3) (s : Pair)
/-- The total count with the outcome, in the range or not. -/
def whole : PMF (ℤ × Outcome ρ h) := do
  let y ← each h fun _ => ρ.exactNonce A; let n ← each h fun g => ρ.exactCount (y g) c (X g); let E ← kit
  pure (n' + ∑ g, n g, fun g => ρ.value (image A (y g)), if ρ.verdict E 0 (((n' + ∑ g, n g : ℤ) : ℤ) + ρ.lo) = 1 then some y else none)
/-- What the core shows of an outcome. -/
def shown (o : Outcome ρ h) : Core.Shown ρ := (spread e o.1, o.2.map fun y => (∑ j, y j).1 + scale c s.1)
def InRange (t : ℤ) : Prop := κ.low ≤ t ∧ t ≤ κ.high
theorem realAttempt_eq : realAttempt ρ κ kit A c X n' = (whole ρ kit A c X n').map fun x => if InRange κ x.1 then some x.2 else none := by
  refine ext_mean fun g => ?_
  simp only [realAttempt, whole, InRange, mean_bind', mean_pure', mean_map]
  refine mean_congr _ fun _ _ => mean_congr _ fun _ _ => mean_congr _ fun _ _ => ?_
  congr
/-- The part of the attempt in the range. -/
def kept (b : Core.Shown ρ) : ℝ≥0∞ := mean (whole ρ kit A c X n') fun x => ind (InRange κ x.1 ∧ shown ρ c e s x.2 = b)
theorem kept_le (b : Core.Shown ρ) : kept ρ κ kit A c X n' e s b ≤ (whole ρ kit A c X n').map (fun x => shown ρ c e s x.2) b := by
  rw [← mean_ind_eq, mean_map]
  exact mean_mono _ fun x _ => ind_mono And.right
theorem kept_eq (b : Core.Shown ρ) : kept ρ κ kit A c X n' e s b =
    ∑' o, realAttempt ρ κ kit A c X n' (some o) * ind (shown ρ c e s o = b) := by
  have := RimeCapped.mean_option (realAttempt ρ κ kit A c X n') (·.elim 0 fun o => ind (shown ρ c e s o = b))
  simp only [Option.elim, mul_zero, zero_add] at this
  rw [← this, realAttempt_eq, mean_map]
  refine mean_congr _ fun x _ => ?_
  by_cases r : InRange κ x.1
  · simp only [r, true_and, if_true]
  · simp only [r, false_and, if_false, ind_neg not_false]
theorem kept_le_mul {Q : PMF (Outcome ρ h)} {K : ℝ≥0∞} (hQ : ∀ o, realAttempt ρ κ kit A c X n' (some o) ≤ K * Q o) (b : Core.Shown ρ) :
    kept ρ κ kit A c X n' e s b ≤ K * Q.map (shown ρ c e s) b := by
  rw [kept_eq, ← mean_ind_eq, mean_map, mean, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun o => by rw [← mul_assoc]; exact mul_le_mul_left (hQ o) _
theorem tsum_ind {Z V : Type} (p : Prop) (b : V × Z) (v : V) : ∑' z, ind (p ∧ b = (v, z)) = ind (p ∧ b.1 = v) := by
  rw [tsum_eq_single b.2 fun z hz => ind_neg fun c => hz (by rw [c.2])]
  exact ind_congr (and_congr_right fun _ => by simp [Prod.ext_iff])
/-- The values, split by the range. -/
theorem fst_split (v : Fin 3 → ρ.Value) : ((whole ρ kit A c X n').map fun x => shown ρ c e s x.2).map Prod.fst v =
    ∑' z, kept ρ κ kit A c X n' e s (v, z) + mean (whole ρ kit A c X n') fun x => ind (spread e x.2.1 = v) * ind ¬ InRange κ x.1 := by
  have : ∑' z, kept ρ κ kit A c X n' e s (v, z) = mean (whole ρ kit A c X n') fun x => ind (InRange κ x.1 ∧ spread e x.2.1 = v) := by
    simp only [kept, mean]
    rw [ENNReal.tsum_comm]
    exact tsum_congr fun x => by rw [ENNReal.tsum_mul_left, tsum_ind]; rfl
  rw [this, ← mean_add, ← mean_ind_eq, mean_map, mean_map]
  refine mean_congr _ fun x _ => ?_
  by_cases r : InRange κ x.1
  · rw [ind_neg (not_not.2 r), mul_zero, add_zero]; exact ind_congr (by simp [r, shown])
  · rw [ind_neg (p := _ ∧ _) fun c => r c.1, ind_pos r, zero_add, mul_one]; rfl
/-- The value and the count of one group, and the same for a uniform value and an exactly normal score. -/
def joint (X : Pair) : PMF (ρ.Value × ℤ) := (ρ.exactNonce A).bind fun y => (ρ.exactCount y c X).map (ρ.value (image A y), ·)
def flat : PMF (ρ.Value × ℤ) := (unif ρ.Value).bind fun v => ρ.single.map (v, ·)
variable {ρ A c X}
theorem joint_le (J : Joints) (hV : 1183 ^ 2 < ρ.V) (gr : ρ.Gridded) (hA : Good A) (hB : 0 < ρ.B) {X : Pair}
    (hX : wt (shift c X) (shift c X) / (288 * ρ.V) ≤ (1 - ρ.ζ) * ρ.B ^ 2) : RatioLe (.ofReal ec) (joint ρ A c X) (flat ρ) := fun (v, n) => by
  rw [flat, Rime.Constants.bind_pair_apply, unif_apply, ← mul_assoc]
  refine le_of_eq_of_le ?_ (J ρ A c X v n hV gr hA hB hX)
  rw [joint, RimeCapped.bind_apply']
  refine mean_congr _ fun y _ => ?_
  rw [← mean_ind_eq, mean_map, ← mean_ind_eq, ← mean_mul]
  exact mean_congr _ fun m _ => by rw [← ind_and]; exact ind_congr Prod.ext_iff
/-- The mass outside the range. -/
theorem lost_le {K : ℝ≥0∞} (hJ : ∀ j, RatioLe K (joint ρ A c (X j)) (flat ρ)) (v : Fin 3 → ρ.Value) :
    mean (whole ρ kit A c X n') (fun x => ind (spread e x.2.1 = v) * ind ¬ InRange κ x.1) ≤
      K ^ h * ((unif (Fin h → ρ.Value)).map (spread e) v * mean (ρ.normalCount h) fun n => ind ¬ InRange κ (n' + n)) := by
  have r := (ratioLe_each_pow h hJ).mean_le fun x => ind (spread e (fun j => (x j).1) = v) * ind ¬ InRange κ (n' + ∑ j, (x j).2)
  simp only [joint, flat, each_bind, each_map, mean_bind, mean_map, mean_mul] at r
  simp only [whole, mean_bind', mean_pure', mean_mul, mean_const]
  refine r.trans_eq ?_
  rw [mean_mul_const, ← unif_pi, ← mean_ind_eq, mean_map, Row.normalCount, mean_map']
  rfl
end

variable {Γ : Setting} (A : Mat) (r : Γ.Party → Pair) (s : Pair) (k : Kind Γ) (x : Known Γ) (c : Challenge) {e : Fin h → Fin 3}
theorem mem_hidden (g : Fin 3) : Hidden k.1 g ↔ g ∈ hiddenSet k.1 := by simp [hiddenSet]
theorem values_eq {G : Finset (Fin 3)} (L : Lists G e) : Core.Sim.values (ρ := Γ.ρ) G = (unif (Fin h → Γ.ρ.Value)).map (spread e) := by
  rw [Core.Sim.values, L.each_eq fun _ => unif _, unif_pi (n := h)]
theorem realPart_eq (L : Lists (hiddenSet k.1) e) (hs : Sound A k.1 x) : Core.realPart (exact Γ) A r s k x c =
    (whole Γ.ρ Γ.D.kit A c (fun j => triple (update r Γ.u s) k.1 (e j)) (knownCount A r k.1 x c)).map fun y => shown Γ.ρ c e s y.2 := by
  refine ext_mean fun g => ?_
  have e1 : Core.nonces (exact Γ) A k = (each h fun _ => Γ.ρ.exactNonce A).map (spread e) := L.each_eq fun _ => Γ.ρ.exactNonce A
  have e2 (y : Fin h → Pair) : Core.valuesOf (M := model Γ) A k (spread e y) = spread e fun j => Γ.ρ.value (image A (y j)) :=
    L.spread_ite (fun y => Γ.ρ.value (image A y)) y
  unfold Core.realPart
  rw [e1]
  simp only [exact, Three.laws, if_pos hs, mem_hidden, L.each_eq, whole, shown, mean_bind', mean_pure', mean_map, e2,
    L.spread_at, L.sum_spread, decide_eq_true_eq]
  refine mean_congr _ fun y _ => mean_congr _ fun n _ => mean_congr _ fun E _ => ?_
  split_ifs <;> rfl
end Ogive.Local
