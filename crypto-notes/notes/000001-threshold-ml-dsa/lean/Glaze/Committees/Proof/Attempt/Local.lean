import Glaze.Committees.Proof.Attempt.Frame
/-! # The stake at a picked challenge -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Real Ogive
open Finset hiding image
open scoped ENNReal
open Ogive.Three (Kind Known Sound hiddenSet knownCount triple Errors cutAt shapes)
open Ogive.Core (Picked valuesOf)
open Ogive.Local (Lists lists spread joint flat each_bind tsum_ind peeled values_eq mem_hidden fst_apply)
open Rime (Challenge)
open Rime.Constants (Good ec wide onCoset)
open RimeCapped (coin)
variable {h : ℕ}

theorem coin_given {β : Type} (p : PMF β) (E : β → Prop) (F : Bool → β → ℝ≥0∞) :
    mean (coin (chance p E)) (fun b => mean (given p fun x => E x ↔ b) (F b)) = mean p fun x => F (decide (E x)) x := by
  have a : ENNReal.ofReal (chance p E) = p.toOuterMeasure {x | E x ↔ true} := by
    rw [chance, ENNReal.ofReal_toReal (event_ne_top _ _)]; simp
  have l : chance p E ≤ 1 := ENNReal.ofReal_le_one.1 (a.trans_le (event_le_one _ _))
  have b : ENNReal.ofReal (1 - chance p E) = p.toOuterMeasure {x | E x ↔ false} := by
    rw [chance, ← toReal_event_compl, ENNReal.ofReal_toReal (event_ne_top _ _)]; congr 1; ext x; simp
  rw [RimeCapped.mean_coin (r := chance p E) ENNReal.toReal_nonneg l, a, b, mul_mean_given, mul_mean_given, ← mean_add]
  exact mean_congr _ fun x _ => by by_cases c : E x <;> simp [c]
section
variable (ρ : Row) (τ : Test) (kit : PMF ℕ) (A : Mat) (c : Challenge) (X : Fin h → Pair) (n' : ℤ) (e : Fin h → Fin 3) (s : Pair)
/-- The nonces, the total count and the number. -/
def whole : PMF ((Fin h → Pair) × ℤ × ℕ) := do
  let y ← each h fun _ => ρ.exactNonce A; let n ← each h fun g => ρ.exactCount (y g) c (X g); pure (y, n' + ∑ g, n g, ← kit)
def seen (x : (Fin h → Pair) × ℤ × ℕ) : (Fin 3 → ρ.Value) × Rest ρ := (spread e fun g => ρ.value (image A (x.1 g)), some ((x.2.2 - x.2.1 : ℤ) : ρ.Circle),
  if τ.Passes ((x.2.2 - x.2.1 : ℤ) : ρ.Circle) then some ((∑ j, x.1 j).1 + scale c s.1) else none)
def shown (o : Outcome ρ h) : (Fin 3 → ρ.Value) × Rest ρ := (spread e o.1, some (o.2.1 : ρ.Circle), o.2.2.map fun y => (∑ j, y j).1 + scale c s.1)
/-- The part of the attempt in the range. -/
def kept (b : (Fin 3 → ρ.Value) × Rest ρ) : ℝ≥0∞ := mean (whole ρ kit A c X n') fun x => ind (τ.InRange x.2.1 ∧ seen ρ τ A c e s x = b)
theorem kept_le (b) : kept ρ τ kit A c X n' e s b ≤ (whole ρ kit A c X n').map (seen ρ τ A c e s) b := by
  rw [← mean_ind_eq, mean_map]
  exact mean_mono _ fun x _ => ind_mono And.right
theorem kept_le_mul (R : Ranged ρ τ) (small : ∀ E ∈ kit.support, E < 2 ^ ρ.g * (τ.chain + 1)) {Q : PMF (Option (Outcome ρ h))} {K : ℝ≥0∞}
    (hQ : ∀ o, realAttempt ρ τ n' kit A c X (some o) ≤ K * Q (some o)) (b) :
    kept ρ τ kit A c X n' e s b ≤ K * mean Q (·.elim 0 fun o => ind (shown ρ c e s o = b)) := by
  have : kept ρ τ kit A c X n' e s b = mean (realAttempt ρ τ n' kit A c X) (·.elim 0 fun o => ind (shown ρ c e s o = b)) := by
    simp only [kept, whole, realAttempt, mean_bind', mean_pure']
    refine mean_congr _ fun y _ => mean_congr _ fun n _ => mean_congr _ fun E hE => ?_
    by_cases r : τ.InRange (n' + ∑ g, n g)
    · simp only [r, if_true, true_and, Option.elim, seen, shown, (window ρ τ R E (small E hE) _ r).1]
      split_ifs <;> rfl
    · simp [r]
  rw [this, RimeCapped.mean_option, RimeCapped.mean_option]
  simp only [Option.elim, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun o => by rw [← mul_assoc]; exact mul_le_mul_left (hQ o) _
/-- The values, split by the range. -/
theorem fst_split (v : Fin 3 → ρ.Value) : ((whole ρ kit A c X n').map (seen ρ τ A c e s)).map Prod.fst v = ∑' z, kept ρ τ kit A c X n' e s (v, z) +
    mean (whole ρ kit A c X n') fun x => ind ((spread e fun g => ρ.value (image A (x.1 g))) = v) * ind ¬ τ.InRange x.2.1 := by
  have : ∑' z, kept ρ τ kit A c X n' e s (v, z) = mean (whole ρ kit A c X n') fun x => ind (τ.InRange x.2.1 ∧ (seen ρ τ A c e s x).1 = v) := by
    simp only [kept, tsum_mean, tsum_ind]
  rw [this, ← mean_add, ← mean_ind_eq, mean_map, mean_map]
  refine mean_congr _ fun x _ => ?_
  by_cases r : τ.InRange x.2.1
  · rw [ind_neg (not_not.2 r), mul_zero, add_zero]; exact ind_congr (by simp [r])
  · rw [ind_neg (p := _ ∧ _) fun c => r c.1, ind_pos r, zero_add, mul_one]; rfl
/-- The mass outside the range. -/
theorem lost_le {K : ℝ≥0∞} (hJ : ∀ j, RatioLe K (joint ρ A c (X j)) (flat ρ)) (v : Fin 3 → ρ.Value) :
    mean (whole ρ kit A c X n') (fun x => ind ((spread e fun g => ρ.value (image A (x.1 g))) = v) * ind ¬ τ.InRange x.2.1) ≤
      K ^ h * ((unif (Fin h → ρ.Value)).map (spread e) v * mean (ρ.normalCount h) fun n => ind ¬ τ.InRange (n' + n)) := by
  have r := (ratioLe_each_pow h hJ).mean_le fun x => ind (spread e (fun j => (x j).1) = v) * ind ¬ τ.InRange (n' + ∑ j, (x j).2)
  simp only [joint, flat, each_bind, Ogive.Local.each_map, mean_bind, mean_map, mean_mul] at r
  simp only [whole, mean_bind', mean_pure', mean_mul, mean_const]
  refine r.trans_eq ?_
  rw [mean_mul_const, ← unif_pi, ← mean_ind_eq, mean_map, Row.normalCount, mean_map']
  rfl
end

variable {Γ : Setting} (τ : Test) {A : Mat} (s : Pair) (r : Γ.Party → Pair) (k : Kind Γ) (x : Known Γ) (c : Challenge) {e : Fin h → Fin 3}
theorem realPart_eq (L : Lists (hiddenSet k.1) e) (hs : Sound A k.1 x) : realPart τ (exact Γ) A s r k x c =
    (whole Γ.ρ Γ.D.kit A c (fun j => triple (update r Γ.u s) k.1 (e j)) (knownCount A r k.1 x c)).map (seen Γ.ρ τ A c e s) := by
  refine ext_mean fun g => ?_
  have e1 : nonces (exact Γ) A k = (each h fun _ => Γ.ρ.exactNonce A).map (spread e) := L.each_eq fun _ => Γ.ρ.exactNonce A
  have e2 (y : Fin h → Pair) : valuesOf (M := model Γ τ) A k (spread e y) = spread e fun j => Γ.ρ.value (image A (y j)) :=
    L.spread_ite (fun y => Γ.ρ.value (image A y)) y
  rw [realPart, e1]
  simp only [realRest, opens, exact, if_pos hs, mem_hidden, L.each_eq, whole, seen, reply, mean_bind', mean_bind, mean_pure', mean_map, e2,
    L.spread_at, L.sum_spread, Option.mem_def, Option.some.injEq, exists_eq_left']
theorem ideal_le (hA : Good A) (hV : 2 * 1183 ^ 2 ≤ Γ.ρ.V) (L : Lists (hiddenSet k.1) e) (hh : #(hiddenSet k.1) = h) (hs : Sound A k.1 x) (b) :
    mean (idealAttempt Γ.ρ τ (knownCount A r k.1 x c) A c fun j => triple (update r Γ.u s) k.1 (e j)) (·.elim 0 fun o => ind (shown Γ.ρ c e s o = b)) ≤
      .ofReal ec ^ h * idealPart τ A s r k x c b := by
  have h1 : 1 ≤ h := hh ▸ card_pos.2 ⟨_, (shapes Γ k).1⟩
  have sum := (L.sum_eq _).symm.trans ((shapes Γ k).2.2 r s).2
  rw [← mean_ind_eq (idealPart ..)]
  simp only [idealAttempt, idealPart, idealRest, redraw, hh, if_pos hs, values_eq L, L.sum_eq, L.spread_at, mean_map, mean_map', mean_bind', mean_bind, mean_pure',
    mean_comm (onCoset ..) (given ..)]
  rw [← mean_mul]
  refine mean_mono _ fun v _ => ?_
  rw [rate, coin_given, ← mean_mul]
  refine mean_mono _ fun n _ => ?_
  cases n with
  | none => simp
  | some n =>
    have := (peeled moves hA hV h1 c _ sum fun j => Γ.ρ.point (v j)).mean_le fun z =>
      ind ((spread e v, some (n : Γ.ρ.Circle), if τ.Inside n then some z.1 else none) = b)
    rw [mean_map] at this
    refine le_of_eq_of_le (mean_congr _ fun y _ => ?_) (this.trans_eq ?_)
    · simp only [Option.map_some, Option.elim, shown]; split_ifs <;> rfl
    · simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left', decide_eq_true_eq]; rfl
theorem values_le (F : Fit Γ.ρ τ) (hA : Good A) :
    RatioLe (.ofReal (ec ^ 3)) ((nonces (exact Γ) A k).map (valuesOf (M := model Γ τ) A k)) (Core.Sim.values (hiddenSet k.1)) :=
  Ogive.Local.values_le k gridDraws F.wide F.grid hA
theorem locals {δ : Errors} (F : Fit Γ.ρ τ) (N : Near Γ τ δ) (hA : Good A) (ck : Three.Checked (update r Γ.u s)) (hc : Picked Γ.ρ .three c) :
    let h := #(hiddenSet k.1); let n' := knownCount A r k.1 x c
    Local τ.α (realPart τ (exact Γ) A s r k x c) (idealPart τ A s r k x c) (Core.Sim.values (hiddenSet k.1))
      (.ofReal (ec ^ 3) * if Sound A k.1 x then cutAt Γ.ρ τ.toChoice h n' else 0)
      (.ofReal (((1 + δ.kit) * ec ^ 6) ^ τ.α * (1 + if Sound A k.1 x then Three.excess Γ.ρ τ.toChoice h n' else 0))) := by
  have vals := values_le τ k F hA
  intro h n'
  have e1 : 1 ≤ ec := one_le_ec
  have k0 : 0 ≤ δ.kit := N.number.1
  have α1 : 1 < τ.α := by linarith [F.sizes.2.2]
  have up {y K : ℝ} (y0 : 0 ≤ y) (l : y ≤ K) : ENNReal.ofReal y ^ τ.α ≤ .ofReal (K ^ τ.α) := by
    rw [ENNReal.ofReal_rpow_of_nonneg y0 (by linarith)]; exact ENNReal.ofReal_le_ofReal (rpow_le_rpow y0 l (by linarith))
  have six {j : ℕ} (l : j ≤ 6) : ec ^ j ≤ ec ^ 6 := pow_le_pow_right₀ e1 l
  have fst := idealPart_fst τ A s r k x c
  by_cases hs : Sound A k.1 x
  swap
  · rw [if_neg hs, if_neg hs, add_zero, mul_one]
    refine local_of_le α1 fst _ (K := .ofReal (ec ^ 3)) (fun _ => le_rfl) (fun v => (fst_apply _ v).le.trans le_self_add) ?_
      (up (by positivity) ((six (by norm_num)).trans (le_mul_of_one_le_left (by positivity) (by linarith))))
    have a : realPart τ (exact Γ) A s r k x c = ((nonces (exact Γ) A k).map (valuesOf (M := model Γ τ) A k)).map (·, none, none) := ext_mean fun g => by
      simp [realPart, realRest, opens, hs, reply]
    have b : idealPart τ A s r k x c = (Core.Sim.values (hiddenSet k.1)).map (·, none, none) := ext_mean fun g => by
      simp [idealPart, idealRest, redraw, hs, RimeCapped.mean_coin le_rfl zero_le_one]
    rw [a, b]
    exact vals.map _
  rw [if_pos hs, if_pos hs, cutAt, Three.excess]
  split_ifs with low
  · refine local_of_le α1 fst 0 (K := 0) (fun _ => zero_le) (fun v => ?_) (fun _ => zero_le)
      (by rw [ENNReal.zero_rpow_of_pos (by linarith)]; exact zero_le)
    rw [realPart_fst, mul_one, mul_comm]
    exact (vals v).trans le_add_self
  obtain ⟨o, eo, filter⟩ := Three.filter_of_picked hc
  have L := lists (hiddenSet k.1)
  generalize ((hiddenSet k.1).orderEmbOfFin rfl : Fin h → Fin 3) = e at L
  have h3 : h ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin 3)
  have pass (j : Fin h) : Γ.ρ.Passes (triple (update r Γ.u s) k.1 (e j)) := ck k.1 k.2 _
  have w1 := Γ.ρ.one_le_weight h n'
  have one := oneAttempt Γ.ρ τ F h n' Γ.D.kit δ.kit A _ _ k0 N.number.2 hA filter pass
  have short (j : Fin h) := shorts _ _ _ (by have := F.wide; omega) (pass j) filter
  have small (E) (hE : E ∈ Γ.D.kit.support) : E < 2 ^ Γ.ρ.g * (τ.chain + 1) := by
    by_contra l
    refine N.number.2.support_subset hE ?_
    rw [masses, if_neg (by rw [mul_add] at l; omega), if_neg l, zero_mul, ENNReal.ofReal_zero]
  rw [← eo] at one short
  rw [realPart_eq τ s r k x _ L hs]
  refine local_of_le α1 fst (kept Γ.ρ τ Γ.D.kit A _ _ n' e s) (K := .ofReal ((1 + δ.kit) * ec ^ h * Γ.ρ.weight h n' * ec ^ h))
    (kept_le _ _ _ _ _ _ _ _ _) (fun v => ?_) (fun b => ?_) ?_
  · refine (fst_split _ τ _ _ _ _ _ _ _ v).trans_le (add_le_add_right ((lost_le _ τ _ _ _ _ n' e (fun j => Ogive.Local.joint_le joints F.wide F.grid hA F.B_pos
      (short j)) v).trans ?_) _)
    rw [values_eq L, mul_left_comm, ← ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ e1 h3)) _) _
  · refine (kept_le_mul _ _ _ _ _ _ _ _ _ F.ranged small one b).trans ?_
    rw [ENNReal.ofReal_mul (q := ec ^ h) (by positivity), mul_assoc (ENNReal.ofReal _), ENNReal.ofReal_pow (by linarith)]
    exact mul_le_mul_right (ideal_le τ s r k x _ hA F.sizes.2.1 L rfl hs b) _
  · rw [add_sub_cancel, ← mul_rpow (by positivity) (by linarith)]
    refine up (by positivity) ?_
    rw [mul_right_comm, mul_assoc (1 + δ.kit), ← pow_add]
    gcongr
    omega
end Glaze.Committees
