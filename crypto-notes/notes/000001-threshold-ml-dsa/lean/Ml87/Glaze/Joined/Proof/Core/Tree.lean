import Ml87.Glaze.Joined.Proof.Core.Costs
-- A copy of `Glaze.Joined.Proof.Core.Tree` at the constants of ML-DSA-87.
/-! # Weights on the views of a unit, and products of weights -/
noncomputable section
namespace Glaze.Game.Joined.Units
open Common Common.KeyOnly Common.Ladder Common.Ladder.Inter Function Classical JointTest.Units
open Finset hiding image
open scoped ENNReal

/-- A weighted sum over states. -/
abbrev Weigh (σ : Type) := (σ → ℝ≥0∞) → ℝ≥0∞
/-- `Λ g` is a weighted sum of `g` over states that meet `P`. -/
def Sums {σ : Type} (P : σ → Prop) (Λ : Weigh σ) : Prop := ∃ (H : Type) (w : H → ℝ≥0∞) (f : H → σ), (∀ a, P (f a)) ∧ ∀ g, Λ g = ∑' a, w a * g (f a)
namespace Sums
variable {σ : Type} {P : σ → Prop} {Λ : Weigh σ} (h : Sums P Λ)
include h
theorem mono {g g' : σ → ℝ≥0∞} (le : ∀ s, P s → g s ≤ g' s) : Λ g ≤ Λ g' := by
  obtain ⟨H, w, f, e, h⟩ := h
  rw [h, h]; exact ENNReal.tsum_le_tsum fun a => mul_le_mul_right (le _ (e a)) _
theorem congr {g g' : σ → ℝ≥0∞} (e : ∀ s, P s → g s = g' s) : Λ g = Λ g' :=
  (h.mono fun s hs => (e s hs).le).antisymm (h.mono fun s hs => (e s hs).ge)
theorem tsum {ι : Type} (g : ι → σ → ℝ≥0∞) : Λ (fun s => ∑' i, g i s) = ∑' i, Λ (g i) := by
  obtain ⟨H, w, f, -, h⟩ := h
  simp only [h, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem mul (c : ℝ≥0∞) (g : σ → ℝ≥0∞) : Λ (fun s => c * g s) = c * Λ g := by
  obtain ⟨H, w, f, -, h⟩ := h
  simp only [h, ← ENNReal.tsum_mul_left, mul_left_comm]
theorem zero : Λ (fun _ => 0) = 0 := by simpa using h.mul 0 fun _ => 0
theorem points (g : σ → ℝ≥0∞) : ∑' t, Λ (fun s => ind (s = t)) * g t = Λ g := by
  simp only [mul_comm _ (g _), ← h.mul, ← h.tsum]
  refine congrArg Λ (funext fun s => ?_)
  rw [tsum_eq_single s fun t ht => by rw [ind_neg (Ne.symm ht), mul_zero], ind_pos rfl, mul_one]
theorem sum {ι : Type} (S : Finset ι) (g : ι → σ → ℝ≥0∞) : Λ (fun s => ∑ i ∈ S, g i s) = ∑ i ∈ S, Λ (g i) := by
  simp only [← Finset.tsum_subtype]; exact h.tsum _
theorem imp {P' : σ → Prop} (l : ∀ s, P s → P' s) : Sums P' Λ := let ⟨H, w, f, e, h⟩ := h; ⟨H, w, f, fun a => l _ (e a), h⟩
/-- Weights read through a map, times a factor. -/
theorem map {τ : Type} {P' : τ → Prop} (c : σ → ℝ≥0∞) (f : σ → τ) (l : ∀ s, P s → P' (f s)) : Sums P' fun g => Λ fun s => c s * g (f s) :=
  let ⟨H, w, f', e, h⟩ := h; ⟨H, fun a => w a * c (f' a), fun a => f (f' a), fun a => l _ (e a), fun g => by simp only [h, mul_assoc]⟩
theorem smul (c : ℝ≥0∞) : Sums P fun g => c * Λ g :=
  let ⟨H, w, f, e, h⟩ := h; ⟨H, fun a => c * w a, f, e, fun g => by simp only [h, mul_assoc, ENNReal.tsum_mul_left]⟩
omit h in
theorem point {s : σ} (hs : P s) : Sums P fun g => g s := ⟨Unit, fun _ => 1, fun _ => s, fun _ => hs, fun g => by simp⟩
end Sums

/-! ## Products -/
section Prod
variable {ι σ : Type} [Fintype ι] {P : ι → σ → Prop} {Λ : ι → Weigh σ}
/-- The product of weights. -/
def prodF (Λ : ι → Weigh σ) : Weigh (ι → σ) := fun g => ∑' z : ι → σ, (∏ i, Λ i fun s => ind (s = z i)) * g z
theorem prodF_sums (h : ∀ i, Sums (P i) (Λ i)) : Sums (fun z => ∀ i, P i (z i)) (prodF Λ) := by
  refine ⟨{z : ι → σ // ∀ i, P i (z i)}, fun z => ∏ i, Λ i fun s => ind (s = z.1 i), Subtype.val, fun z => z.2, fun g => ?_⟩
  refine (tsum_subtype_eq_of_support_subset (s := {z | ∀ i, P i (z i)}) (f := fun z => (∏ i, Λ i fun s => ind (s = z i)) * g z) fun z hz i => ?_).symm
  by_contra c
  exact hz (by dsimp only; rw [prod_eq_zero (mem_univ i) (((h i).congr fun s hs => ind_neg fun e : s = z i => c (e ▸ hs)).trans (h i).zero), zero_mul])
/-- One factor, taken inside. -/
theorem prodF_split [d₀ : DecidableEq ι] (h : ∀ i, Sums (P i) (Λ i)) (i : ι) (d : σ) (g : (ι → σ) → ℝ≥0∞) :
    prodF Λ g = prodF (update Λ i fun φ => φ d) fun z => Λ i fun s => g (update z i s) := by
  obtain rfl : d₀ = fun a b => propDecidable (a = b) := Subsingleton.elim _ _
  have key := tsum_update (σ := fun _ => σ) (fun j t => update Λ i (fun φ => φ d) j fun s => ind (s = t)) i (fun _ t => Λ i fun s => ind (s = t)) g
  rw [prodF, prodF]
  refine Eq.trans (tsum_congr fun z => congrArg (· * _) (prod_congr rfl fun j _ => ?_)) (key.symm.trans (tsum_congr fun z => congrArg _ ((h i).points _)))
  by_cases e : j = i
  · subst e
    rw [update_self, update_self, ENNReal.tsum_mul_right, tsum_eq_single d fun t ht => ind_neg (Ne.symm ht), ind_pos rfl, one_mul]
  · rw [update_of_ne e, update_of_ne e]
theorem prodF_prod [Nonempty σ] (h : ∀ i, Sums (P i) (Λ i)) (φ : ι → σ → ℝ≥0∞) : prodF Λ (fun z => ∏ i, φ i (z i)) = ∏ i, Λ i (φ i) := by
  simp only [prodF, ← prod_mul_distrib]
  rw [tsum_prod_pi (σ := fun _ => σ) (fun _ => Classical.arbitrary σ) fun i t => (Λ i fun s => ind (s = t)) * φ i t]
  exact prod_congr rfl fun i _ => (h i).points _
theorem prodF_point (z : ι → σ) (g : (ι → σ) → ℝ≥0∞) : prodF (fun i φ => φ (z i)) g = g z := by
  rw [prodF, tsum_eq_single z fun z' e => ?_, prod_eq_one fun i _ => ind_pos rfl, one_mul]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 e
  rw [prod_eq_zero (mem_univ i) (ind_neg (Ne.symm hi)), zero_mul]
/-- A product of weighted sums, written out over the product of their index sets. -/
theorem prodF_eq {H : Type} [Nonempty H] (w : ι → H → ℝ≥0∞) (f : ι → H → σ) (h : ∀ i φ, Λ i φ = ∑' a, w i a * φ (f i a)) (g : (ι → σ) → ℝ≥0∞) :
    prodF Λ g = ∑' a : ι → H, (∏ i, w i (a i)) * g fun i => f i (a i) := by
  have e (z : ι → σ) : (∏ i, Λ i fun s => ind (s = z i)) = ∑' a : ι → H, (∏ i, w i (a i)) * point (fun i => f i (a i)) z := by
    simp only [h, ← prod_point (σ := fun _ => σ), ← prod_mul_distrib]
    rw [tsum_prod_pi (σ := fun _ => H) (fun _ => Classical.arbitrary H) fun i b => w i b * point (f i b) (z i)]
    exact prod_congr rfl fun i _ => tsum_congr fun b => congrArg _ (by simp only [ind, point, eq_comm])
  simp only [prodF, e, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun a => by simp only [mul_assoc, ENNReal.tsum_mul_left, tsum_point]
end Prod

/-! ## Views -/
/-- The views of a unit, with the replies that a call can have on each and the views that follow. -/
structure Tree (Q : Type) (R : Q → Type) where
  Z : Type
  Ok : Z → Prop
  I : Z → Q → Type
  reply : (z : Z) → (x : Q) → I z x → R x
  move : (z : Z) → (x : Q) → I z x → Z
  inj : ∀ z x, Injective (reply z x)
  keep : ∀ z x i, Ok z → Ok (move z x i)
namespace Tree
variable {Q σ σ' α : Type} {R : Q → Type} (V : Tree Q R)
/-- The sum over the replies to a call. -/
def after (z : V.Z) (x : Q) (F : R x → V.Z → ℝ≥0∞) : ℝ≥0∞ := ∑' i, F (V.reply z x i) (V.move z x i)
/-- A call moves the weights from one view to the next, or covers those of the next. -/
def Steps (h : (x : Q) → σ → PMF (R x × σ)) (Λ : V.Z → Weigh σ) : Prop :=
  (∀ z, Sums (fun _ => True) (Λ z)) ∧ ∀ z x G, V.Ok z → Λ z (fun s => mean (h x s) G) = V.after z x fun r w => Λ w fun t => G (r, t)
def Covers (h : (x : Q) → σ → PMF (R x × σ)) (Λ : V.Z → Weigh σ) : Prop :=
  (∀ z, Sums (fun _ => True) (Λ z)) ∧ ∀ z x G, V.Ok z → (V.after z x fun r w => Λ w fun t => G (r, t)) ≤ Λ z fun s => mean (h x s) G
variable {V} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} {Λ : V.Z → Weigh σ} {Λ' : V.Z → Weigh σ'} (Φ : V.Z → ℝ≥0∞) (S : V.Z → Prop)
theorem after_mono {z x} {F G : R x → V.Z → ℝ≥0∞} (l : ∀ i, F (V.reply z x i) (V.move z x i) ≤ G (V.reply z x i) (V.move z x i)) : V.after z x F ≤ V.after z x G :=
  ENNReal.tsum_le_tsum l
theorem after_mul (z x) (c : ℝ≥0∞) (F : R x → V.Z → ℝ≥0∞) : V.after z x (fun r w => c * F r w) = c * V.after z x F := ENNReal.tsum_mul_left
theorem draw_le {P : σ → Prop} {Λ : Weigh σ} (h : Sums P Λ) {β : Type} (p : PMF β) (g : β → σ → ℝ≥0∞) {b : ℝ≥0∞} (l : ∀ a, Λ (g a) ≤ b) :
    Λ (fun s => mean p fun a => g a s) ≤ b := by
  simp only [mean]
  rw [h.tsum]
  simp only [h.mul]
  exact mean_le p fun a _ => l a
/-- The rule for the mean of a function of the last state, on a set `S` of views that calls do not leave. -/
theorem ends_le (steps : V.Steps h Λ) (φ : σ → ℝ≥0∞) (stay : ∀ z x i, S z → S (V.move z x i)) (last : ∀ z, V.Ok z → S z → Λ z φ ≤ Φ z)
    (fall : ∀ z x, V.Ok z → S z → V.after z x (fun _ => Φ) ≤ Φ z) (u : Prog Q R α) {z : V.Z} (hz : V.Ok z) (hS : S z) :
    Λ z (fun s => mean (lawWith h u s) fun r => φ r.2) ≤ Φ z := by
  induction u generalizing z with
  | ret b => simpa only [lawWith, mean_pure] using last z hz hS
  | draw p k ih => simp only [lawWith, mean_bind]; exact draw_le (steps.1 z) p _ fun b => ih b hz hS
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact (steps.2 z x _ hz).trans_le ((after_mono fun i => ih _ (V.keep z x i hz) (stay z x i hS)).trans (fall z x hz hS))
/-- The rule for the chance of a reply that is not good. -/
theorem faulty_le (steps : V.Steps h Λ) (good : (x : Q) → R x → Prop) (stay : ∀ z x i, S z → S (V.move z x i))
    (fall : ∀ z x, V.Ok z → S z → V.after z x (fun r w => if good x r then Φ w else Λ w fun _ => 1) ≤ Φ z) (u : Prog Q R α) {z : V.Z} (hz : V.Ok z) (hS : S z) :
    Λ z (faulty h good u) ≤ Φ z := by
  induction u generalizing z with
  | ret b => exact (steps.1 z).zero.trans_le zero_le
  | draw p k ih => exact draw_le (steps.1 z) p _ fun b => ih b hz hS
  | ask x k ih =>
    refine (steps.2 z x (fun r => if good x r.1 then faulty h good (k r.1) r.2 else 1) hz).trans_le ((after_mono fun i => ?_).trans (fall z x hz hS))
    split_ifs
    · exact ih _ (V.keep z x i hz) (stay z x i hS)
    · exact le_rfl
/-- The weights after a reply, as a sum over the replies that the view allows. -/
theorem step_points {Λ : V.Z → Weigh σ} (S : ∀ z, Sums (fun _ => True) (Λ z)) (z x r t) :
    step h (fun t => Λ z fun s => ind (s = t)) x r t = Λ z fun s => mean (h x s) fun y => ind (y = (r, t)) := by
  rw [step, (S z).points]; simp only [mean_ind_eq]
theorem after_point {Λ : V.Z → Weigh σ} (S : ∀ z, Sums (fun _ => True) (Λ z)) (z x) (i : V.I z x) (t) :
    (V.after z x fun r w => Λ w fun s => ind ((r, s) = (V.reply z x i, t))) = Λ (V.move z x i) fun s => ind (s = t) := by
  rw [after, tsum_eq_single i fun j e => ((S _).congr fun s _ => ind_neg fun c => e (V.inj z x (congrArg Prod.fst c))).trans (S _).zero]
  simp only [Prod.mk.injEq, true_and]
theorem after_none {Λ : V.Z → Weigh σ} (S : ∀ z, Sums (fun _ => True) (Λ z)) (z x) {r} (hr : ∀ i, V.reply z x i ≠ r) (t) :
    (V.after z x fun r' w => Λ w fun s => ind ((r', s) = (r, t))) = 0 :=
  ENNReal.tsum_eq_zero.2 fun i => ((S _).congr fun s _ => ind_neg fun c => hr i (congrArg Prod.fst c)).trans (S _).zero
/-- The rule for `worth`. -/
theorem worth_le (steps : V.Steps h Λ) (covers : V.Covers h' Λ') (good : (x : Q) → R x → Prop) (c : (x : Q) → R x → ℝ≥0∞) {a : ℝ} (ha : 1 < a)
    (last : ∀ z, V.Ok z → (Λ z fun _ => 1) ^ a / (Λ' z fun _ => 1) ^ (a - 1) ≤ Φ z)
    (fall : ∀ z x, V.Ok z → V.after z x (fun r w => if good x r then (c x r)⁻¹ * Φ w else 0) ≤ Φ z) (u : Prog Q R Unit) {z : V.Z} (hz : V.Ok z) :
    worth h h' good c a u (fun t => Λ z fun s => ind (s = t)) (fun t => Λ' z fun s => ind (s = t)) ≤ Φ z := by
  suffices ∀ {ν : σ → ℝ≥0∞} {ν' : σ' → ℝ≥0∞}, (ν ≤ fun t => Λ z fun s => ind (s = t)) → ((fun t => Λ' z fun s => ind (s = t)) ≤ ν') →
      worth h h' good c a u ν ν' ≤ Φ z from this le_rfl le_rfl
  induction u generalizing z with
  | ret b =>
    intro ν ν' l l'
    have e := (steps.1 z).points fun _ => 1
    have e' := (covers.1 z).points fun _ => 1
    simp only [mul_one] at e e'
    refine le_trans ?_ (last z hz)
    exact ENNReal.div_le_div (ENNReal.rpow_le_rpow ((ENNReal.tsum_le_tsum l).trans e.le) (by linarith))
      (ENNReal.rpow_le_rpow (e'.ge.trans (ENNReal.tsum_le_tsum l')) (by linarith))
  | draw p k ih => exact fun _ _ => zero_le
  | ask x k ih =>
    intro ν ν' l l'
    refine le_trans ?_ (fall z x hz)
    rw [worth, ← (V.inj z x).tsum_eq]
    · refine ENNReal.tsum_le_tsum fun i => ?_
      dsimp only
      split_ifs
      · refine mul_le_mul_right (ih _ (V.keep z x i hz) ((step_mono h l x _).trans fun t => ?_) (le_trans (fun t => ?_) (step_mono h' l' x _))) _
        · rw [step_points steps.1, steps.2 z x _ hz, after_point steps.1]
        · rw [step_points covers.1, ← after_point covers.1 z x i]
          exact covers.2 z x (fun y => ind (y = (V.reply z x i, t))) hz
      · exact le_rfl
    · intro r hr
      by_contra q
      have e : step h ν x r = 0 := step_eq_zero h l (funext fun t => by
        rw [step_points steps.1, steps.2 z x _ hz]; exact after_none steps.1 z x (fun i e => q ⟨i, e⟩) t)
      exact hr (by simp only [e, worth_zero _ _ _ _ _ (show 0 < a by linarith), mul_zero, ite_self])
end Tree
end Glaze.Game.Joined.Units
