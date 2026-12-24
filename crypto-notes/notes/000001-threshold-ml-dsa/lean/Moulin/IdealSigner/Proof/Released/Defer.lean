import Common.Hops.Proof.On
import Common.Tools.Mean
/-! # Values drawn early on one side and late on the other -/
noncomputable section
namespace Moulin.IdealSigner.Released
open Common Classical Function
open Common.Hop (val val_ret val_draw val_ask)
open scoped ENNReal

section Values
variable {Q α σ τ ι : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_one (one : ∀ a s, fin a s ≤ 1) (p : Prog Q R α) (s : σ) : val h fin p s ≤ 1 := mean_le_one _ fun _ => one _ _
/-- The index j names a state on the left and a distribution of states on the right, with a factor and an error. -/
theorem val_defer (π : ι → σ) (κ : ι → PMF τ) (c e : ι → ℝ≥0∞) (Inv : ι → Prop) (one : ∀ a s, fin a s ≤ 1)
    (last : ∀ a j, Inv j → fin a (π j) ≤ c j * mean (κ j) (fin' a) + e j)
    (step : ∀ x (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), (∀ r, F r ≤ 1) →
      (∀ y j, Inv j → F (y, π j) ≤ c j * mean (κ j) (fun t => F' (y, t)) + e j) →
      ∀ j, Inv j → mean (h x (π j)) F ≤ c j * mean (κ j) (fun t => mean (h' x t) F') + e j)
    (p : Prog Q R α) : ∀ j, Inv j → val h fin p (π j) ≤ c j * mean (κ j) (val h' fin' p) + e j := by
  induction p with
  | ret a => intro j i; simpa only [val_ret, funext (val_ret h' fin' a)] using last a j i
  | draw q k ih =>
    intro j i
    simp only [val_draw, funext (val_draw h' fin' q k), Hop.avg_eq_mean]
    rw [mean_comm (κ j), ← mean_mul, ← mean_add_const]; exact mean_mono _ fun b _ => ih b j i
  | ask x k ih =>
    intro j i
    simp only [val_ask, funext (val_ask h' fin' x k), Hop.avg_eq_mean]
    exact step x _ _ (fun r => val_le_one one _ _) (fun y j' i' => ih y j' i') j i
end Values

/-! ## Independent draws at the places of a list -/
section Draws
variable {A X : Type} [DecidableEq A] (x₀ : X)
def draws (law : A → PMF X) : List A → PMF (A → X)
  | [] => .pure fun _ => x₀
  | a :: l => (law a).bind fun x => (draws law l).map (update · a x)
theorem mean_draws_cons (law : A → PMF X) (a l) (G : (A → X) → ℝ≥0∞) :
    mean (draws x₀ law (a :: l)) G = mean (law a) fun x => mean (draws x₀ law l) fun V => G (update V a x) := by
  simp only [draws, mean_bind, mean_map]
theorem draws_congr {law law' : A → PMF X} {l : List A} (h : ∀ a ∈ l, law a = law' a) : draws x₀ law l = draws x₀ law' l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [draws, draws, h a List.mem_cons_self, ih fun b hb => h b (List.mem_cons_of_mem _ hb)]
theorem draws_update {law : A → PMF X} {l : List A} {a : A} (h : a ∉ l) (p : PMF X) : draws x₀ (update law a p) l = draws x₀ law l :=
  draws_congr x₀ fun b hb => update_of_ne (fun e : b = a => h (e ▸ hb)) ..
/-- The draw at one place may come first. -/
theorem mean_draws_at {law : A → PMF X} {l : List A} {a : A} (k : l.Nodup) (h : a ∈ l) (G : (A → X) → ℝ≥0∞) :
    mean (draws x₀ law l) G = mean (law a) fun x => mean (draws x₀ law l) fun V => G (update V a x) := by
  induction l generalizing G with
  | nil => cases h
  | cons b l ih =>
    have k' := List.nodup_cons.1 k
    simp only [mean_draws_cons]
    by_cases e : b = a
    · subst e; simp only [update_idem, mean_const]
    · rw [mean_comm (law a)]
      refine congrArg _ (funext fun y => (ih k'.2 ((List.mem_cons.1 h).resolve_left (Ne.symm e)) _).trans ?_)
      simp only [update_comm e]
theorem mean_draws_put {law : A → PMF X} {l : List A} (a : A) (p : PMF X) (x : X) (G : (A → X) → ℝ≥0∞) :
    mean (draws x₀ (update law a p) l) (fun V => G (update V a x)) = mean (draws x₀ law l) fun V => G (update V a x) := by
  induction l generalizing G with
  | nil => rfl
  | cons b l ih =>
    simp only [mean_draws_cons]
    by_cases e : b = a
    · subst e; simp only [update_idem, mean_const, ih]
    · rw [update_of_ne e]
      refine congrArg _ (funext fun y => ?_)
      simp only [update_comm e]; exact ih fun V => G (update V b y)
/-- A part of the draw at one place shows, and the rest stays to be drawn. -/
theorem mean_draws_show {Y : Type} {law : A → PMF X} {l : List A} {a : A} (k : l.Nodup) (h : a ∈ l) {p : PMF Y} {f : Y → PMF X}
    (e : law a = p.bind f) (s : X → Y) (hs : ∀ y, ∀ x ∈ (f y).support, s x = y) (G : Y → (A → X) → ℝ≥0∞) :
    mean (draws x₀ law l) (fun V => G (s (V a)) V) = mean p fun y => mean (draws x₀ (update law a (f y)) l) (G y) := by
  rw [mean_draws_at x₀ k h, e, mean_bind]
  refine congrArg _ (funext fun y => ?_)
  rw [mean_draws_at x₀ k h, update_self]
  refine mean_congr _ fun x hx => ?_
  simp only [update_self, hs y x hx, mean_draws_put]
end Draws
end Moulin.IdealSigner.Released
