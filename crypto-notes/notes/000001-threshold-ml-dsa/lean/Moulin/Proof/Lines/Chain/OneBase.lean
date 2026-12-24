import Common.Hops.Proof.On
import Common.Hops.Proof.Tools
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Lines.Chain.Box
open Common.Hop Moulin.Proof.Lines.Box
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.OneKey
open Classical Function Shared.Games Common Shared.Gauss
open scoped ENNReal
variable {Q α β γ σ τ Y Z ι : Type} {R : Q → Type} {V : Z → Type}

theorem avg_mono' (p : PMF β) {F F' : β → ℝ≥0∞} (h : ∀ b, F b ≤ F' b) : avg p F ≤ avg p F' := avg_le_avg fun b _ => h b
theorem avg_congr_on {p : PMF β} {F F' : β → ℝ≥0∞} (h : ∀ b ∈ p.support, F b = F' b) : avg p F = avg p F' :=
  le_antisymm (avg_le_avg fun b hb => (h b hb).le) (avg_le_avg fun b hb => (h b hb).ge)
theorem avg_bind' (p : PMF β) (f : β → PMF γ) (F : γ → ℝ≥0∞) : avg (p.bind f) F = avg p fun b => avg (f b) F := avg_bind p f F
theorem avg_swap (p : PMF β) (p' : PMF γ) (F : β → γ → ℝ≥0∞) :
    avg p (fun a => avg p' (F a)) = avg p' fun b => avg p fun a => F a b := by
  unfold avg; simp only [← ENNReal.tsum_mul_left]; rw [ENNReal.tsum_comm]; simp only [mul_left_comm]
theorem avg_fsum (p : PMF β) (S : Finset ι) (F : ι → β → ℝ≥0∞) : avg p (fun b => ∑ i ∈ S, F i b) = ∑ i ∈ S, avg p (F i) := by
  unfold avg; simp only [Finset.mul_sum]; exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
theorem avg_unif_inj [Fintype β] [Nonempty β] (S : β → Prop) (φ : β → β) (inj : ∀ a b, S a → S b → φ a = φ b → a = b)
    {F F' : β → ℝ≥0∞} (off : ∀ b, ¬ S b → F b = 0) (le : ∀ b, S b → F b ≤ F' (φ b)) : avg (unif β) F ≤ avg (unif β) F' := by
  have e : avg (unif β) F = ∑' b : {b // S b}, unif β b * F b := by
    unfold avg
    exact (tsum_subtype_eq_of_support_subset fun b hb => by_contra fun n => hb (by simp [off b n])).symm
  rw [e]
  refine (ENNReal.tsum_le_tsum fun b : {b // S b} => mul_le_mul' (le_of_eq ?_) (le b.1 b.2)).trans
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun b : {b // S b} => φ b.1) (fun a b e => Subtype.ext (inj a b a.2 b.2 e))
      fun b => unif β b * F' b)
  simp [PMF.uniformOfFintype_apply]

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_lost (Rel : σ → τ → Prop) (Lost : σ → Prop) (stay : ∀ x s, Lost s → ∀ r ∈ (h x s).support, Lost r.2)
    (lost : ∀ a s, Lost s → fin a s = 0) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t (F : R x × σ → ℝ≥0∞) (F' : R x × τ → ℝ≥0∞), Rel s t → (∀ r, Lost r.2 → F r = 0) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → val h fin p s ≤ val h' fin' p t := by
  have zero (p : Prog Q R α) : ∀ s, Lost s → val h fin p s = 0 := by
    induction p with
    | ret a => exact fun s b => (val_ret ..).trans (lost a s b)
    | draw q k ih => exact fun s b => by rw [val_draw]; simp [ih _ s b, avg]
    | ask x k ih =>
      intro s b; rw [val_ask]
      exact le_antisymm ((avg_le_avg fun r hr => (ih r.1 r.2 (stay x s b r hr)).le).trans (avg_const ..).le) zero_le
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    exact step x s t _ _ e (fun r hr => zero _ _ hr) fun r s' t' e' => ih r s' t' e'
theorem val_late {hE : Y → (x : Q) → σ → PMF (R x × σ)} (q : PMF Y) (Inv Spent : σ → Prop)
    (keep : ∀ x s, Inv s → (∀ r ∈ (h x s).support, Inv r.2) ∧ ∀ y, ∀ r ∈ (hE y x s).support, Inv r.2)
    (stay : ∀ x s, Inv s → Spent s → (∀ y, hE y x s = h x s) ∧ ∀ r ∈ (h x s).support, Spent r.2)
    (step : ∀ x s, Inv s → ¬ Spent s → (∀ y, hE y x s = h x s) ∨
      (h x s = q.bind (hE · x s) ∧ ∀ y, ∀ r ∈ (hE y x s).support, Spent r.2))
    (p : Prog Q R α) (s : σ) (hs : Inv s) : val h fin p s = avg q fun y => val (hE y) fin p s := by
  have same (p : Prog Q R α) : ∀ s, Inv s → Spent s → ∀ y, val (hE y) fin p s = val h fin p s := by
    induction p with
    | ret a => intro s _ _ y; rw [val_ret, val_ret]
    | draw q' k ih => intro s i b y; rw [val_draw, val_draw]; exact congrArg _ (funext fun c => ih c s i b y)
    | ask x k ih =>
      intro s i b y; rw [val_ask, val_ask, (stay x s i b).1 y]
      exact avg_congr_on fun r hr => ih r.1 r.2 ((keep x s i).1 r hr) ((stay x s i b).2 r hr) y
  induction p generalizing s with
  | ret a => simp only [val_ret]; exact (avg_const ..).symm
  | draw q' k ih => simp only [val_draw]; rw [avg_swap]; exact congrArg _ (funext fun c => ih c s hs)
  | ask x k ih =>
    by_cases b : Spent s
    · simp only [same _ s hs b]; exact (avg_const ..).symm
    · rcases step x s hs b with e | ⟨e, sp⟩
      · simp only [val_ask, e]
        rw [avg_swap]
        exact avg_congr_on fun r hr => ih r.1 r.2 ((keep x s hs).1 r hr)
      · rw [val_ask, e, avg_bind']; simp only [val_ask]
        exact congrArg _ (funext fun y => avg_congr_on fun r hr =>
          (same _ r.2 ((keep x s hs).2 y r hr) (sp y r hr) y).symm)
theorem val_fsum (h : (x : Q) → σ → PMF (R x × σ)) (S : Finset ι) (fin : ι → α → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun a s => ∑ i ∈ S, fin i a s) p s = ∑ i ∈ S, val h (fin i) p s := avg_fsum ..

section
variable (ν : (z : Z) → PMF (V z)) [∀ z, Countable (V z)]
theorem lazy_le_cover {p p' : Prog Z V Bool} {T T' : Tab V} (h : ∀ g, fixed (cover T g) p true ≤ fixed (cover T' g) p' true) :
    lazy ν p T true ≤ lazy ν p' T' true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  rw [← avg_true, ← avg_true, lazy_eq_integral, lazy_eq_integral]
  exact MeasureTheory.lintegral_mono fun g => by rw [avg_true, avg_true]; exact h g
theorem lazy_le_sum (S : Finset ι) {p : Prog Z V Bool} {p' : ι → Prog Z V Bool}
    (h : ∀ g, fixed g p true ≤ ∑ i ∈ S, fixed g (p' i) true) :
    lazy ν p (fun _ => none) true ≤ ∑ i ∈ S, lazy ν (p' i) (fun _ => none) true := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have c (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  simp only [← avg_true, lazy_eq_integral, c]
  rw [← MeasureTheory.lintegral_finsetSum _ fun i _ => measurable_fixed (p' i) indB]
  exact MeasureTheory.lintegral_mono fun g => by simpa only [avg_true] using h g
end
theorem lazy_second (T : Tools) {Z₀ : Type} {V₀ : Z₀ → Type} (ν₀ : (z : Z₀) → PMF (V₀ z)) (ν : (z : Z) → PMF (V z))
    (p : Prog Z V β) : lazy (laws ν₀ ν) (second p) (fun _ => none) = lazy ν p fun _ => none :=
  T.tables.1 Z (Z₀ ⊕ Z) β V (Two V₀ V) ν (laws ν₀ ν) Sum.inr (fun _ v => v) p Sum.inr_injective fun _ => PMF.map_id _
theorem fixed_second' {Z₀ : Type} {V₀ : Z₀ → Type} (g : (z : Z₀ ⊕ Z) → Two V₀ V z) (p : Prog Z V β) :
    fixed g (second p) = fixed (fun z => g (.inr z)) p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem fixed_via' {Z' : Type} {V' : Z' → Type} (g : (z : Z') → V' z) (g' : (z : Z) → V z) {r : (z : Z) → Prog Z' V' (V z)}
    (e : ∀ z, fixed g (r z) = .pure (g' z)) (p : Prog Z V β) : fixed g (p.via r) = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact (fixed_bind g (r z) _).trans (by rw [e, PMF.pure_bind]; exact ih _)
theorem fixed_play (g : (z : Z) → V z) (f : Prog Z V (Unit × σ)) (hs : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V Bool) (A : Unit → Prog Q R α) :
    fixed g (play f hs l A) true = avg (fixed g f) fun y => val (fun x s => fixed g (hs x s)) (fun a s => fixed g (l a s) true) (A ()) y.2 := by
  rw [play, fixed_bind, bind_true]; exact congrArg _ (funext fun y => fixed_run ..)
omit [Kit] in
instance countTwo {Z' : Type} {V' : Z' → Type} [∀ z, Countable (V z)] [∀ z, Countable (V' z)] (z : Z ⊕ Z') :
    Countable (Two V V' z) := by cases z <;> simp only [Two] <;> infer_instance
omit [Kit] in
instance countAns (z : Ora) : Countable z.Ans := by cases z <;> simp only [Ora.Ans] <;> infer_instance
omit [Kit] in
instance countNothing (e : Empty) : Countable (Nothing e) := e.elim
end Moulin.Proof.Lines.OneKey
