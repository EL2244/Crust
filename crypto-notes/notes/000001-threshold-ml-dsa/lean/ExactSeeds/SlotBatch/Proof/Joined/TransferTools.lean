import SeedEngine.Setup.Proof.Goals
import Common.Tools.Product
import Common.Tools.StatDist
/-! # Tools: worlds that start late or early, and tables of values from tables of streams -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof.Transfer.Tools
open Classical Finset Function Common
open scoped ENNReal

section Start
variable {Q Z ε α : Type} {R : Q → Type} {V σ : Z → Type} [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
  (begin : (z : Z) → V z → σ z) (key : Q → Option Z)
  (go : (x : Q) → ((z : Z) → Option (σ z)) × ε → PMF (R x × ((z : Z) → Option (σ z)) × ε))
/-- The world `z` is started from `v`, if it was not started before. -/
def fill (z : Z) (v : V z) (w : (z : Z) → Option (σ z)) : (z : Z) → Option (σ z) := update w z (some ((w z).getD (begin z v)))
def late (x : Q) (s : ((z : Z) → Option (σ z)) × ε) : PMF (R x × ((z : Z) → Option (σ z)) × ε) :=
  (key x).elim (go x s) fun z => (unif (V z)).bind fun v => go x (fill begin z v s.1, s.2)
def early (u : (z : Z) → V z) (x : Q) (s : ((z : Z) → Option (σ z)) × ε) : PMF (R x × ((z : Z) → Option (σ z)) × ε) :=
  (key x).elim (go x s) fun z => go x (fill begin z (u z) s.1, s.2)
variable {go} (keep : ∀ x s, ∀ r ∈ (go x s).support, ∀ z, s.1 z ≠ none → r.2.1 z ≠ none)
omit [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] in
theorem fill_some {z z' v} {w : (z : Z) → Option (σ z)} (h : z' = z ∨ w z' ≠ none) : fill begin z v w z' ≠ none := by
  by_cases c : z' = z
  · subst c; simp [fill]
  · simpa [fill, update_of_ne c] using h.resolve_left c
include keep
omit [Fintype Z] [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] in
theorem early_congr {u u' : (z : Z) → V z} (p : Prog Q R α) (s) (h : ∀ z, s.1 z = none → u z = u' z) :
    lawWith (early begin key go u) p s = lawWith (early begin key go u') p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, ih _ s h]
  | ask x k ih =>
    have e : early begin key go u x s = early begin key go u' x s := by
      unfold early
      cases key x with
      | none => rfl
      | some z =>
        dsimp only [Option.elim, fill]
        cases c : s.1 z
        exacts [by rw [h z c], rfl]
    simp only [lawWith, e]
    refine bind_congr_support _ fun r hr => ih _ _ fun z c => h z (by_contra fun n => ?_)
    unfold early at hr
    cases d : key x <;> rw [d] at hr
    exacts [keep _ _ r hr z n c, keep _ _ r hr z (fill_some begin (.inr n)) c]
theorem late_early (p : Prog Q R α) (s) (φ : α × ((z : Z) → Option (σ z)) × ε → ℝ≥0∞) :
    mean (lawWith (late begin key go) p s) φ = mean (unif ((z : Z) → V z)) fun u => mean (lawWith (early begin key go u) p s) φ := by
  induction p generalizing s with
  | ret a => simp only [lawWith, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind, ih]; exact mean_comm _ _ _
  | ask x k ih =>
    simp only [lawWith, mean_bind, ih, late, early]
    cases key x with
    | none => exact mean_comm _ _ _
    | some z =>
      simp only [Option.elim, mean_bind]
      rw [SeedEngine.Setup.Proof.mean_update z]
      refine congrArg _ (funext fun v => (mean_comm _ _ _).trans (congrArg _ (funext fun u => ?_)))
      rw [update_self]
      refine mean_congr _ fun r hr => congrArg (mean · φ) (early_congr begin key keep _ _ fun z' c => (update_of_ne ?_ _ _).symm)
      rintro rfl
      exact keep _ _ r hr _ (fill_some begin (.inl rfl)) c
end Start

section Values
variable {ι : Type} {A B : ι → Type} [Fintype ι] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
theorem unif_pi (I : Fintype ((i : ι) → A i)) (N) : @unif ((i : ι) → A i) I N = Subgaussian.pi fun i => unif (A i) := by
  ext y
  obtain rfl : I = Pi.instFintype := Subsingleton.elim _ _
  rw [Subgaussian.pi_apply]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib fun i _ j _ _ => .inr (ENNReal.natCast_ne_top _)
theorem pi_pure (y : (i : ι) → B i) : Subgaussian.pi (fun i => PMF.pure (y i)) = PMF.pure y := by
  ext z
  rw [Subgaussian.pi_apply]
  by_cases c : z = y
  · simp [c]
  · obtain ⟨i, d⟩ := ne_iff.1 c
    rw [prod_eq_zero (mem_univ i) (by simp [d]), PMF.pure_apply, if_neg c]
theorem mean_push (f : (i : ι) → A i → B i) (h : ∀ i, (unif (A i)).map (f i) = unif (B i)) (I N I' N') (φ : ((i : ι) → B i) → ℝ≥0∞) :
    mean (@unif ((i : ι) → A i) I N) (fun a => φ fun i => f i (a i)) = mean (@unif ((i : ι) → B i) I' N') φ := by
  rw [unif_pi, unif_pi]
  simp only [← h, PMF.map, Subgaussian.pi_bind, comp_def, pi_pure, mean_bind, mean_pure]
/-- Values are read from streams where `P` holds, and are spare values elsewhere. -/
theorem mean_spare (P : ι → Prop) (f : (i : ι) → A i → B i) (h : ∀ i, P i → (unif (A i)).map (f i) = unif (B i)) (I N I' N')
    (φ : ((i : ι) → B i) → ℝ≥0∞) : mean (@unif ((i : ι) → A i) I N) (fun a => mean (@unif ((i : ι) → B i) I' N') fun s =>
      φ fun i => if P i then f i (a i) else s i) = mean (@unif ((i : ι) → B i) I' N') φ := by
  let e : ((i : ι) → A i) × ((i : ι) → B i) ≃ ((i : ι) → A i × B i) :=
    ⟨fun x i => (x.1 i, x.2 i), fun x => (fun i => (x i).1, fun i => (x i).2), fun _ => rfl, fun _ => rfl⟩
  rw [← mean_push (A := fun i => A i × B i) (fun i y => if P i then f i y.1 else y.2) (fun i => ext_mean fun g => ?_) inferInstance
    inferInstance I' N' φ, ← mean_unif_congr e, mean_unif_prod]
  · rfl
  · rw [mean_map, mean_unif_prod]
    by_cases c : P i
    · simp only [if_pos c, mean_const, ← h i c, mean_map]
    · simp only [if_neg c, mean_const]
end Values
/-- A mix of two uniform values is uniform, if mixing both ways is undone by doing it again. -/
theorem mean_mix {β : Type} [Fintype β] [Nonempty β] (mix : β → β → β) (h : ∀ a b, mix (mix a b) (mix b a) = a) (φ : β → ℝ≥0∞) :
    mean (unif β) (fun b => mean (unif β) fun a => φ (mix a b)) = mean (unif β) φ := by
  let e : β × β ≃ β × β := Involutive.toPerm (fun x => (mix x.1 x.2, mix x.2 x.1)) fun x => Prod.ext (h ..) (h ..)
  rw [mean_comm]
  calc _ = mean (unif (β × β)) fun x => φ (e x).1 := (mean_unif_prod fun x => φ (e x).1).symm
    _ = mean (unif (β × β)) fun x => φ x.1 := mean_unif_equiv e fun x => φ x.1
    _ = _ := by simp only [mean_unif_prod, mean_const]
end ExactSeeds.SlotBatch.Joined.Proof.Transfer.Tools
