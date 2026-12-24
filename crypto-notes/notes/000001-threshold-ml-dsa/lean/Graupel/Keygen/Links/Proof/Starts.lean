import Graupel.Keygen.Links.Proof.Plan
import Graupel.Keygen.Links.Proof.Tapes
/-! # The values that are drawn before the run have the laws of the ideal game -/
set_option synthInstance.maxSize 1024
noncomputable section
namespace Graupel.Keygen.Links
open Classical Finset Function Common Common.Threshold Whole Whole.PerGroup
open Common.Channels (win)
open scoped ENNReal
namespace Tapes

/-! ## Parts of uniform values -/
/-- The uniform distribution, with no listing of the type. -/
def even (α : Type) [Finite α] [Nonempty α] : PMF α := @unif α (Fintype.ofFinite α) _
theorem unif_eq (α : Type) {i : Fintype α} {_ : Nonempty α} : unif α = even α := congrArg (@unif α · _) (Subsingleton.elim ..)
section
variable {κ α β γ : Type} [Fintype κ] [Finite α] [Nonempty α] [Finite β] [Nonempty β] [Finite γ] [Nonempty γ]
theorem mean_prod (g : α × β → ℝ≥0∞) : mean (even (α × β)) g = mean (even α) fun a => mean (even β) fun b => g (a, b) := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  simpa only [unif_eq] using mean_unif_prod g
theorem even_indep : even (κ → α) = indep fun _ : κ => even α := @unif_indep κ α _ (Fintype.ofFinite α) _ _ inferInstance
/-- The map f sends a uniform value to a uniform value. -/
def Even (f : α → β) : Prop := ∀ G : β → ℝ≥0∞, mean (even α) (fun a => G (f a)) = mean (even β) G
theorem Even.fst : Even (Prod.fst : α × β → α) := fun G => by simp only [mean_prod, mean_const]
theorem Even.snd : Even (Prod.snd : α × β → β) := fun G => by simp only [mean_prod, mean_const]
theorem Even.comp {f : α → β} {g : β → γ} (hg : Even g) (hf : Even f) : Even fun a => g (f a) := fun G => (hf fun b => G (g b)).trans (hg G)
theorem Even.pi {f : α → β} (h : Even f) : Even fun (y : κ → α) k => f (y k) := fun G => by
  have e : (even α).map f = even β := ext_mean fun φ => (mean_map ..).trans (h φ)
  rw [even_indep (α := β), ← e, mean_indep_map, even_indep]
theorem Even.equiv (e : α ≃ β) : Even e := @mean_unif_congr α β (Fintype.ofFinite α) _ (Fintype.ofFinite β) _ e
theorem Even.both {δ : Type} [Finite δ] [Nonempty δ] {f : α → β} {g : γ → δ} (hf : Even f) (hg : Even g) : Even (Prod.map f g) := fun G => by
  rw [mean_prod, mean_prod, ← hf]
  exact congrArg _ (funext fun a => hg fun d => G (f a, d))
/-- A table whose diagonal comes from a second table is uniform. -/
theorem Even.diagonal [DecidableEq κ] :
    Even fun (y : (κ → α) × (κ → κ → α)) (p : κ × κ) => if p.1 = p.2 then y.1 p.1 else y.2 p.1 p.2 := by
  let swap (y : (κ → α) × (κ → κ → α)) : (κ → α) × (κ → κ → α) := (fun i => y.2 i i, fun i j => if i = j then y.1 i else y.2 i j)
  have twice : Involutive swap := fun y => Prod.ext (funext fun i => if_pos rfl) (funext₂ fun i j => by
    by_cases e : i = j
    · subst e; exact if_pos rfl
    · exact (if_neg e).trans (if_neg e))
  exact (Even.equiv (Equiv.curry κ κ α).symm).comp (Even.snd.comp (Even.equiv twice.toPerm))
end

/-! ## The classes apart -/
local instance : Finite Coins := inferInstance
local instance : Finite Lines := inferInstance
def apart : Early ≃ (Party → Coins) × (Party → Coins) × (Party → Party → Lines) × ((Party → Coins) × (Party → Party → Lines)) ×
    (Party → Party → Lines) where
  toFun v := (fun i => v (.masks i), fun i => v (.errors i), fun i j => v (.stream i j),
    (fun i => v (.coin i), fun i j => v (.stored i j)), fun i j => v (.sealed i j))
  invFun y
    | .masks i => y.1 i | .errors i => y.2.1 i | .stream i j => y.2.2.1 i j | .coin i => y.2.2.2.1.1 i
    | .stored i j => y.2.2.2.1.2 i j | .sealed i j => y.2.2.2.2 i j
  left_inv v := funext fun n => by cases n <;> rfl
  right_inv _ := rfl
theorem mean_draws (G : (Party → Draw) → ℝ≥0∞) : (mean (even (Party → Coins)) fun a => mean (even (Party → Coins)) fun b =>
    G fun i => { masks (a i).1 with e := errors (b i).2.1 }) = mean (indep fun _ => Draw.law) G := by
  have e : Draw.law = (even Coins).bind fun a => (even Coins).map fun b => { masks a.1 with e := errors b.2.1 } := ext_mean fun φ => by
    rw [← mean_draw, mean_bind, unif_eq, unif_eq, ← Even.fst (β := ErrorTape × Digest × Key)]
    exact congrArg _ (funext fun a => ((mean_map ..).trans (Even.fst.comp Even.snd fun w => φ { masks a.1 with e := errors w })).symm)
  rw [e, mean_indep_bind, even_indep]
  simp only [mean_indep_map]
theorem even_points : Even fun (y : Party → Party → Lines) i j => (y i j).2.1 := (Even.fst.comp Even.snd).pi.pi
theorem even_keys : Even fun (y : (Party → Coins) × (Party → Party → Lines)) (p : Party × Party) =>
    if p.1 = p.2 then (y.1 p.1).2.2.2 else (y.2 p.1 p.2).2.2 :=
  Even.diagonal.comp (Even.both (Even.snd.comp (Even.snd.comp Even.snd)).pi (Even.snd.comp Even.snd).pi.pi)
theorem mean_early (G : (Party → Draw) → (Party → Party → Point) → (Party × Party → Key) → (Party → Party → Point) → ℝ≥0∞) :
    mean (even Early) (fun v => G (drawOf v) (fun i j => (v (.stream i j)).2.1) (keyOf v) fun i j => (v (.sealed i j)).2.1) =
      mean (indep fun _ => Draw.law) fun f => mean (even _) fun x => mean (even _) fun K => mean (even _) (G f x K) := by
  rw [← mean_draws]
  refine (Even.equiv apart fun y => G (fun i => { masks (y.1 i).1 with e := errors (y.2.1 i).2.1 }) (fun i j => (y.2.2.1 i j).2.1)
    (fun p => if p.1 = p.2 then (y.2.2.2.1.1 p.1).2.2.2 else (y.2.2.2.1.2 p.1 p.2).2.2) fun i j => (y.2.2.2.2 i j).2.1).trans ?_
  iterate 2 refine (mean_prod _).trans (congrArg _ (funext fun _ => ?_))
  rw [← even_points]
  refine (mean_prod _).trans (congrArg _ (funext fun _ => ?_))
  rw [← even_keys]
  refine (mean_prod _).trans (congrArg _ (funext fun _ => ?_))
  rw [← even_points]
end Tapes

theorem starts : Starts := fun Λ T N C loads E F A => by
  have same : (host T N C loads F).ν = dist := funext fun z => by cases z <;> rfl
  let run (f x K sealed) : Whole.Code Prop := do
    let r ← (Prod.fst <$> (A ()).serve (simulated T N C F) (false, Seat.blank,
      ⟨default, 0, fun _ => none, fun _ => none, fun _ => none, fun _ => none, sealed, fun _ _ => none⟩)).serve ((host T N C loads F).ideal N C)
      (false, ⟨f, x, K, 0, fun _ => 21, fun _ _ => none, 0, 0, 0, none⟩, firstConfig T N C F, [])
    (host T N C loads F).last r.1 r.2.2
  rw [Tapes.unif_eq]
  refine (Tapes.mean_early fun f x K sealed => win (ro dist) (run f x K sealed) fun _ => none).trans ?_
  rw [Whole.forge, Host.chance, Env.ofReal_pr, Env.law_true, same]
  refine Eq.symm ((mean_pure ..).trans ?_)
  refine (mean_bind ..).trans (congrArg _ (funext fun _ => ?_))
  iterate 3 refine (mean_bind ..).trans (congrArg₂ _ (Tapes.unif_eq _) (funext fun _ => ?_))
  rfl
end Graupel.Keygen.Links
