import GyreHelped.Engine.Statement.Check
import GyreHelped.Engine.Proof.Check.Bounded
/-! # Plans commute with linear maps of held values

A plan read through a map runs on inputs as the plan does. A linear map of held values commutes with each part of the check,
since every held value of the check is linear in the tapes, in the circuit's values and in public values, and products stand
only in the pairs of shows. So it sends the plan of a batch to the plan of the same batch on the mapped values. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

namespace Plan
variable {κ : ℕ} {S S' α α' β β' : Type}
theorem after_map (f : S → S') (g : α → α') (c : Plan κ S α) (e : Input κ) :
    (c.map f g).after e = (c.after e).map f g := by
  cases c <;> cases e <;> simp only [map, after, List.length_map] <;> split <;> rfl
/-- A mapped plan runs as the plan does. -/
theorem run_map (f : S → S') (g : α → α') (c : Plan κ S α) (V : List (Input κ)) :
    (c.map f g).run V = (c.run V).map f g := by
  induction V generalizing c with
  | nil => rfl
  | cons e V ih =>
    show ((c.map f g).after e).run V = ((c.after e).run V).map f g
    rw [after_map, ih]
/-- A map commutes with `bind` when it commutes with the continuation. -/
theorem map_bind (f : S → S') (g : α → α') (g' : β → β') (k : α → Plan κ S β) (k' : α' → Plan κ S' β')
    (hk : ∀ a, (k a).map f g' = k' (g a)) (c : Plan κ S α) : (c.bind k).map f g' = (c.map f g).bind k' := by
  induction c with
  | deal r c k₀ ih => simp only [bind, map, ih]
  | «show» v k₀ ih => simp only [bind, map, ih]
  | echo k₀ ih => simp only [bind, map, ih]
  | take k₀ ih => simp only [bind, map, ih]
  | list v k₀ ih => simp only [bind, map, ih]
  | coin t k₀ ih => simp only [bind, map, ih]
  | sealed v k₀ ih => simp only [bind, map, ih]
  | pass a => simp only [bind, map, hk]
  | stop => simp only [bind, map]
end Plan

/-- The log of a circuit read through a map of held values. -/
def mapLog {κ : ℕ} {S S' : Type} (f : S → S') (log : List (Show S × (Fin κ → Fq))) : List (Show S' × (Fin κ → Fq)) :=
  log.map (Prod.map (Show.map f) id)

variable {S S' α α' β β' : Type} [AddCommGroup S] [Module Fq S] [AddCommGroup S'] [Module Fq S']

/-- A map commutes with a circuit's plan when it commutes with the continuation. -/
theorem Circ.plan_map {κ : ℕ} (f : S → S') (gα : α → α') (gβ : β → β')
    (k : α → List (Show S × (Fin κ → Fq)) → Plan κ S β) (k' : α' → List (Show S' × (Fin κ → Fq)) → Plan κ S' β')
    (hk : ∀ a log, (k a log).map f gβ = k' (gα a) (mapLog f log)) (c : Circ κ S α) (log : List (Show S × (Fin κ → Fq))) :
    (c.plan k log).map f gβ = (c.map f gα).plan k' (mapLog f log) := by
  induction c generalizing log with
  | ret a => simp only [Circ.plan, Circ.map, hk]
  | ask v c ih => simp only [Circ.plan, Circ.map, Plan.map, ih, mapLog, List.map_append, List.zip_map_left]

namespace Ext
/-- A linear map of held values, on each of sixteen coordinates. -/
def lift (f : S →ₗ[Fq] S') : Ext S →ₗ[Fq] Ext S' := f.compLeft (Fin 16)
variable (f : S →ₗ[Fq] S')
@[simp] theorem lift_apply (x : Ext S) (k : Fin 16) : lift f x k = f (x k) := rfl
theorem lift_of (x : S) : lift f (of x) = of (f x) := by
  funext k; simp only [lift_apply, of]; split <;> simp
theorem lift_act (r : Ext Fq) (x : Ext S) : lift f (r.act x) = r.act (lift f x) := by
  funext k; simp only [lift_apply, act, map_sum, map_smul]
theorem lift_scale (r : Ext Fq) (x : S) : lift f (r.scale x) = r.scale (f x) := by
  funext k; simp only [lift_apply, scale, map_smul]
theorem lift_read (τ : ℕ → S) (i : ℕ) : lift f (read τ i) = read (f ∘ τ) i := rfl
theorem ofFn_lift (x : Ext S) : List.ofFn (lift f x) = (List.ofFn x).map f := by
  rw [List.map_ofFn]; rfl
end Ext

variable (f : S →ₗ[Fq] S')
theorem lift_interp (lo n : ℕ) (v : ℕ → Ext S) (r : Ext Fq) :
    Ext.lift f (interp lo n v r) = interp lo n (fun j => Ext.lift f (v j)) r := by
  simp only [interp, map_sum, Ext.lift_act]
theorem lift_chunk (K len : ℕ) (w : ℕ → Ext S) (mask : Ext S) (c p : ℕ) :
    Ext.lift f (chunk K len w mask c p) = chunk K len (fun i => Ext.lift f (w i)) (Ext.lift f mask) c p := by
  simp only [chunk]; split
  · rfl
  · split
    · rfl
    · exact map_zero _
theorem lift_combine (mask : Ext S) (R : ℕ → S) (n : ℕ) (δ : Ext Fq) :
    Ext.lift f (combine mask R n δ) = combine (Ext.lift f mask) (f ∘ R) n δ := by
  simp only [combine, map_add, map_sum, Ext.lift_scale, comp_apply]
theorem map_prodShow (ab : List (Ext S × Ext S)) (l : S) (k : Fin 16) :
    (prodShow ab l k).map f = prodShow (ab.map fun p => (Ext.lift f p.1, Ext.lift f p.2)) (f l) k := by
  simp only [prodShow, Show.map, List.map_flatMap, List.flatMap_map, List.map_map, map_neg, Show.mk.injEq, and_true]
  congr 1; funext p; congr 1; funext i
  simp only [comp_apply, Prod.map, map_smul, Ext.lift_apply]
theorem map_kept {κ : ℕ} (pub : (Fin κ → Fq) →ₗ[Fq] S) (r : S) (o : Fin κ → Fq) :
    f (kept pub r o) = kept (f ∘ₗ pub) (f r) o := by
  simp only [kept, map_add, LinearMap.comp_apply]

variable (g : Geometry) (pub : (Fin g.κ → Fq) →ₗ[Fq] S) (gα : α → α')
theorem coinPlan_map (τ' : ℕ → S) (i : ℕ) (tag : Tag) (k : Ext Fq → Plan g.κ S α) :
    (coinPlan g τ' i tag k).map f gα = coinPlan g (f ∘ τ') i tag fun r => (k r).map f gα := by
  simp only [coinPlan, Plan.map, List.map_map]
  rfl
/-- A linear map commutes with a fold when it commutes with the continuation. -/
theorem fold_map (τ' : ℕ → S) (n K lo : ℕ) (a b : Ext S) (i len : ℕ) (u v : ℕ → Ext S) (z : Ext S)
    (k : ℕ → Ext Fq → (ℕ → Ext S) → (ℕ → Ext S) → Ext S → Plan g.κ S α)
    (k' : ℕ → Ext Fq → (ℕ → Ext S') → (ℕ → Ext S') → Ext S' → Plan g.κ S' α')
    (hk : ∀ i r u v z, (k i r u v z).map f gα =
      k' i r (fun p => Ext.lift f (u p)) (fun p => Ext.lift f (v p)) (Ext.lift f z)) :
    (fold g pub τ' n K lo a b i len u v z k).map f gα =
      fold g (f ∘ₗ pub) (f ∘ τ') n K lo (Ext.lift f a) (Ext.lift f b) i len (fun p => Ext.lift f (u p))
        (fun p => Ext.lift f (v p)) (Ext.lift f z) k' := by
  have hs : ∀ (o : List (Fin g.κ → Fq)) (j : ℕ), Ext.lift f (fun kk : Fin 16 => kept pub (τ' (i + j + kk)) (o.getD (j + kk) 0)) =
      fun kk : Fin 16 => kept (f ∘ₗ pub) ((f ∘ τ') (i + j + kk)) (o.getD (j + kk) 0) := fun o j => by
    funext kk; simp only [Ext.lift_apply, map_kept, comp_apply]
  simp only [fold, Plan.map, coinPlan_map, Plan.show.injEq]
  refine ⟨?_, ?_⟩
  · simp only [List.map_flatMap, List.map_ofFn]
    congr 1; funext c; congr 1; funext kk
    simp only [comp_apply, map_prodShow, List.map_map]
    congr 2; funext p
    simp only [comp_apply, lift_interp, lift_chunk]
  · funext o
    congr 2; funext r
    rw [apply_ite (Plan.map f gα), hk]
    simp only [Plan.map, lift_interp, lift_chunk, apply_ite (Ext.lift f), map_sub, map_sum, hs]
/-- A linear map commutes with the folds when it commutes with what follows the last one. -/
theorem folds_map (τ' : ℕ → S) (last : ℕ → Ext S → Ext S → Ext S → Plan g.κ S α)
    (last' : ℕ → Ext S' → Ext S' → Ext S' → Plan g.κ S' α')
    (hl : ∀ i F G H, (last i F G H).map f gα = last' i (Ext.lift f F) (Ext.lift f G) (Ext.lift f H))
    (fuel n i len : ℕ) (u v : ℕ → Ext S) (z : Ext S) :
    (foldsTo g pub τ' last fuel n i len u v z).map f gα =
      foldsTo g (f ∘ₗ pub) (f ∘ τ') last' fuel n i len (fun p => Ext.lift f (u p)) (fun p => Ext.lift f (v p))
        (Ext.lift f z) := by
  induction fuel generalizing n i len u v z with
  | zero => simp only [foldsTo, Plan.map]
  | succ fuel ih =>
    simp only [foldsTo]
    split
    · rw [fold_map f g pub gα _ _ _ _ _ _ _ _ _ _ _ _
        (fun i' _ u' v' z' => foldsTo g (f ∘ₗ pub) (f ∘ τ') last' fuel (n + 1) i' ((len + 15) / 16) u' v' z')
        (fun _ _ _ _ _ => ih _ _ _ _ _ _), map_zero]
    · rw [fold_map f g pub gα _ _ _ _ _ _ _ _ _ _ _ _ (fun i' _ u' v' z' => last' i' (u' 0) (v' 0) z')
        (fun _ _ _ _ _ => hl _ _ _ _), Ext.lift_read, Ext.lift_read]
theorem lastOpen_map (n : ℕ) (τ τ' : ℕ → S) (i : ℕ) (F G H : Ext S) (k : Plan g.κ S α) :
    (lastOpen g n τ τ' i F G H k).map f gα =
      lastOpen g n (f ∘ τ) (f ∘ τ') i (Ext.lift f F) (Ext.lift f G) (Ext.lift f H) (k.map f gα) := by
  simp only [lastOpen, Plan.map, Plan.echo.injEq, Plan.coin.injEq, true_and]
  funext δ
  congr 1
  · rw [← Ext.lift_read, ← lift_combine]
    simp only [Ext.ofFn_lift, ← List.map_append, List.map_map]
    rfl
  · funext ps
    rw [apply_ite (Plan.map f gα)]
    rfl
theorem lift_getD (l : List (Ext S)) (i : ℕ) : Ext.lift f (l.getD i 0) = (l.map (Ext.lift f)).getD i 0 := by
  rw [← map_zero (Ext.lift f), List.getD_map]
/-- A linear map commutes with the check. -/
theorem check_map (n : ℕ) (τ τ' : ℕ → S) (log : List (Show S × (Fin g.κ → Fq))) (k : Plan g.κ S α) :
    (check g pub n τ τ' log k).map f gα = check g (f ∘ₗ pub) n (f ∘ τ) (f ∘ τ') (mapLog f log) (k.map f gα) := by
  have hp : ((mapLog f log).map (·.1.pairs.length)).sum = (log.map (·.1.pairs.length)).sum := by
    simp only [mapLog, List.map_map]
    congr 2; funext x
    simp [Show.map]
  have hl : (mapLog f log).length = log.length := by simp [mapLog]
  simp only [check_to, checkTo, hp, hl]
  split
  · rfl
  · simp only [Plan.map, coinPlan_map]
    congr 5; funext γ
    rw [folds_map f g pub gα τ' _ (fun i F G H => lastOpen g n (f ∘ τ) (f ∘ τ') i F G H (k.map f gα))
      (fun _ _ _ _ => lastOpen_map f g gα _ _ _ _ _ _ _ _)]
    congr 1
    · funext p
      rw [lift_getD, List.map_flatten]
      congr 2
      refine List.ext_getElem (by simp [mapLog]) fun j h1 h2 => ?_
      simp [mapLog, Show.map, Ext.lift_scale, Function.comp_def]
    · funext p
      rw [lift_getD, List.map_flatten]
      congr 2
      simp [mapLog, Show.map, Ext.lift_of, Function.comp_def]
    · rw [map_list_sum]
      congr 1
      refine List.ext_getElem (by simp [mapLog]) fun j h1 h2 => ?_
      simp [mapLog, Show.map, Ext.lift_scale]
/-- A linear map commutes with a batch. -/
theorem batch_map (n nC : ℕ) (τ τ' : ℕ → S) (c : Circ g.κ S α) :
    (batch g pub n nC τ τ' c).map f gα = batch g (f ∘ₗ pub) n nC (f ∘ τ) (f ∘ τ') (c.map f gα) := by
  simp only [batch]
  split
  · rfl
  · simp only [Plan.map]
    rw [Circ.plan_map f gα gα _ (fun a log => check g (f ∘ₗ pub) n (f ∘ τ) (f ∘ τ') log (.pass a))
      (fun a log => check_map f g pub gα n τ τ' log (.pass a))]
    rfl

theorem Check.natural : Check.Natural := fun g _ _ _ _ _ _ _ _ pub f gα n nC τ τ' c => batch_map f g pub gα n nC τ τ' c
end GyreHelped.Engine
