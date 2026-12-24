import Ml87.Glaze.Game.Proof.Argument.HidesTools
import Ml87.Glaze.Groups.Proof.Honest.PoolLaw
import Ml87.Glaze.Groups.Proof.Runs.Rig
-- A copy of `Ml87.Glaze.Joined.Proof.Runs.Split` for keys on small groups.
/-! # The honest run over the argument: the oracles of the argument apart from the others -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Subgaussian Function Classical JointTest Glaze.Game.Run Matrix
open Finset hiding image pi
open scoped ENNReal
variable {Γ : Setting} {X α β : Type}

section Tables
variable {Z Z' Z'' : Type} {V : Z → Type} {V' : Z' → Type} {V'' : Z'' → Type}
/-- The part of a table at the points `e z`. -/
def pull (e : Z → Z') (φ : ∀ z, V' (e z) → V z) (T : Tab V') : Tab V := fun z => (T (e z)).map (φ z)
variable {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} (inj : Injective e) {φ : ∀ z, V' (e z) → V z} (law : ∀ z, ν z = (ν' (e z)).map (φ z))
  {e' : Z'' → Z'} (apart : ∀ z y, e' y ≠ e z) (φ' : ∀ z, V' (e' z) → V'' z)
include inj law apart
theorem ro_pull (z) (T : Tab V') : (ro ν' (e z) T).map (fun r => (φ z r.1, pull e φ r.2, pull e' φ' r.2)) = (ro ν z (pull e φ T)).map fun r => (r.1, r.2, pull e' φ' T) := by
  cases h : T (e z) with
  | some v => rw [ro_some _ h, ro_some _ (show pull e φ T z = some (φ z v) by rw [pull, h]; rfl), PMF.pure_map, PMF.pure_map]
  | none =>
    rw [ro_none _ h, ro_none _ (show pull e φ T z = none by rw [pull, h]; rfl), law, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun y => ?_) (funext fun y => congrArg (Option.map (φ' y)) (update_of_ne (apart z y) ..))))
    by_cases c : y = z
    · subst c; simp [pull]
    · simp [pull, c, inj.ne c]
theorem law_pull (p : Prog Z V α) (T : Tab V') : (lawWith (ro ν') (p.via fun z => φ z <$> call (e z)) T).map (fun r => (r.1, pull e φ r.2, pull e' φ' r.2)) =
    (lawWith (ro ν) p (pull e φ T)).map fun r => (r.1, r.2, pull e' φ' T) := by
  simp only [lawWith_via, lawWith_map, lawWith_call]
  induction p generalizing T with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask z k ih =>
    have := congrArg (PMF.bind · fun r => (lawWith (ro ν) (k r.1) r.2.1).map fun a => (a.1, a.2, r.2.2)) (ro_pull inj law apart φ' z T)
    simp only [PMF.bind_map] at this
    simp only [lawWith, PMF.map_bind, PMF.bind_map, Function.comp_def, ih]
    exact this
omit inj law apart
theorem lazy_ro (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ..
/-- A bound at all tables in the supports holds under random oracles. -/
theorem lazy_le_add (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} {q : Prog Z V β} {ψ : α → ℝ≥0∞} {ψ' : β → ℝ≥0∞} {ε : ℝ≥0∞}
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → mean (fixed g p) ψ ≤ mean (fixed g q) ψ' + ε) :
    mean (lazy ν p fun _ => none) ψ ≤ mean (lazy ν q fun _ => none) ψ' + ε := by
  let ν' (z : Z) : PMF (ν z).support := (ν z).bindOnSupport fun a ha => .pure ⟨a, ha⟩
  have law (z : Z) : ν z = (ν' (id z)).map Subtype.val := by
    simp only [ν', id, PMF.map, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport, PMF.pure_bindOnSupport, Function.comp,
      PMF.bindOnSupport_pure]
  have : ∀ z, Countable (ν z).support := fun z => (ν z).support_countable.to_subtype
  have e {γ : Type} (p : Prog Z V γ) : lazy ν p (fun _ => none) = _ :=
    (lazy_renamed ν (V' := fun z => (ν z).support) injective_id (fun _ => Subtype.val) law p fun _ => none).symm
  rw [e p, e q, ← mean_add_const]
  refine Game.Argument.lazy_le_of_support _ _ _ _ _ fun g _ => ?_
  simpa only [fixed_renamed, mean_add_const, id] using h _ fun z => (g z).2
end Tables

def into₃ : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ := Sum.map id .inl
def back₃ : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → Hashes₃ Γ (into₃ y) → Hashes₂ Γ y | .inl _, v => v | .inr _, v => v
def last₃ (z : Ora₃ Γ) : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ := .inr (.inr z)
def own₃ (z : Ora₃ Γ) (v : Hashes₃ Γ (last₃ z)) : z.Ans := v
/-- The calls on all oracles: a use runs its code. -/
def down : (y : Asked Γ) → Prog (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ) y.Ans
  | .inl y => back₃ y <$> call (into₃ y)
  | .inr u => u.code.via fun z => own₃ z <$> call (last₃ z)
/-- The calls on the oracles of the pool: a host answers the uses. -/
def rigged (R : Rig Γ X) : (y : Asked Γ) → X → Code₂ Γ (y.Ans × X)
  | .inl y, x => (·, x) <$> call (R := Hashes₂ Γ) y
  | .inr u, x => sample (R u x)
def laws₃ : (y : Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) → PMF (Hashes₃ Γ y)
  | .inl _ => Common.unif Out | .inr (.inl (.inl z)) => z.law | .inr (.inl (.inr z)) => z.law | .inr (.inr z) => z.law
theorem env₃ : (world₃ Γ).env = .random laws₃ :=
  congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
theorem fixed_rigged (g : Table₂ Γ) (R : Rig Γ X) (p : Code₄ Γ α) (x) : fixed g (p.serve (rigged R) x) = lawWith (both g R) p x := by
  rw [fixed_serve]
  refine congrArg (lawWith · p x) (funext₂ ?_)
  rintro (y | u) x
  exacts [(fixed_map ..).trans (PMF.pure_map ..), PMF.bind_pure _]
theorem fixed_down (G : Table₄ Γ) (p : Code₄ Γ α) : fixed G (p.via down) = (lawWith (both G.two (fixedRig G.three)) p ()).map Prod.fst := by
  induction p with
  | ret a => exact (PMF.pure_map Prod.fst (a, ())).symm
  | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih =>
    refine (fixed_bind G (down y) _).trans ?_
    simp only [ih, lawWith, PMF.map_bind]
    rcases y with y | u
    · rw [both, PMF.pure_bind]
      cases y <;> exact PMF.pure_bind ..
    · rw [both, fixedRig, PMF.bind_map, down, fixed_renamed]; rfl
theorem lazy_down (p : Code₄ Γ α) : lazy laws₃ (p.via down) (fun _ => none) = lazy laws₂ (Prod.fst <$> p.serve (rigged lazyRig) fun _ => none) fun _ => none := by
  have inj : Injective (into₃ (Γ := Γ)) := Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩
  have inj' : Injective (last₃ (Γ := Γ)) := Sum.inr_injective.comp Sum.inr_injective
  have apart (y z) : last₃ (Γ := Γ) z ≠ into₃ y := by cases y <;> nofun
  have law (y) : laws₂ y = (laws₃ (Γ := Γ) (into₃ y)).map (back₃ y) := by
    rcases y with _ | _ | _
    exacts [(PMF.map_id (Common.unif Out)).symm, (PMF.map_id (Ora.law _)).symm, (PMF.map_id (Ora₂.law _)).symm]
  have := lawWith_abs (h := fun y T => lawWith (ro laws₃) (down y) T) (h' := under (ro laws₂) (rigged lazyRig)) (fun T => (pull last₃ own₃ T, pull into₃ back₃ T))
    (fun y T => ?_) p fun _ => none
  · rw [lazy_ro, lazy_ro]
    erw [lawWith_via, lawWith_map, lawWith_serve', PMF.map_comp, PMF.map_comp]
    exact ((PMF.map_comp ..).symm.trans (congrArg (PMF.map Prod.fst) this) :)
  rcases y with y | u
  · have := congrArg (PMF.map fun r => (r.1, r.2.2, r.2.1)) (ro_pull inj law apart own₃ y T)
    simp only [PMF.map_comp] at this
    simp only [down, under, rigged, lawWith_map, lawWith_call, PMF.map_comp]
    exact this
  · simp only [under, rigged, lawWith_sample, PMF.map_comp]
    exact law_pull inj' (fun z => (PMF.map_id _).symm) (fun z y => (apart y z).symm) back₃ u.code T

end Glaze.Game.Joined.Run
