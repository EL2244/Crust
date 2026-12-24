import Common.OracleGames.Statement.Tools
import Common.Prog
import Common.Oracle
/-! # Oracles read through a one-to-one map of points -/
noncomputable section
namespace Common
open Classical Function
variable {Z Z' α : Type} {V : Z → Type} {V' : Z' → Type}

/-- The program with each call sent on through e, and its answer through m. -/
def renamed (e : Z → Z') (m : (z : Z) → V' (e z) → V z) (p : Prog Z V α) : Prog Z' V' α :=
  Prod.fst <$> p.serve (fun z _ => (fun v => (m z v, ())) <$> call (e z)) ()
theorem lazy_renamed {ν : (z : Z) → PMF (V z)} {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z}
    (he : Injective e) (hm : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog Z V α) (T : (z : Z) → Option (V z))
    (T' : (z : Z') → Option (V' z)) (h : ∀ z, T z = (T' (e z)).map (m z)) : lazy ν' (renamed e m p) T' = lazy ν p T := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw p k ih =>
    change (p.bind fun b => lazy ν' (renamed e m (k b)) T') = p.bind fun b => lazy ν (k b) T
    simp only [ih _ T T' h]
  | ask z k ih =>
    change lazy ν' (.ask (e z) fun v => renamed e m (k (m z v))) T' = _
    have hz := h z
    cases h' : T' (e z) with
    | some v =>
      rw [h'] at hz
      simp only [lazy, h', hz, Option.map_some]
      exact ih _ T T' h
    | none =>
      rw [h'] at hz
      simp only [lazy, h', hz, Option.map_none]
      rw [← hm z, PMF.bind_map]
      refine congrArg _ (funext fun v => ih _ _ _ fun y => ?_)
      by_cases hy : y = z
      · subst hy; simp only [update_self, Option.map_some]
      · rw [update_of_ne hy, update_of_ne (he.ne hy), h y]
theorem relabelled : Relabelled := fun _ _ _ _ _ _ _ _ _ p he hm => lazy_renamed he hm p _ _ fun _ => rfl

/-- A control. The claim fails for a map that sends two points to one. -/
def NeedsOneToOne : Prop := ∃ (e : Bool → Unit) (p : Prog Bool (fun _ => Bool) Bool),
  lazy (V := fun _ : Unit => Bool) (fun _ => unif Bool) (renamed e (fun _ v => v) p) (fun _ => none) ≠
    lazy (fun _ => unif Bool) p fun _ => none
theorem needsOneToOne : NeedsOneToOne := by
  refine ⟨fun _ => (), .ask false fun a => .ask true fun b => .ret (a != b), fun h => ?_⟩
  have l : lazy (V := fun _ : Unit => Bool) (fun _ => unif Bool) (renamed (fun _ => ()) (fun _ v => v)
      (.ask false fun a => .ask true fun b => .ret (a != b) : Prog Bool (fun _ => Bool) Bool)) (fun _ => none) =
      .pure false := by
    change lazy _ (.ask () fun a => .ask () fun b => .ret (a != b)) _ = _
    simp [lazy]
  have r : true ∈ (lazy (fun _ => unif Bool) (.ask false fun a => .ask true fun b => .ret (a != b) :
      Prog Bool (fun _ => Bool) Bool) fun _ => none).support := by
    simp [lazy]
  rw [← h, l] at r
  simp at r
end Common
