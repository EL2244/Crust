import Quantum.Proof.BuiltTable
import Quantum.Proof.Side
import Common.OracleGames.Proof.Move
import Common.OracleGames.Proof.ReprogramWhole
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Oracles drawn aside: joined, renamed, and drawn whole -/
noncomputable section
namespace Quantum
open Classical Common Function
variable {G Z Z₁ Z' α σ : Type} {RG : G → Type} {V : Z → Type} {V₁ : Z₁ → Type} {V' : Z' → Type}

theorem alike_of_eq {p p' : Prog G RG α} (e : p = p') : Alike p p' := e ▸ .refl p
theorem thru_call (p : Prog G RG α) : thru call p = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
/-- The laws of two families of oracles. -/
def both (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν : (z : Z) → PMF (V z)) : (z : Z₁ ⊕ Z) → PMF (Two V₁ V z)
  | .inl z => ν₁ z | .inr z => ν z
/-- Puts the left family innermost. -/
def toInner : (c : G ⊕ (Z₁ ⊕ Z)) → Prog ((G ⊕ Z) ⊕ Z₁) (Two (Two RG V) V₁) (Two RG (Two V₁ V) c)
  | .inl y => call (R := Two (Two RG V) V₁) (.inl (.inl y))
  | .inr (.inl z) => call (R := Two (Two RG V) V₁) (.inr z)
  | .inr (.inr z) => call (R := Two (Two RG V) V₁) (.inl (.inr z))
/-- Joins two families that lie one inside the other. -/
def toJoint : (c : (G ⊕ Z₁) ⊕ Z) → Prog (G ⊕ (Z₁ ⊕ Z)) (Two RG (Two V₁ V)) (Two (Two RG V₁) V c)
  | .inl (.inl y) => call (R := Two RG (Two V₁ V)) (.inl y)
  | .inl (.inr z) => call (R := Two RG (Two V₁ V)) (.inr (.inl z))
  | .inr z => call (R := Two RG (Two V₁ V)) (.inr (.inr z))
theorem aside_aside (ν : (z : Z) → PMF (V z)) (ν₁ : (z : Z₁) → PMF (V₁ z)) (p : Prog ((G ⊕ Z) ⊕ Z₁) (Two (Two RG V) V₁) α) :
    aside ν (aside ν₁ p) = Prod.fst <$> p.serve (Law.nest (keeps ν₁) (keeps ν)) (fun _ => none, fun _ => none) := by
  simp only [aside, Law.serve_serve, Law.map_eq, Law.bind_assoc, Law.serve_bind]; rfl
theorem join_none : join (V := V₁) (V' := V) (fun _ => none) (fun _ => none) = fun _ => none := by
  funext z; cases z <;> rfl
variable (ν₁ : (z : Z₁) → PMF (V₁ z)) (ν : (z : Z) → PMF (V z))
theorem aside_inner (p : Prog (G ⊕ (Z₁ ⊕ Z)) (Two RG (Two V₁ V)) α) :
    Alike (aside ν (aside ν₁ (thru toInner p))) (aside (both ν₁ ν) p) := by
  rw [aside_aside, serve_thru]
  conv_rhs => rw [← thru_call p]
  refine alike_aside (both ν₁ ν) call (fun u : Tab V₁ × Tab V => join u.1 u.2) (fun c u => ?_) p join_none
  obtain ⟨T₁, T⟩ := u
  rcases c with y | z | z
  · exact .refl _
  · simp only [toInner, call, Prog.serve, Law.nest, keeps, join]
    cases T₁ z with
    | some v => exact .refl _
    | none => exact .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (join_left (i := fun a b => propDecidable (a = b)) T₁ T z v))
  · simp only [toInner, call, Prog.serve, Law.nest, keeps, join, Law.map_eq, Prog.bind]
    cases T z with
    | some v => exact .refl _
    | none => exact .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (join_right (i := fun a b => propDecidable (a = b)) T₁ T z v))
theorem aside_joint (p : Prog ((G ⊕ Z₁) ⊕ Z) (Two (Two RG V₁) V) α) :
    Alike (aside ν₁ (aside ν p)) (aside (both ν₁ ν) (thru toJoint p)) := by
  rw [aside_aside]
  refine alike_aside (both ν₁ ν) toJoint (fun u : Tab V × Tab V₁ => join u.2 u.1) (fun c u => ?_) p join_none
  obtain ⟨T, T₁⟩ := u
  rcases c with (y | z) | z
  · exact .refl _
  · simp only [toJoint, call, Prog.serve, Law.nest, keeps, join, Law.map_eq, Prog.bind]
    cases T₁ z with
    | some v => exact .refl _
    | none => exact .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (join_left (i := fun a b => propDecidable (a = b)) T₁ T z v))
  · simp only [toJoint, call, Prog.serve, Law.nest, keeps, join]
    cases T z with
    | some v => exact .refl _
    | none => exact .draw _ fun v _ => alike_of_eq (congrArg (fun T => Prog.ret (v, T)) (join_right (i := fun a b => propDecidable (a = b)) T₁ T z v))
/-- Reads the oracle at z through the point e z and the map m z. -/
def toNew (e : Z → Z') (m : (z : Z) → V' (e z) → V z) : (c : G ⊕ Z) → Prog (G ⊕ Z') (Two RG V') (Two RG V c)
  | .inl y => call (R := Two RG V') (.inl y)
  | .inr z => m z <$> call (R := Two RG V') (.inr (e z))
theorem aside_new {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} {m : (z : Z) → V' (e z) → V z} (he : Injective e)
    (hm : ∀ z, (ν' (e z)).map (m z) = ν z) (p : Prog (G ⊕ Z) (Two RG V) α) :
    Alike (aside ν' (thru (toNew e m) p)) (aside ν p) := by
  rw [aside, serve_thru]
  refine alike_sim_fst (h' := keeps ν) (fun (T : Tab V') z => (T (e z)).map (m z)) (fun c T => ?_) p fun _ => none
  rcases c with y | z
  · exact .refl _
  · simp only [toNew, call, Prog.serve, keeps, Law.map_eq, Prog.bind]
    cases T (e z) with
    | some v => exact .refl _
    | none =>
      rw [← hm z]
      refine .map _ (m z) fun v _ => ?_
      have : (fun y => (update T (e z) (some v) (e y)).map (m y)) = update (fun y => (T (e y)).map (m y)) z (some (m z v)) := by
        funext y
        by_cases h : y = z
        · subst h; simp
        · rw [update_of_ne h, update_of_ne (he.ne h)]
      exact alike_of_eq (congrArg (fun T => Prog.ret (m z v, T)) this)

/-! ## Tables drawn whole -/
variable [Fintype Z] {i : DecidableEq Z} [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)]
theorem unif_update_pi {γ : Type} (z : Z) (F : ((z : Z) → V z) → PMF γ) :
    ((unif (V z)).bind fun v => (unif ((z : Z) → V z)).bind fun g => F (update g z v)) = (unif ((z : Z) → V z)).bind F := by
  let e : V z × ((z : Z) → V z) ≃ V z × ((z : Z) → V z) :=
    Function.Involutive.toPerm (fun u => (u.2 z, update u.2 z u.1)) fun u => by simp
  rw [← Reprogram.unif_prod fun u : V z × ((z : Z) → V z) => F (update u.2 z u.1)]
  refine (Reprogram.unif_equiv e fun u => F u.2).trans ?_
  rw [Reprogram.unif_prod]; exact PMF.bind_const _ ((unif ((z : Z) → V z)).bind F)
theorem low_whole (h : (x : G) → σ → PMF (RG x × σ)) (p : Prog (G ⊕ Z) (Two RG V) α) (T : (z : Z) → Option (V z)) (s : σ) :
    lawWith h (low (fun z => unif (V z)) p T) s =
      (unif ((z : Z) → V z)).bind fun g => lawWith h (fixSide (cover T g) p) s := by
  induction p generalizing T s with
  | ret a => exact (PMF.bind_const _ _).symm
  | draw q k ih => simp only [low_draw, fixSide, lawWith, ih]; exact PMF.bind_comm _ _ _
  | ask c k ih =>
    rcases c with y | z
    · simp only [low_left, fixSide, lawWith, ih]; exact PMF.bind_comm _ _ _
    · cases e : T z with
      | some v => rw [low_some _ k e, ih]; simp only [fixSide, cover, e, Option.getD_some]
      | none =>
        rw [low_none _ k e, ← unif_update_pi (i := i) z]
        simp only [lawWith, ih, fixSide]
        refine congrArg _ (funext fun v => congrArg _ (funext fun g => ?_))
        have := cover_update e g v
        rw [show update g z v = @update _ _ (fun a b => propDecidable (a = b)) g z v by convert rfl, this]
        congr 3; simp [cover]
/-- Tables drawn whole and uniform at the start give the law of oracles drawn aside. -/
theorem same_whole (p : Prog (G ⊕ Z) (Two RG V) α) :
    Same (.draw (unif ((z : Z) → V z)) fun g => fixSide g p) (aside (fun z => unif (V z)) p) := fun _ h s => by
  rw [aside_eq_low, low_whole (i := i)]; rfl
end Quantum
