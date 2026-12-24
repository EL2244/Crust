import Refine.MoulinMajorityFull.Proof.JoinBase
import Refine.MoulinMajorityFull.Proof.LocalRulesChain
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {α : Type}

theorem upto_next (X : Tables) : ∀ (p : Prog Query Query.Ans α) (l : Line), l.past = [] → l.stopped = false →
    match next X p l with
    | .done a l' => upto X p l = (.done a, l')
    | .wait m k l' => upto X p l = (.waits m k, { l' with out := some m, stopped := true, left := none })
    | .stop l' => upto X p l = (.stop, l')
    | .spent => (upto X p l).1 = .spent := by
  intro p
  induction p with
  | ret a => intro l _ _; rfl
  | draw p k ih => intro l hp hs; exact ih _ l hp hs
  | ask q k ih =>
    intro l hp hs
    obtain ⟨past, host, made, out, left, stopped⟩ := l
    simp only at hp hs; subst hp hs
    cases q with
    | fn g => exact ih _ _ rfl rfl
    | ora z => exact ih _ _ rfl rfl
    | spent => rfl
    | trade m => rfl
    | leave m => exact ih () _ rfl rfl
    | fresh pu => cases host <;> first | rfl | exact ih _ _ rfl rfl
    | lacks a => cases host <;> first | rfl | exact ih _ _ rfl rfl
    | create a x => cases host <;> first | rfl | exact ih _ _ rfl rfl
    | filled e => cases host <;> first | rfl | exact ih _ _ rfl rfl
    | dec ct => cases host <;> first | rfl | exact ih _ _ rfl rfl

theorem resume_next (X : Tables) (k : Got → Prog Query Query.Ans α) (r : Got) (h : Host) (a : Option (Option Bytes)) :
    match next X (k r) { Line.start [] (some h) with left := a } with
    | .done b l' => resume X k r h a = (.done b, l')
    | .wait m k' l' => resume X k r h a = (.waits m k', { l' with out := some m, stopped := true, left := none })
    | .stop l' => resume X k r h a = (.stop, l')
    | .spent => (resume X k r h a).1 = .spent :=
  upto_next X (k r) _ rfl rfl

theorem begin_next (X : Tables) (p : Prog Query Query.Ans α) (h : Host) :
    match next X p (Line.start [] (some h)) with
    | .done b l' => begin X p h = (.done b, l')
    | .wait m k' l' => begin X p h = (.waits m k', { l' with out := some m, stopped := true, left := none })
    | .stop l' => begin X p h = (.stop, l')
    | .spent => (begin X p h).1 = .spent :=
  upto_next X p _ rfl rfl
end Refine.MoulinMajorityFull
