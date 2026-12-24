import Refine.MoulinHelpedSealed.Proof.OnlineFlow
import Refine.MoulinHelpedSealed.Proof.Evals
/-! # The process in an online phase, at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Refine.Helped.Sign
open Refine.MoulinHelpedSealed.Ev (answers sendP tookLate eval_reply eval_after eval_sign)
namespace Online
variable (F : Fixed G V)
theorem runs_bind {β : Type} (p : Steps G α) (f : α → Steps G β) : F.runs (p >>= f) = F.runs (f (F.runs p)) := Hop.eval_bind ..
theorem runs_want (x : Want G) : F.runs (want x) = F.asks x := rfl
/-- The tag from a to b under the key with o. -/
def echoAt (o a b : Party G) (v : Dig) (e : Tagged) : Sessions.Mac := F.point (.keyed (F.store.2.1 o) (.echo a b v e))
def tagsAt (v : Dig) (f : Face G) : Response G → Party G → Sessions.Mac
  | .sent b => if F.i ∈ f.echo then fun j => echoAt F j F.i j v (F.D.wire.said f F.i (b.entry j)) else 0
  | _ => 0
def okAt (v : Dig) (f : Face G) (j : Party G) (e : Vals) (y : Sessions.Mac) : Bool := decide (y = echoAt F j j F.i v (F.D.wire.said f j e))
theorem inner_eq (a : Proc G) (c old new k x) : ∃ κ, F.runs (a.inner F.i F.D F.store.1 c old new k x) =
    let y := Hop.eval (answers F.X.ora κ (fun _ _ => 0) (okAt F old (faceOf a.memory k))) (Sessions.step F.D.level F.i F.store.1 c a.memory k x)
    ((y.1.1, tagsAt F new (faceOf y.2 k) y.1.1), y.2) := by
  refine ⟨fun j => (F.runs (needs F.i F.D a.rid old (faceOf a.memory k) (.stream a.t j true)), F.runs (needs F.i F.D a.rid old (faceOf a.memory k) (.stream a.t j false))), ?_⟩
  unfold Proc.inner
  rw [runs_bind, Fixed.runs, Fixed.runs, Hop.eval_via]
  have e : (fun z => Hop.eval F.asks (needs F.i F.D a.rid old (faceOf a.memory k) z)) = answers F.X.ora (fun j => (F.runs (needs F.i F.D a.rid old (faceOf a.memory k) (.stream a.t j true)),
      F.runs (needs F.i F.D a.rid old (faceOf a.memory k) (.stream a.t j false)))) (fun _ _ => 0) (okAt F old (faceOf a.memory k)) := by
    funext z
    rcases z with z | ⟨t, j, _ | _⟩ | _ | _
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Hop.eval_map ..
  rw [e]
  dsimp only
  generalize Hop.eval _ (Sessions.step _ _ _ _ _ _ _) = y
  rcases y with ⟨⟨_ | b | _ | _, _⟩, m⟩
  · rfl
  · dsimp only [tagsAt]; split_ifs
    · rw [Hop.eval_bind, Hop.eval_each]; rfl
    · rfl
  · rfl
  · rfl
theorem digest_eq (X : Tables) (pk m) : Hop.eval X.ora (digest MoulinHelped.hash pk m) = Refine.Moulin.Fips.muOf X.core.H pk m := by
  rw [X.core_H_fun]; rfl
theorem picks_eq (X : Tables) (r A mu wt) : Hop.eval X.ora (Sessions.answered (.offsets r A mu wt)) = pickAt X r A mu wt := by
  rw [Sessions.answered, Hop.eval_map, Hop.eval_each]
  funext τ
  rw [pickAt, X.core_H_fun]
  split
  · dsimp only
    cases wt τ with
    | none => rfl
    | some w => simp only [Option.elim, pickOffset, Hop.eval_bind, Hop.eval_each, Hop.eval_map, Hop.eval_pure]; rfl
  · rfl
variable {X : Tables} {pub H0 keep p ts mu wt s H r k}
/-- The steps read the entries alone, and the game answers their call as the code does. -/
theorem asked_shut (h : Holds (G := G) X .live pub H0 keep p ts mu wt s H r k) (r₁ r₂ l) :
    Hop.eval X.ora (Sessions.asked (shut (k r₁ l))) = shut (answered X (k r₂ l)) := by
  cases h with
  | one => rfl
  | two => unfold after2; cases fit G.point H0.l.task.parties H0.l.task.f l <;> rfl
  | three =>
    unfold after3
    cases fit G.point H0.l.task.parties H0.l.task.f l with
    | none => rfl
    | some a =>
      show Hop.eval X.ora (Sessions.answered (.offsets H0.l.task.row p.A mu (digitsOf H0.l.task p ts a)) >>= fun y =>
        Sessions.asked (shut (fourth H0.l.task H0.l.party p ts y))) = shut (fourth _ _ _ _ _)
      rw [Hop.eval_bind, picks_eq]
      unfold fourth; split <;> rfl
  | four => unfold after4; cases fit G.point H0.l.task.parties H0.l.task.f l <;> rfl
  | five =>
    unfold after5
    cases fit G.point H0.l.task.parties H0.l.task.f l with
    | none => rfl
    | some a => simp only [Option.elim]; split <;> rfl
end Online
end Refine.MoulinHelpedSealed
