import Graupel.Adaptive.Whole.Proof.MirrorCellsQuiet
import Graupel.Adaptive.Whole.Proof.MirrorReal
import Graupel.Resets.Proof.MirrorPlan
/-! # Graupel under copies: both sides of the simulation draw nothing after the dealer -/
noncomputable section
namespace Graupel.Resets
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law noDraw_ite noDraw_elim noDraw_digest noDraw_streams noDraw_steer noDraw_nonce
  noDraw_value noDraw_lock noDraw_response)
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator}

namespace Wide
/-- No part of the code draws. -/
structure Code.Quiet (c : Code R E σ) : Prop where
  (up : ∀ z, NoDraw (c.up z)) (commit : ∀ st o s, NoDraw (c.commit st o s)) (coin : ∀ m t L p s, NoDraw (c.coin m t L p s))
  (gate : ∀ d i k a s, NoDraw (c.gate d i k a s)) (lot : ∀ h x d s, NoDraw (c.lot h x d s)) (fix : ∀ h u s, NoDraw (c.fix h u s))
  (bare : ∀ h x d s, NoDraw (c.bare h x d s)) («unseal» : ∀ h u s, NoDraw (c.unseal h u s))
  (test : ∀ st d o s, NoDraw (c.test st d o s)) (settle : ∀ m W a s, NoDraw (c.settle m W a s))
  (free : ∀ d j a o s, NoDraw (c.free d j a o s)) (emit : ∀ j t W s, NoDraw (c.emit j t W s))
  (tell : ∀ m y s, NoDraw (c.tell m y s)) (close : ∀ m y v l s, NoDraw (c.close m y v l s))
section
variable {c : Code R E σ} (h : c.Quiet) (P : Setting E)
include h
theorem Code.Quiet.tests (stem L o) : ∀ l s, NoDraw (c.tests stem L o l s)
  | [], _ => trivial
  | _ :: l, _ => noDraw_bind (h.test ..) fun _ => noDraw_map _ (Code.Quiet.tests stem L o l _)
theorem Code.Quiet.oracle (m s) (z : Oracle) : NoDraw (c.oracle m s z) := by
  cases z <;> first | exact noDraw_map _ (h.up _) | exact noDraw_map _ (h.commit ..) | exact h.coin .. | exact noDraw_map _ (h.gate ..)
theorem Code.Quiet.serve (x : Call E) (s : Memory E × σ) : NoDraw (c.serve P x s) := by
  obtain ⟨m, s⟩ := s
  cases x with
  | ora z => exact noDraw_map _ (h.oracle m s z)
  | coin x =>
    simp only [Code.serve]; refine noDraw_ite ?_ trivial; split
    exacts [trivial, noDraw_ite trivial (noDraw_map _ (h.lot ..)), trivial]
  | reveal x L =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_ite trivial (noDraw_ite trivial (noDraw_ite trivial
        (noDraw_bind (h.tests ..) fun _ => noDraw_bind (h.bare ..) fun _ => trivial)))) trivial
    · trivial
  | toss x L o =>
    simp only [Code.serve]; split
    · exact noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (h.coin ..) fun _ =>
        noDraw_bind (noDraw_streams h.up ..) fun _ => trivial) trivial
    · trivial
  | fix j B a => simp only [Code.serve]; split; exacts [trivial, noDraw_map _ (h.fix ..), trivial]
  | ask j B x I msg => exact noDraw_ite (noDraw_map _ (noDraw_digest h.up ..)) trivial
  | settle W a => exact noDraw_ite (noDraw_ite (noDraw_map _ (h.settle ..)) trivial) trivial
  | «unseal» j W a =>
    simp only [Code.serve]; split
    · exact noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial) fun _ => noDraw_map _ (h.free ..)) trivial
    · trivial
  | emit j W =>
    simp only [Code.serve]; split
    exacts [trivial, noDraw_ite (noDraw_map _ (noDraw_ite (h.emit ..) (noDraw_map _
      (noDraw_each fun _ => noDraw_ite (noDraw_map _ (h.gate ..)) trivial)))) trivial, trivial]
  | steer z =>
    simp only [Code.serve]; split
    exacts [trivial, noDraw_ite (noDraw_bind (h.tests ..) fun _ => noDraw_ite (noDraw_bind (noDraw_elim (h.unseal ..) fun _ => trivial)
      fun _ => noDraw_ite (noDraw_map _ (noDraw_steer h.up ..)) trivial) trivial) trivial, trivial]
  | tell z => simp only [Code.serve]; split; exacts [trivial, noDraw_ite trivial (noDraw_map _ (h.tell ..)), trivial]
  | close z v =>
    simp only [Code.serve]; split
    exacts [trivial, noDraw_ite (noDraw_ite trivial (noDraw_map _ (h.close ..))) trivial, trivial]
end
theorem quiet_plain (P : Setting E) (κ : Dealt) : (plain P κ).Quiet := by
  have tb (z : Table') : NoDraw (table (R := Shifted.Call.Reply) z) := noDraw_call _
  have rd (z : Place) : NoDraw (read (R := Shifted.Call.Reply) z) := tb _
  have up (z : Top) : NoDraw (table (R := Shifted.Call.Reply) (.top z)) := tb _
  have pad (x j) : NoDraw (padOf (R := Shifted.Call.Reply) P x j) :=
    noDraw_map _ (noDraw_map _ (noDraw_each fun _ => noDraw_ite (tb _) trivial))
  exact {
    up := fun _ => tb _, commit := fun _ _ _ => tb _, coin := fun _ _ _ _ _ => noDraw_map _ (tb _), gate := fun _ _ _ _ _ => noDraw_call _
    lot := fun _ _ _ _ => noDraw_bind (rd _) fun _ => noDraw_map _ (tb _)
    fix := fun _ _ _ => noDraw_bind (noDraw_bind (noDraw_nonce _ rd _ _) fun _ => noDraw_map _ (pad ..)) fun _ =>
      noDraw_bind (rd _) fun _ => noDraw_bind (tb _) fun _ => trivial
    bare := fun _ _ _ _ => noDraw_map _ (rd _), «unseal» := fun _ _ _ => noDraw_map _ (rd _), test := fun _ _ _ _ => noDraw_map _ (tb _)
    settle := fun _ _ _ _ => trivial, free := fun _ _ _ _ _ => noDraw_map _ (noDraw_call _)
    emit := fun _ _ _ _ => noDraw_bind (noDraw_each fun _ => noDraw_ite (rd _) trivial) fun _ => noDraw_map _ (noDraw_call _)
    tell := fun _ _ _ => noDraw_map _ (noDraw_bind (noDraw_value _ rd _ _) fun _ => noDraw_map _ (pad ..))
    close := fun _ _ _ _ _ => noDraw_map _ (noDraw_bind (noDraw_response _ rd up _ _ _ _) fun _ => noDraw_bind (pad ..) fun _ =>
      noDraw_bind (noDraw_lock _ rd up _ _ _ _) fun _ => noDraw_bind (pad ..) fun _ => trivial) }
end Wide

namespace Mirror
open Graupel.Falls.Mirror (noDraw_forM noDraw_step)
variable (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem noDraw_verify {hash : Bytes → Prog Z V Out} (h : ∀ x, NoDraw (hash x)) (k m s) : NoDraw (verify hash k m s) :=
  noDraw_bind (noDraw_bind (noDraw_bind (h _) fun _ => noDraw_bind (h _) fun _ => trivial) fun _ => noDraw_bind (h _) fun _ => trivial)
    fun _ => noDraw_bind (h _) fun _ => trivial
/-- The layer on the gate answers each request, and gives its verdict, with no draw. -/
theorem noDraw_gatedHost (rel x s) : NoDraw ((Wide.gated F T N C rel).host x s) :=
  noDraw_map _ ((Wide.quiet_plain ..).serve _ x _)
theorem noDraw_gatedLast (rel o s) : NoDraw ((Wide.gated F T N C rel).last o s) :=
  noDraw_map _ (noDraw_elim trivial fun _ => noDraw_bind (noDraw_verify (fun _ => noDraw_call _) ..) fun _ =>
    noDraw_bind (noDraw_digest (by exact fun _ _ => trivial) _ _) fun _ => trivial)
theorem noDraw_answer {value : Gate.Edge → Prog Z V Key} {mask : Shifted.Point → Prog Z V Opener} (hv : ∀ e, NoDraw (value e))
    (hm : ∀ z, NoDraw (mask z)) : ∀ x, NoDraw (Shifted.answer value mask x)
  | .ask .. => hm _
  | .send .. => noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hv _)) trivial) fun _ =>
      noDraw_bind (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hv _)) trivial) fun _ =>
        noDraw_map _ (noDraw_each fun _ => noDraw_ite (noDraw_map _ (hm _)) trivial)
  | .free .. => trivial
theorem noDraw_thin (P : Falls.Wide.Setting E) (q : Thin E) (r x) : NoDraw (thin P q r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Lower E α} (h : NoDraw a) (h' : NoDraw b) : NoDraw (ite c a b) := by
    split_ifs <;> assumption
  have ask (y) : NoDraw (wide (E := E) y) := noDraw_call _
  have all {β γ : Type} {L : ByAttempt β} {f : Attempt → β → Lower E (Option γ)} (h : ∀ a v, NoDraw (f a v)) : NoDraw (along L f) :=
    noDraw_each fun a => by cases L a; exacts [trivial, h a _]
  have elim {β γ : Type} {o : Option β} {a : Lower E γ} {f : β → Lower E γ} (h : NoDraw a) (h' : ∀ b, NoDraw (f b)) : NoDraw (o.elim a f) := by
    cases o; exacts [h, h' _]
  have tidy (W : Wide.Content E) : NoDraw (tidy W) :=
    noDraw_bind (noDraw_forM (fun _ => ask _) _) fun _ => noDraw_forM (fun _ => noDraw_forM (fun _ => ask _) _) _
  unfold thin
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine elim ?_ fun _ => ?_
    | with_reducible exact tidy _
    | with_reducible refine noDraw_bind ?_ fun _ => ?_
    | with_reducible refine noDraw_map _ ?_
    | with_reducible refine all fun _ _ => ?_
    | with_reducible exact ask _
    | split
    | exact trivial
theorem noDraw_fronting (table : Table) (x l) : NoDraw (fronting F T N C table x l) := by
  cases x with
  | oracle z => exact noDraw_map _ (noDraw_call _)
  | start x => exact noDraw_ite (noDraw_map _ (noDraw_call _)) trivial
  | copy p => trivial
  | feed p r x => simp only [fronting]; split; exacts [noDraw_ite (noDraw_map _ (noDraw_thin ..)) trivial, trivial]
theorem noDraw_noting (p : Secrets) (x : Call E) (n) : NoDraw (noting F C p x n) :=
  noDraw_map _ (by cases x; exacts [noDraw_call _, trivial, noDraw_ite trivial (noDraw_call _)])
/-- The game on random functions answers each move, and gives its verdict, with no draw. -/
theorem noDraw_host (x s) : NoDraw (host F C x s) := by
  refine noDraw_map _ ?_
  cases x with
  | oracle z => exact noDraw_map _ (noDraw_call _)
  | start x =>
    have b (s : State E) : NoDraw (begin s x) := noDraw_ite (fun _ _ _ => trivial) trivial
    exact noDraw_ite trivial (noDraw_map _ (noDraw_serve (b _) (noDraw_noting F C _) _))
  | copy p => trivial
  | feed p r x =>
    simp only [hosting]; split
    · split_ifs with t
      · exact noDraw_map _ (noDraw_serve (noDraw_step _ _ fun _ _ e => by subst e; exact t) (noDraw_noting F C _) _)
      · trivial
    · trivial
theorem noDraw_last (k f s) : NoDraw (last F C k f s) := by
  have mu (pk m) : NoDraw (digest (fun x => ora (.H x)) pk m) := fun _ _ => trivial
  have mus (pk) (l : List Bytes) : NoDraw (l.mapM (digest (fun x => ora (.H x)) pk)) := by
    induction l with
    | nil => trivial
    | cons b l ih => rw [List.mapM_cons]; exact noDraw_bind (mu _ _) fun _ => noDraw_bind ih fun _ => trivial
  exact noDraw_bind (noDraw_map _ (noDraw_bind (noDraw_verify (fun _ => noDraw_call _) ..) fun _ => trivial)) fun _ =>
    noDraw_bind (mu _ _) fun _ => noDraw_bind (mus _ _) fun _ => trivial
end Mirror
end Graupel.Resets
