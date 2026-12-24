import Moulin.Proof.Majority.Roster.LinesPartOthers
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Whole.Flat.TwoLine
open Common Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Marking.Spot
open Classical Finset Function Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Proof.Box (X Ora)
open scoped ENNReal
open Moulin.Engine (honest)
open Moulin.Engine (Task Act Move Digest Echo Point)
open MoulinUnaided.Whole.LatticeCommit (Reply ComKeys)
open MoulinUnaided.Whole.CrsLayer (Book Tell Cell2 pledges)
open MoulinUnaided.Whole.Parts (rules)
open Common.Hop (raise)
open Common (Nothing)
open Shared.Gauss.Tool
open Moulin.Engine.Maj.Dig.Lines (val_sim val_up)
variable {G : Setup} {α β : Type} (l : Places) (g : Table G) (nb : ℕ) (last : α → State G → X Bool) (x : Fin 128)

abbrev hostAt (q : Ask G) (s : (line nb last x).σ) := fixed g (raise ((line nb last x).host q s))
abbrev beneath := Hyb.both (hostAt g nb last x) (V := Nothing) fun e : Empty => e.elim
theorem host_ora (z : Ora) (s) : (line nb last x).host (up (.ora z) trivial) s =
    (·, s) <$> .ask (.inr (.inl z)) fun o => .ret (some ((o, none), []), []) := by
  show _ <$> Prog.serve _ (_ <$> Prog.bind (_ <$> Moulin.Engine.After.beside _
    ((ofCoins (Engine.Shared.answer (rules G nb) _ _ (.base _) _)).serve _ _)) _) _ = _
  rw [Parts.Shapes.answer_base]
  simp only [Moulin.Engine.answer]
  erw [if_pos ⟨_, rfl⟩]; rfl
theorem val_read (z) (v : St G) (F) :
    Hop.val (hostAt g nb last x) F (ask l nb last z) (fullAt nb last x v) = F (g z) (fullAt nb last x v) := by
  rcases z with z | p | b
  · refine (val_ask ..).trans ?_
    erw [hostAt, host_ora]
    exact (avg_pure ..).trans (val_ret ..)
  all_goals exact (val_ask ..).trans ((avg_pure ..).trans (val_ret ..))
theorem val_side (p : Prog (Empty ⊕ (flat l nb last false).Z) (Common.Two Nothing (flat l nb last false).V) β) (F) (v : St G) (e) :
    Hop.val (beneath g nb last x) F (p.via fun | .inl e => e.elim | .inr z => (ask l nb last z).via fun q => call (Sum.inl q))
      (fullAt nb last x v, e) = avg (fixed g (raise p)) fun r => F r (fullAt nb last x v, e) := by
  induction p with
  | ret b => exact (val_ret ..).trans (avg_pure b fun r => F r (fullAt nb last x v, e)).symm
  | draw q k ih => exact (val_draw ..).trans ((congrArg _ (funext ih)).trans (avg_bind' ..).symm)
  | ask y k ih =>
    rcases y with e | z; · exact e.elim
    exact (Hyb.val_bind ..).trans ((val_up ..).trans ((val_read ..).trans (ih _)))
variable {x} (ok : G.Ok)
include ok in
theorem val_sides {S : (y : Bool × Ask G) → (flat l nb last false).σ →
      Prog (Ask G ⊕ Empty) (Common.Two (Reply (F := CrsLayer.upper (ProtocolLayer.face G))) Nothing) (Reply y.2 × (flat l nb last false).σ)}
    (own : ∀ q t, S (true, q) t = (·, t) <$> call (Sum.inl q))
    (rest : ∀ q t, S (false, q) t = ((flat l nb last false).host q t).via fun
      | .inl e => e.elim | .inr z => (ask l nb last z).via fun q => call (Sum.inl q))
    (p : Both G β) (h : Only (fun q => q.1 = true → Fine x q.2) p) {F F'}
    (fin : ∀ r t e, F' r t ≤ F (r, full l nb last false (t false)) (fullAt nb last x (t true), e)) (t e) :
    Hop.val (sides l g nb) F' p t ≤ Hop.val (beneath g nb last x) F (p.serve S (full l nb last false (t false))) (fullAt nb last x (t true), e) := by
  induction p generalizing t with
  | ret a => rw [val_ret]; exact (fin a t e).trans (Eq.ge (val_ret ..))
  | draw q k ih => rw [val_draw]; exact (Hyb.avg_mono _ fun b => ih b (h b) t).trans (val_draw ..).ge
  | ask y k ih =>
    rw [val_ask, sides, avg_map']
    refine le_trans ?_ (Hyb.val_bind' ..).ge
    rcases y with ⟨_ | _, q⟩
    · rw [rest, val_side, host_flat, avg_map']
      exact Hyb.avg_mono _ fun r => ih r.1 (h.2 _) (update t false r.2)
    · rw [own, Hyb.val_map]
      refine le_trans ?_ (val_ask ..).ge
      rw [beneath, Hyb.both, avg_map', hostAt, host_line, avg_map', stepAt_eq l g nb ok (h.1 rfl)]
      exact Hyb.avg_mono _ fun r => (ih r.1 (h.2 _) (update t true r.2)).trans (Eq.ge (val_ret ..))
theorem two : Two := fun G α l g nb last name B => by
  refine ⟨?_, fun ok x idle hi => ?_⟩
  · refine (fixed_run g (fun y s => raise ((flat l nb last true).host y s)) (fun a s => raise ((flat l nb last true).last a s)) (B ())
      (full l nb last true .init)).trans ?_
    refine (congrArg (avg · _) (lawWith_embed (h := fun y s => fixed g (raise ((flat l nb last true).host y s))) (full l nb last true)
      (host_flat g l nb last true) ..)).trans ((avg_map' ..).trans ?_)
    exact congrArg _ (funext fun r => last_flat ..)
  · refine le_trans ?_ (fixed_run g (fun y s => raise ((line nb last x).host y s)) (fun a s => raise ((line nb last x).last a s))
      ((apart l nb last idle x name).run B ()) (fullAt nb last x .init)).ge
    refine le_trans ?_ (Hyb.val_aside ..).ge
    refine le_trans ?_ (Hyb.val_bind ..).ge
    refine le_trans ?_ (Eq.ge (val_ret ..))
    refine le_trans ?_ (Hyb.val_bind ..).ge
    refine val_sim (fun s (t : (line nb last x).σ × Tab Nothing) (u : Marks G × (Bool → St G)) => s = (u.1, full l nb last false (u.2 false)) ∧ t.1 = fullAt nb last x (u.2 true))
      (fun y s t u F F' ⟨e, e'⟩ le => ?_) (B ()) (fun a s t u ⟨e, e'⟩ => ?_) (_, _)
      (fullAt nb last x .init, fun _ => none) (⟨[], [], [], [], [], 0⟩, fun _ => .init) ⟨rfl, rfl⟩
    · obtain ⟨t, T⟩ := t
      subst e e'
      rw [both, avg_map']
      refine le_trans ?_ (Hyb.val_map ..).ge
      exact val_sides l g nb last ok (fun _ _ => rfl) (fun _ _ => rfl) _ (only_route l hi y u.1)
        (F' := fun r t => F' (r.1, r.2, t)) (fun r t e => le _ _ _ _ ⟨rfl, rfl⟩) u.2 T
    · subst e
      refine le_trans ?_ (Eq.ge (val_ret ..))
      rw [e', last_line]
end MoulinUnaided.Whole.Marking.Spot
