import Graupel.Proof.Resharing.Plan
import Graupel.Proof.Top.OutMu
import Graupel.Proof.UpCountBase
open Common.Hop Graupel.Proof.Hops
/-! # Graupel across resharing: counts of calls in a step -/
noncomputable section
namespace Graupel.Reshare.Out
open Classical Function Common Common.Threshold Graupel.Proof.Hops.Tool
open Common (Tab avg avg_pure lazy_map laws right)
open Common.Hop (play val raise)
open Common (Nothing Layer Game)
open Common (via_call via_sample via_ite via_self)
open Graupel.Proof.Text (via_twice serve_via serve_kept serve_then serve_map map_twice map_done map_then then_map then_assoc pure_then lazy_of_fixed leaves_then leaves_via)
open scoped ENNReal
open Graupel.Out.Mu (calls_serveBy isH calls_step)
open Common (Sends onBelow onSide)
variable {E : Evaluator} {L : Line} {CT EK α : Type} {m : Ask E L CT → Bool} {k : ℕ}

/-- The mark m weighs a test of a tag at most k, and no other call of resharing. -/
structure Light (m : Ask E L CT → Bool) (k : ℕ) : Prop where
  hash : ∀ x, m (.hash x) = false
  weights : ∀ v, m (.oracle (.inr v)) = false
  test : ∀ ref x t, (m (.key (.test ref x t))).toNat ≤ k
  key : ∀ x, ¬ (x matches .test ..) → m (.key x) = false
theorem free_call {x : Ask E L CT} (h : m x = false) : Law.Calls m (call x : Steps E L CT _) 0 := calls_call _ (by simp [h])
theorem calls_whenever {n j : ℕ} {p : Fin n → Prop} {f : Fin n → Steps E L CT α} (h : ∀ i, Law.Calls m (f i) j) :
    Law.Calls m (whenever p f) (n * j) := calls_each fun i => calls_ite (Law.calls_map.2 (h i)) (calls_pure _)
theorem free_whenever {n : ℕ} {p : Fin n → Prop} {f : Fin n → Steps E L CT α} (h : ∀ i, Law.Calls m (f i) 0) :
    Law.Calls m (whenever p f) 0 := calls_whenever h
theorem Light.greet (h : Light m k) (c : Core E L) (r q me) : Law.Calls m (Reshare.greet c r q me) 0 :=
  calls_add (n := 0) (m := 0) (calls_sample _) fun _ => calls_add (n := 0) (m := 0) (free_call (h.hash _)) fun _ =>
    calls_add (n := 0) (m := 0) (free_call (h.key _ nofun)) fun _ =>
      calls_add (n := 0) (m := 0) (free_whenever fun _ => free_call (h.key _ nofun)) fun _ => calls_pure _
theorem Light.advance (h : Light m k) (c : Core E L) (r x) : Law.Calls m (Reshare.advance c r x) (256 * k) := by
  have tags (o : Role L) (P rid name view) : Law.Calls m (o.tags r P rid name view) 0 :=
    free_whenever fun _ => free_call (h.key _ nofun)
  have heard (o : Role L) (P rid name view t) : Law.Calls m (o.heard r P rid name view t) (256 * k) :=
    Law.calls_map.2 (calls_whenever fun _ => calls_call _ (h.test ..))
  have links (caps : Number → Option CT) (me tid) :
      Law.Calls m (each 256 fun j => (caps j).elim (pure ()) fun got => keys (E := E) (.link r me j tid got)) 0 :=
    calls_each (n := 0) fun j => by cases caps j; exacts [calls_pure _, free_call (h.key _ nofun)]
  have up {p : Steps E L CT (Reply CT × Core E L)} (u : Law.Calls m p 0) : Law.Calls m p (256 * k) :=
    Law.calls_mono u (Nat.zero_le _)
  unfold Reshare.advance
  dsimp only
  split
  case h_2 | h_3 | h_5 =>
    repeat' first
      | exact calls_pure _ | exact free_call (h.key _ nofun) | exact free_whenever fun _ => free_call (h.key _ nofun)
      | exact Law.calls_map.2 (tags ..)
      | refine calls_add (m := 0) (heard ..) fun _ => ?_ | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
  all_goals
    refine up ?_
    repeat' first
      | exact calls_pure _ | exact free_call (h.key _ nofun) | exact free_call (h.hash _) | exact free_call (h.weights _)
      | exact free_whenever fun _ => free_call (h.key _ nofun) | exact Law.calls_map.2 (tags ..)
      | exact links ..
      | refine calls_ite ?_ ?_ | refine calls_add (n := 0) (m := 0) ?_ fun _ => ?_
theorem Light.step (h : Light m k) {n : ℕ} (le : 256 * k ≤ n)
    (sign : ∀ s r x, Law.Calls m ((Graupel.step s r x).via signing) n) (c : Core E L) (r)
    (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Law.Calls m (c.step r x) n := by
  unfold Core.step
  dsimp only
  split
  · exact calls_pure _
  · cases c.held; exacts [calls_pure _, Law.calls_map.2 (sign ..)]
  · refine calls_ite ?_ (calls_pure _)
    cases c.role _; exacts [calls_pure _, Law.calls_map.2 (Law.calls_mono (h.greet c r _ _) (Nat.zero_le _))]
  · exact Law.calls_map.2 (Law.calls_mono (h.advance ..) le)
theorem calls_none {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨le_rfl, ih⟩

/-! ## Tests of tags -/
def isTest : Ask E L CT → Bool | .key (.test ..) => true | _ => false
theorem tests_step (c : Core E L) (r) (x : Command (types L EK) ⊕ Input ⊕ Msg CT) : Law.Calls isTest (c.step r x) 256 :=
  Light.step (k := 1) ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => le_rfl, fun x h => by cases x <;> first | rfl | exact (h rfl).elim⟩
    le_rfl (fun s r x => Law.calls_mono (calls_via (k := 0) (calls_none _) fun y => by
      cases y <;> exact calls_call _ le_rfl) (Nat.zero_le _)) c r x
end Graupel.Reshare.Out
namespace Graupel.Reshare
open Classical Common Common.Threshold Graupel.Proof.Hops.Tool Graupel.Reshare.Out
open Common (onBelow)
theorem tests_of {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) (A : Adversary F)
    (fin : Forgery (types L kem.EK) → Players F → Prog Oracles Oracles.Ans Bool) (M : ℕ) (sends : Sends Move.isOracle A M) (x) :
    Law.Calls (·.2 matches .test ..) ((players F C fin).run A x) (256 * (M + 2)) := by
  let o : StoreCall L kem.CT → Bool := fun y => !(y.2 matches .test ..)
  have side {β : Type} (p : Prog Oracles Oracles.Ans β) (n) :
      Law.Calls (onBelow (!o ·)) (p.via fun z => (call (Sum.inr z) : Over L kem.CT _)) n :=
    Law.calls_mono (calls_via (k := 0) (Out.calls_none p) fun _ => calls_call _ le_rfl) (Nat.zero_le _)
  have steps : (players F C fin).Steps Move.isOracle (onBelow (!o ·)) (fun _ => True) 256 := by
    refine Proof.Up.steps_of (fun _ => Law.calls_map.2 (Law.calls_mono (calls_via (k := 0) (Out.calls_none _)
      fun _ => calls_call _ le_rfl) (Nat.zero_le _))) (fun y s hy => ?_) fun _ _ => side ..
    rcases y with z | ⟨i, n, y⟩ | i | ⟨_, y⟩
    · exact (hy rfl).elim
    · refine calls_ite (Law.calls_map.2 (Graupel.Out.Mu.calls_serveBy (fun a u => ?_) (tests_step ..) _)) (calls_pure _)
      rcases a with z | (a | a) | (_ | ⟨_, _, _ | _ | _, _⟩ | _ | _ | _ | _ | _ | _) <;>
        first | exact calls_pure _ | exact Law.calls_map.2 (calls_call _ le_rfl)
    · exact calls_pure _
    · exact y.elim
  have profile : (players F C fin).Profile Move.isOracle o fun _ => 1 := by
    rintro (z | _ | _ | _) s hx <;> try cases hx
    exact ⟨call (Sum.inr z), rfl, fun _ => weigh_side _ le_rfl⟩
  have := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ profile).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ Move.isOracle _ A M sends).1 _ _ steps) x
  simp only [o, Bool.not_not] at this
  exact this
theorem tests : Tests := fun _ _ _ F C moment A _ M sends => tests_of F C A _ M sends
end Graupel.Reshare
