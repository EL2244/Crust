-- Counterpart under static corruption: `MoulinMajority.Proof.TopClashAll`.
import Moulin.Proof.Signer.Whole.TopCalls
import MoulinMajority.Adaptive.Static.Proof.Top
import MoulinMajority.Adaptive.Static.Proof.TopCallsHost
import MoulinMajority.Adaptive.Static.Proof.TopClash
import MoulinMajority.Adaptive.Static.Proof.TopClashWorld
open Common.Hop
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common (Gains Sends)
open Common.Hop (Apart)
open Shared.Gauss.Core (calls_map calls_recompute calls_if)
open Moulin.Proof.Chain (calls_digest spends_any)
open Shared.Gauss.Share (leaves_logger calls_lower)
open Common.Hop.Tools (collide_le)
variable {G : Setup} {c : Ora → Bool}

theorem calls_clash (o : Win) (s : State G) : Law.Calls c (clash o s) 1024 := by
  cases o with
  | forged no m σ =>
    simp only [clash]; cases s.stored[no]?
    · trivial
    · refine calls_le (n := 1) (m := 4 + 2) (calls_one _) (fun _ => calls_add (calls_add (n := 3) (m := 1)
        (calls_recompute Up.calls_hash ..) fun ⟨_, _, _⟩ => calls_add (m := 0) (Up.calls_hash _) fun _ => trivial) fun _ =>
          calls_add (m := 0) (calls_digest Up.calls_hash ..) fun _ => trivial) (by omega)
  | key no k => trivial
  | shareModP no x => trivial
  | shareModQ no x => trivial
theorem last_logged (o : Win) (z : GameState G) (L) (h : Logged z.2 L) :
    Leaves (fun r => r.1 → ¬ Apart Up.mark r.2) ((clash o z.2).serve (logger Up.watched) L) := by
  cases o with
  | forged no m σ =>
    simp only [clash]
    cases z.2.stored[no]? with
    | none => exact nofun
    | some x =>
      obtain ⟨j, key, sh⟩ := x
      simp only [Option.elim, Up.serve_bind]
      refine leaves_bind (leaves_logger Up.watched (leaves_true _) L) fun A hA => leaves_bind
        (leaves_logger Up.watched (leaves_true _) A.2) fun ok hok o o' e ap => ?_
      obtain ⟨-, un, met⟩ := of_decide_eq_true e
      simp only [not_forall, not_not] at met
      obtain ⟨y, hy, hk, sg, eq⟩ := met
      obtain ⟨tr, y', len, mem, e'⟩ := h y hy
      have := ap ⟨.h (tr ++ y.2.2.1), y'⟩ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hok.2 (hA.2 mem))))
        ⟨.h (take 64 o ++ m), o'⟩ List.mem_cons_self (e'.symm.trans eq)
      exact un y hy hk sg (List.append_inj (Ora.h.inj this) (len.trans (length_take64 o).symm)).2
  | key no k => exact nofun
  | shareModP no x => exact nofun
  | shareModQ no x => exact nofun
theorem spends_lower {β : Type} {Z : Type} {V : Z → Type} {m : Z → Bool} {P : β → ℕ → Prop} {p : Prog Z V β} {n : ℕ}
    (h : Law.Spends m p n P) : Law.Spends (Sum.elim (fun _ => false) m) (lower p) n P := by
  induction p generalizing n with
  | ret => exact h
  | draw q g ih => exact fun b hb => ih b (h b hb)
  | ask y g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem host_logged (x : Move G) (z : GameState G) (L) (h : Logged z.2 L) :
    Leaves (fun r => Logged r.1.2.2 r.2) ((hostReal G x z).serve (logger Up.watched) L) := by
  have := goodT_answer modeGood_real Task.plan x z.1 z.2 L h
  simp only [hostReal, host, map_eq_pure_bind, Up.serve_bind]
  exact leaves_bind this fun r hr => hr
theorem clash_le (A : Adversary G Win) (v : Gains) (M : ℕ) (hv : v.Bounds Move.isOra A) (hM : Sends Move.isOra A M) :
    (game clash).chance A ≤ v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512) := by
  obtain ⟨I, i0, hI⟩ := host_real_spends (G := G) (c := Up.watched)
  show (Game.on Ora.law (pure ((), GameState.init)) (hostReal G) (fun a z => clash a z.2)).chance A ≤ _
  refine Tools.collide_le Ora.law (pure ((), GameState.init)) (hostReal G) A Up.watched tools Move.isOra (fun a z => clash a z.2)
    Up.mark (fun z L => Logged z.2 L) (fun _ h => nomatch h) ?_ (fun x s L _ h => host_logged x s L h)
    (fun o z L h => last_logged o z L h) v 1 _ _ (by positivity) ?_ hv ?_ ?_
  · intro x s L hx h
    cases x with
    | online y =>
      cases y with
      | ora z => exact fun _ => h
      | _ => cases hx
    | _ => cases hx
  · intro x s hx
    cases x with
    | online y =>
      cases y with
      | ora z => exact ⟨.ask (.inr _) .ret, rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
      | _ => cases hx
    | _ => cases hx
  · intro z z' y a b _
    cases z <;> first | exact Up.take_mass _ | cases a
  · refine (tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 I 1024 ⟨?_, ?_, ?_⟩
    · intro _
      exact i0
    · intro x s _ hs
      exact spends_lower (hI x s hs)
    · intro o s _
      exact calls_lower _ (calls_clash o s.2)
theorem clashes : Clashes := fun _ A v M hv hM => (split A).trans (add_le_add le_rfl (clash_le A v M hv hM))
end MoulinMajority.Adaptive
