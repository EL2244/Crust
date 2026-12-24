import Moulin.Proof.Chain.TopBuilt
import MoulinUnaided.Whole.KeyWhole
open Common.Hop Shared.Gauss.Core Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss.Core (calls_map calls_recompute calls_if)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Chain (calls_digest calls_steer spends_any)
attribute [local irreducible] least moved first
variable {G : Setup} {α : Type} {c : Ora → Bool}

theorem calls_hash (y : Bytes) : Law.Calls c (hash y) 1 := calls_one _
theorem calls_after (s : State G) (r j u L y yq k) : Law.Calls c (s.after r j u L y yq k) 2 := by
  cases k with
  | rho => exact calls_add (n := 1) (m := 1) (calls_one _) fun _ => calls_add (m := 0) (calls_one _) fun _ => trivial
  | weights => exact calls_add (n := 1) (m := 1) (calls_one _) fun _ => trivial
  | _ => trivial
theorem calls_step (s : State G) (r j u x) : Law.Calls c (s.step r j u x) 2 := by
  unfold State.step
  dsimp only
  split <;> try trivial
  · exact calls_if (calls_after ..) trivial
  · exact calls_if (calls_add (m := 0) (calls_digest calls_hash ..) fun _ => trivial) trivial
theorem calls_follow (s : State G) (r j u L) : Law.Calls c (s.follow r j u L) 2 := by
  unfold State.follow
  split <;> try trivial
  exact calls_if (calls_add (n := 1) (m := 1) (calls_one _) fun _ => trivial) trivial
theorem calls_turn (s : State G) (u n a x) : Law.Calls c (s.turn u n a x) 1024 := by
  unfold State.turn
  dsimp only
  split <;> try trivial
  refine calls_add (n := 8 * (4 * 32)) (m := 0) (calls_each fun b => calls_each fun i => ?_) fun _ => trivial
  cases ‹Tn → Option Ready› (b, i)
  exacts [trivial, Shared.Gauss.Core.calls_map _ (calls_steer calls_hash ..)]
theorem calls_inRun (s : State G) (r) {f : Run G → X (Option (Msg × State G))} {n : ℕ} (h : ∀ u, Law.Calls c (f u) n) :
    Law.Calls c (s.inRun r f) n := by
  refine Shared.Gauss.Core.calls_map _ ?_
  cases s.runs[r]?; exacts [trivial, h _]
theorem calls_inWave (s : State G) (r) {f : Run G → Request G → X (Option (Msg × State G))} {n : ℕ}
    (h : ∀ u a, Law.Calls c (f u a) n) : Law.Calls c (s.inRequest r f) n := by
  unfold State.inRequest
  cases s.requests[r]?; exacts [trivial, calls_inRun s _ fun u => h u _]
theorem calls_answer (x : Call G) (s : State G) : Law.Calls c (answer x s) 1024 := by
  cases x with
  | ora z => exact Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))
  | toss ρ v => exact calls_if (fun _ _ => trivial) trivial
  | look => trivial
  | net r j x => exact calls_inRun s r fun u => Law.calls_mono (calls_step ..) (by omega)
  | relay r j L => exact calls_inRun s r fun u => Law.calls_mono (calls_follow ..) (by omega)
  | turn n x => exact calls_inWave s n fun u a => calls_turn ..
  | unpad n => exact calls_inWave s n fun u a => trivial
  | keygen N => simp only [answer]; split; exacts [fun _ _ _ _ => trivial, trivial]
  | batch P key nb x => simp only [answer]; split; exacts [fun _ _ => ⟨(Bool.toNat_le _).trans (by omega), fun _ _ _ _ _ => trivial⟩, trivial]
  | reshare P key N => simp only [answer]; split; exacts [fun _ _ _ _ _ _ => trivial, trivial]
theorem calls_verdict (New o) (s : State G) : Law.Calls c (verdict New o s) 1024 := by
  cases o with
  | forged no m σ =>
    simp only [verdict]; cases s.stored[no]?
    · trivial
    · refine calls_le (n := 1) (m := 4 + 2) (calls_one _) (fun _ => calls_add (calls_add (n := 3) (m := 1)
        (calls_recompute calls_hash ..) fun ⟨_, _, _⟩ => calls_add (m := 0) (calls_hash _) fun _ => trivial) fun _ =>
          calls_add (m := 0) (calls_digest calls_hash ..) fun _ => trivial) (by omega)
  | found no k => simp only [verdict]; cases s.stored[no]?; exacts [trivial, Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_one _) (by omega))]

variable {e : Moulin.Proof.Box.Call → Bool} {a b : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ a) (hb : ∀ x, ¬ x.isOra → (e x).toNat ≤ b)
include ha in
theorem calls_boxed {p : X α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls e (boxed p) (a * n) :=
  calls_via h fun z => calls_call _ (by simpa using ha z)
include hb in
theorem calls_under (of x d) : Law.Calls e (under of x d) b := Shared.Gauss.Core.calls_map _ (calls_call _ (hb _ nofun))
theorem calls_onTries {β : Type} {x : Tn → Option α} {f : Tn → α → Boxed β} {n : ℕ} (h : ∀ i y, Law.Calls e (f i y) n) :
    Law.Calls e (onAttempts x f) (32 * n) := by
  refine Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_each (n := 4 * n) fun i => calls_each fun j => ?_) (by omega))
  cases x (i, j); exacts [trivial, Shared.Gauss.Core.calls_map _ (h ..)]
include ha hb
theorem calls_moveIn (of no r) : Law.Calls e (moveIn of no r) (b + (b + (b + a * 1))) :=
  calls_add (calls_under hb ..) fun _ => calls_add (calls_under hb ..) fun _ => calls_add (calls_under hb ..) fun _ =>
    calls_add (m := 0) (calls_boxed ha (calls_one _)) fun _ => trivial
theorem calls_judged (ok x) (m : Sim G) : Law.Calls e (Sim.judged ok x m) (a * 1024 + b * 32) := by
  have play (x : Call G) (m : Sim G) : Law.Calls e (m.play x) (a * 1024) := Shared.Gauss.Core.calls_map _ (calls_boxed ha (calls_answer ..))
  have play' (x : Call G) (m : Sim G) := Law.calls_mono (play x m) (Nat.le_add_right _ (b * 32))
  cases x with
  | keygen N =>
    simp only [Sim.judged, Sim.make]; split
    · exact calls_le (calls_call _ (hb _ nofun)) (fun _ => calls_add (calls_moveIn ha hb ..) fun _ =>
        calls_add (calls_under hb ..) fun ⟨_, _⟩ => calls_add (m := 0) (calls_boxed ha (calls_one _)) fun _ _ _ => trivial)
        (by omega)
    · trivial
  | batch P key nb x =>
    simp only [Sim.judged, Sim.batch]; split
    · exact calls_le (calls_each (n := b) fun _ => calls_if (calls_under hb ..) trivial) (fun _ =>
        calls_add (m := 0) (calls_boxed ha (calls_one _)) fun _ _ _ _ _ _ _ => trivial) (by omega)
    · trivial
  | reshare P key N =>
    simp only [Sim.judged, Sim.reshare]; split
    · exact calls_le (m := 0) (calls_moveIn ha hb ..) (fun _ _ _ _ _ => trivial) (by omega)
    · trivial
  | net r j x =>
    refine calls_le (n := 0) ?_ (fun m => play _ m) (by omega)
    unfold Sim.before
    cases m.s.runs[r]?
    · trivial
    · refine calls_if ?_ trivial
      split <;> first | trivial | exact calls_if trivial fun _ _ => trivial
  | turn n x =>
    simp only [Sim.judged]; split
    · refine Shared.Gauss.Core.calls_map _ (Law.calls_mono (calls_onTries (n := b) fun i ⟨_, _⟩ => ?_) (by omega))
      refine calls_if (calls_add (m := 0) (calls_under hb ..) fun z => ?_) (calls_sample _)
      cases z; exacts [calls_sample _, trivial]
    · exact play' ..
  | unpad n =>
    simp only [Sim.judged]; split
    · refine calls_if (calls_le (n := 32 * b) ?_ (fun m => play _ m) (by omega)) trivial
      unfold Sim.aim
      dsimp only
      split
      · exact Shared.Gauss.Core.calls_map _ (calls_onTries fun _ _ => Shared.Gauss.Core.calls_map _ (calls_under hb ..))
      · exact Shared.Gauss.Core.calls_map _ (calls_onTries fun _ _ => Shared.Gauss.Core.calls_map _ (calls_under hb ..))
      · exact Shared.Gauss.Core.calls_map _ (calls_sample _)
      · trivial
    · exact play' ..
  | _ => exact play' ..
omit ha hb
theorem calls_below {e' : Moulin.Proof.Box.Call ⊕ Empty → Bool} {p : Boxed α} {n : ℕ} (h : Law.Calls (fun x => e' (.inl x)) p n) :
    Law.Calls e' (below p) n := Law.calls_mono (calls_via (k := 1) h fun x => calls_call _ (by simp)) (by omega)
def ansSim (_ : Unit) : (x : Call G) → Prog (Moulin.Proof.Box.Call ⊕ Empty) (Two Moulin.Proof.Box.Call.Reply Nothing) x.Reply
  | .ora z => call (Sum.inl (Moulin.Proof.Box.Call.ora z))
  | .look => pure (State.init : State G).look
  | .toss .. | .keygen _ | .batch .. | .reshare .. | .net .. | .relay .. | .turn .. | .unpad _ => pure none
theorem reads_sim : (sim G).Reads Call.isOra Moulin.Proof.Box.Call.isOra (fun _ => ()) ansSim id := by
  refine ⟨fun s x h => ?_, fun t x k h => ?_⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_below rfl le_rfl | cases h
theorem profiles : Profiles := fun G => ⟨⟨_, reads_sim⟩,
  ⟨fun _ => trivial, fun x m _ _ => spends_any (calls_below (calls_judged (a := 1) (b := 0) (fun _ => le_rfl)
    (fun x h => by cases x <;> first | exact (h rfl).elim | exact le_rfl) _ x m)), fun _ _ _ => trivial⟩,
  ⟨fun _ => trivial, fun x m _ _ => spends_any (calls_below (calls_judged (a := 0) (b := 1) (fun _ => le_rfl)
    (fun x _ => Bool.toNat_le _) _ x m)), fun _ _ _ => trivial⟩⟩
end MoulinUnaided.Box
