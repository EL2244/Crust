import MoulinHelped.Proof.Fast.CallFlowShort
import MoulinHelped.Proof.Fast.CallLateOnward
import MoulinHelped.Proof.Fast.CallLateTake
open MoulinHelped.Fast
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Help.CallWire
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {β : Type}

variable (go : Oracles) in
def Staged : ℕ → PostCommit G β → Prop
  | i, .ask x k => Staged i (k (x.at go))
  | i, .send s k => (¬ (s.step matches .release _) → i < 3) ∧ ∀ r, Staged (i + 1) (k r 0)
  | _, _ => True
theorem staged_short (go : Oracles) (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (msg : Bytes) :
    Staged go 0 (fastSigning t i p ts msg) := by
  refine ⟨fun _ => by omega, fun r => ?_⟩
  simp only [CallFlow.done_bind', st_require_bind]
  show Staged go 1 (PartySteps.ask _ _)
  refine (?_ : Staged go 1 _)
  simp only [Staged, CallFlow.done_bind']
  split_ifs
  · refine ⟨fun _ => by omega, fun r => ?_⟩
    refine ⟨fun _ => by omega, fun r => ?_⟩
    refine ⟨fun h => absurd rfl h, fun r => trivial⟩
  · trivial
theorem gather_t {l l' : Link G} (h : l.task = l'.task) (v : View G) (opens : Bool) (x : Party G → ByteMove G) :
    gather l v opens x = gather l' v opens x := by
  simp only [gather, h]
theorem brief_fly (S : List (Party G)) (s : Outgoing G OutputShares) (f : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G β) (l : Link G) (v : View G)
    (x : Party G → ByteMove G) (new : Bool) (c : Party G → ℕ) : fastSession S (.send s f) l v x new c =
    gather (CallWire.keepersL (liveOf l s)) v new x >>= fun wa =>
      if (sortMessages (CallWire.keepersL (liveOf l s)) wa.1 (fun j d => (parts (liveOf l s) j d).isSome) S).Nonempty then
        pure (some (sortMessages (CallWire.keepersL (liveOf l s)) wa.1 (fun j d => (parts (liveOf l s) j d).isSome) S))
      else if s.step matches .release _ then pure none else
      askCorrupt {} >>= fun a => taking (liveOf l s) { common := CallWire.replySums (liveOf l s) a.sum } >>= fun t3 =>
        fastSession S (f t3.2.1 0) t3.1 { common := CallWire.replySums (liveOf l s) a.sum }
          (fun j => .reply ((if new then wa.2 else c) j) (CallWire.replySums (liveOf l s) a.sum) []) false
          (if new then wa.2 else c) := by
  rw [fastSession]; rfl
end MoulinHelped.ByteBlame.Road.Help.CallWire
