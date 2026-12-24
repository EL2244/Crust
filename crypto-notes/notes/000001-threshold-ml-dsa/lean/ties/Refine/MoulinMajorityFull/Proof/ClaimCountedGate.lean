import Refine.MoulinMajorityFull.Proof.ClaimFedOn
import Moulin.Proof.Chain.GateInst
import MoulinMajority.Proof.Approvals.JoinPath
import MoulinMajority.Proof.FlowBase
import MoulinMajority.Proof.RealXHost
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MoulinMajority.ByteMove MoulinMajority.Linking MoulinMajority.Approvals MoulinMajority.Approvals.Join
open Common (Layer Game Nothing onBelow)
open Common.Hop (tools)
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} (k : Kit G)

abbrev bareFed (β : Type) := onBytesFed k fun (_ : LayerOutput G β) _ => pure false

section
variable (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool)
abbrev HFed (γ : Type) := Prog (Empty ⊕ (onBytesFed k last).Z) (Two Nothing (onBytesFed k last).V) γ
def gProgFed (s y : Bytes) : HFed k last MoulinMajority.Stream :=
  .ask (.inr (.inr (.inl (.g s y)))) fun z =>
    if h : Tie s y then
      let x := h.2.choose; .ask (.inr (.inl (.inr (.inr (.tie x.1 x.2.1))))) fun g => .ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else .ret z
theorem hostFed_ora (z : Ora) (s : (onBytesFed k last).σ) :
    (onBytesFed k last).host (.ora z) s = (·, s) <$> (.ask (.inr (.inl (.inr (.inr z)))) .ret : HFed k last z.Ans) := rfl
theorem hostFed_fun (f : Fun) (hf : ∀ s y, f ≠ .g s y) (s : (onBytesFed k last).σ) :
    (onBytesFed k last).host (.fn f) s = (·, s) <$> (.ask (.inr (.inr (.inl f))) .ret : HFed k last f.Ans) := by
  cases f with
  | g a b => exact absurd rfl (hf a b)
  | hash y => rfl
  | prf a b y => rfl
theorem hostFed_g (a y : Bytes) (s : (onBytesFed k last).σ) :
    (onBytesFed k last).host (.fn (.g a y)) s = (·, s) <$> gProgFed k last a y := by
  show Prog.ask _ _ = Prog.ask _ _
  congr 1
  funext z
  by_cases h : Tie a y
  · have h' := h
    unfold Tie at h'
    simp only [dif_pos h', dif_pos h]
    rfl
  · have h' := h
    unfold Tie at h'
    simp only [dif_neg h', dif_neg h]
    rfl
theorem onBytesFed_profile : (onBytesFed k last).Profile ByteMove.isOra (fun _ => false) fun _ => 2 := by
  intro x s hx
  cases x with
  | ora z => exact ⟨_, hostFed_ora k last z s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  | fn f =>
    cases f with
    | g a y =>
      refine ⟨_, hostFed_g k last a y s, fun _ => ⟨one_le_two, fun z => ?_⟩⟩
      dsimp only [gProgFed]
      split
      exacts [⟨le_rfl, fun _ => trivial⟩, trivial]
    | hash y => exact ⟨_, hostFed_fun k last _ (by simp) s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
    | prf a b y => exact ⟨_, hostFed_fun k last _ (by simp) s, fun _ => ⟨one_le_two, fun _ => trivial⟩⟩
  | _ => exact absurd hx (by simp [ByteMove.isOra])
end

def out0 : β → D G (Bool × Win) := fun _ => pure (true, .shareModQ 0 0)
abbrev gatedFed (β : Type) := (approvalLayer k (out0 (G := G) (β := β))).comp (bareFed k β)
theorem gatedFed_profile : (gatedFed k β).Profile Approvals.isOra (fun _ => false) fun _ => 2 :=
  (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (gate_profile k _)).2.2 _ _ _ _ _ _ _ (onBytesFed_profile k _)
end Refine.MoulinMajorityFull
