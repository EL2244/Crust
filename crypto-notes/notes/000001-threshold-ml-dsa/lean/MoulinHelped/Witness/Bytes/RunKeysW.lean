import MoulinHelped.Witness.Bytes.RunPairsKey
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.ByteMove.Wit
open MoulinHelped.ByteMove.Run (Tri kit)
open MoulinHelped.Approvals (Path)
variable {h : Bytes → Dig}

def KInv (w : Wires Tri) (m : ByteMove.Run.Below) : Prop :=
  (∀ e ∈ m.2.1.pairs, e = prE) ∧ (∀ l ∈ w.links, ∀ j, l.keys j < m.2.1.pairs.length ∨ l.keys j = 0) ∧
  ∀ x ∈ w.stored, ∀ j, x.2.2.2 j < m.2.1.pairs.length ∨ x.2.2.2 j = 0

theorem kinv_grow {w : Wires Tri} {m m' : ByteMove.Run.Below} (hk : KInv w m) (gr : PrGrow kit m.2 m'.2) : KInv w m' := by
  obtain ⟨h1, h2, h3⟩ := hk
  have le := pk_len gr
  refine ⟨pr_grow_all kit gr h1, fun l hl j => ?_, fun x hx j => ?_⟩
  · rcases h2 l hl j with a | a
    exacts [.inl (lt_of_lt_of_le a le), .inr a]
  · rcases h3 x hx j with a | a
    exacts [.inl (lt_of_lt_of_le a le), .inr a]

end MoulinHelped.OnBytes.Witness
