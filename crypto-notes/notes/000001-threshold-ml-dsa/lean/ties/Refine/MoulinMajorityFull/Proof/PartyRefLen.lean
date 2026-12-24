import Refine.MoulinMajorityFull.Proof.PartyBounds
import Refine.MoulinMajorityFull.Proof.PartyRefRunsDrop
open moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace RefLen

theorem length_le {V V' A : Type} {R : V → V' → Prop} {m : alloc.collections.btree.map.BTreeMap participant.Run V A}
    {f : ℕ → Option V'} {n : ℕ} (h : Rel.MapIs Rel.runOrder Rel.num R m f) (hf : ∀ r, (f r).isSome → 1 ≤ r ∧ r ≤ n) :
    m.items.length ≤ n := by
  let _ := Rel.runOrder
  have nd : (m.items.map fun x => Rel.num x.1).Nodup := by
    refine List.Pairwise.map _ (fun a b hab => ?_) h.rises
    exact ne_of_lt (show Rel.num a.1 < Rel.num b.1 from hab)
  have sub : (m.items.map fun x => Rel.num x.1).toFinset ⊆ Finset.Icc 1 n := by
    intro r hr
    simp only [List.mem_toFinset, List.mem_map] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    have hl := RefRuns.refruns_mem_look h.rises (show (x.1, x.2) ∈ m.items from hx)
    have hh := h.holds x.1
    rw [hl] at hh
    cases e : f (Rel.num x.1) with
    | none => rw [e] at hh; cases hh
    | some y => have := hf (Rel.num x.1) (by rw [e]; rfl); simpa [Finset.mem_Icc] using this
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map, Nat.card_Icc] at this
  omega

theorem usize_max (hw : System.Platform.numBits = 64) : Usize.max = 2 ^ 64 - 1 := by
  simp [Usize.max, UScalarTy.numBits, Usize.numBits, hw]

theorem waiting_len (hw : System.Platform.numBits = 64) {X : Tables} {DI : DutyQ batch.Ready Signing → runs.Duty → Prop}
    {runOn : runs.Duty → Rel.Code} {p : Participant} {q : PartyQ (DutyQ batch.Ready Signing) batch.Ready ApprovalsQ}
    (hp : Rel.PartyIs X DI runOn p q) (hb : q.Bounded) : p.waiting.items.length ≤ Usize.max := by
  have := length_le hp.waiting fun r hr => hb.2.1 r hr
  rw [usize_max hw]; have := hb.1; omega
end RefLen
end Refine.MoulinMajorityFull
