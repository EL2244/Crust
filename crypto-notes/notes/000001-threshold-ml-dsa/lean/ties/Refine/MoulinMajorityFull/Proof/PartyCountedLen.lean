import Refine.MoulinMajorityFull.Proof.PartyCounted
import Refine.MoulinMajorityFull.Proof.PartyRefLen
open Common
open moulin_majority_full.participant moulin_majority_full.signing
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Classical
namespace CountedLen

theorem dig_length_le {V V' A : Type} {R : V → V' → Prop} {m : alloc.collections.btree.map.BTreeMap (Array U8 64#usize) V A}
    {f : Dig → Option V'} {n : ℕ} (h : Rel.MapIs Rel.digOrder Rel.dig R m f) (hf : FewSome f n) : m.items.length ≤ n := by
  let _ := Rel.digOrder
  obtain ⟨S, hS, hfS⟩ := hf
  have nd : (m.items.map fun x => Rel.dig x.1).Nodup := by
    refine List.Pairwise.map _ (fun a b hab e => ?_) h.rises
    have := Rel.dig_inj e
    exact lt_irrefl _ (this ▸ hab)
  have sub : (m.items.map fun x => Rel.dig x.1).toFinset ⊆ S := by
    intro d hd
    simp only [List.mem_toFinset, List.mem_map] at hd
    obtain ⟨x, hx, rfl⟩ := hd
    have hl := RefRuns.refruns_mem_look h.rises (show (x.1, x.2) ∈ m.items from hx)
    have hh := h.holds x.1
    rw [hl] at hh
    cases e : f (Rel.dig x.1) with
    | none => rw [e] at hh; cases hh
    | some y => exact hfS _ (by rw [e]; rfl)
  have := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup nd, List.length_map] at this
  omega

variable {X : Tables} {DI : DutyQ batch.Ready Signing → runs.Duty → Prop} {runOn : runs.Duty → Rel.Code}
  {p : signer.party.Signer} {s : SignerQ batch.Ready Signing}

theorem signer_messages_len (hp : Rel.SignerIs X DI runOn p s) (hc : s.Counted) : p.messages.items.length ≤ s.calls :=
  dig_length_le hp.messages hc.2.2
theorem waiting_len (hp : Rel.SignerIs X DI runOn p s) (hc : s.Counted) (hb : s.party.Bounded) :
    p.participant.waiting.items.length ≤ s.calls :=
  RefLen.length_le hp.party.waiting fun r hr => ⟨(hb.2.1 r hr).1, (hb.2.1 r hr).2.trans hc.1⟩
theorem phases_len (hp : Rel.SignerIs X DI runOn p s) (hc : s.Counted) (hb : s.party.Bounded) :
    p.participant.signings.items.length ≤ s.calls :=
  RefLen.length_le hp.party.phases fun r hr => ⟨(hb.2.2.1 r hr).1, (hb.2.2.1 r hr).2.trans hc.1⟩
end CountedLen
end Refine.MoulinMajorityFull
