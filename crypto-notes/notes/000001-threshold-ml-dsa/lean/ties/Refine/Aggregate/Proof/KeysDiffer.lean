import Aggregate.Circuit.Statement.Fidelity.Instance
import Refine.Aggregate.Proof.Keys
open aggregate_verify.pins.two_layer

/-! # The keys of the twelve systems differ -/

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.Mod.Scheme aggregate_verify Aggregate.Reader Aggregate.Reader.Mod
open Aggregate.Iop.Mod.Fidelity

theorem pinned_bytes : ∀ b ∈ End.bytes, ∃ p ∈ TWO_LAYER.val, byte p.class = Fin.ofNat 256 b := by
  unfold TWO_LAYER
  decide +kernel

theorem first_words : ∀ a ∈ End.bytes, ∀ b ∈ End.bytes,
    (crateKey (Fin.ofNat 256 a) 0).val = (crateKey (Fin.ofNat 256 b) 0).val → a = b := by
  unfold crateKey TWO_LAYER
  decide +kernel

theorem keys_differ (F₀ : Fixed Nw) (h : ∀ p ∈ TWO_LAYER.val, wds p.pin.key.val = List.ofFn (F₀.key (byte p.class))) :
    Set.InjOn (End.names F₀) {b | b ∈ End.bytes} := fun a ha b hb e => by
  have key (c : ℕ) (hc : c ∈ End.bytes) : F₀.key (Fin.ofNat 256 c) = crateKey (Fin.ofNat 256 c) := by
    obtain ⟨p, hp, e⟩ := pinned_bytes c hc
    exact e ▸ List.ofFn_injective ((h p hp).symm.trans (crateKey_ok p hp))
  refine first_words a ha b hb ?_
  rw [← key a ha, ← key b hb]
  exact Fields.word_injOn (Fin.isLt _) (Fin.isLt _) (congrFun e 0)

end Refine.Aggregate
