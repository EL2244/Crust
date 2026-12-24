import Refine.Serac.Witness.Party
import Refine.Serac.Proof.Party
/-! # A signer of the translated code replies -/
namespace Refine.Serac.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine

/-- **Some party that holds an attempt replies.** In the proof it signs under the row p, the attempt is ready and the entry is Start. -/
theorem signs [serac.Ext] (W : Words64) (p : profile.Profile) (h : Row p) (hf : p.kind = .First) :
    ∃ (P : party.Party) (A : party.Approval) (b : Slice U8), P.share.group.profile = p ∧ FitParty P ∧ Tidy P.share.me.val (memory id P.pool) none ∧
      (memory id P.pool).attempts ≠ [] ∧ party.Party.sign P A b ⦃ r _ => ∃ v, r = .Ok v ∧ v.val ≠ [] ⦄ :=
  replies Proof.starts_holds Proof.signsAll_holds W p h fun _ _ hp => ⟨fun _ _ _ => ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, 0⟩, fun k => by rw [hp, hf] at k; cases k⟩

end Refine.Serac.Witness
