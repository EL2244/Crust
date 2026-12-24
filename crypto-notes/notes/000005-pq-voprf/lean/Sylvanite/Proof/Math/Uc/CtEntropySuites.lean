import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.CtEntropy
import Sylvanite.Proof.Math.Protocol.Instances
import Sylvanite.Spec.Final.Sylvanite
/-! The prefix of a simulated request is unpredictable, on byte strings and for each suite. -/
open ENNReal
namespace Sylvanite

namespace Final
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes}

/-- Under any key and any oracle, the prefix (`reqId`) of a simulated request is one of the strings `ps`
with small probability. -/
theorem clientSim_prefix (h : C.Spreads) (wcl wpk Good ck tag lens) (ps : List Bytes) :
    ((clientSim (C.codec N wcl wpk) Good).start ck tag lens).Rare
      (fun r => ∃ a ∈ r.2, a.1.take (8 * P.ctWords) ∈ ps)
      (P.blindTries * (ps.length * (2 ^ num(digestBits))⁻¹ + (2 ^ 131)⁻¹)) := by
  classical
  let Y : Finset P.Ct := ps.toFinset.preimage Params.Ct.enc Params.Ct.enc_injective.injOn
  have hY : Y.card ≤ ps.length :=
    (Finset.card_preimage _ _ _).trans_le ((Finset.card_filter_le _ _).trans ps.toFinset_card_le)
  simp only [clientSim]
  split
  · split_ifs
    · exact .of_not (by rintro ⟨_, ⟨⟩, -⟩)
    · refine .mono (.map ((((h.ct N).blind ck _ Y).subst _).subst _) _ ?_) (by gcongr; exacts [le_rfl, hY])
      rintro ⟨n, _ | ⟨req, z⟩⟩ ⟨a, ha, hp⟩
      · cases ha
      · obtain rfl := Option.some.inj ha
        refine ⟨_, rfl, Finset.mem_preimage.2 (List.mem_toFinset.2 ?_)⟩
        exact List.take_left' (Params.Ct.length_enc req.ct) ▸ hp
  · exact .of_not (by rintro ⟨_, ⟨⟩, -⟩)

end Final

namespace Suites

protected theorem _root_.Sylvanite.SuiteId.spreads (s : SuiteId) : s.C.Spreads := by
  refine ⟨s.blindFits.w, ?_, ?_, ?_, ?_⟩ <;> cases s <;> decide +kernel
end Suites
end Sylvanite
