import Refine.MoulinMajorityFull.Proof.CheckParty
import Refine.MoulinMajorityFull.Proof.KeyRunOnSquares
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Classical Shared.Games
variable {G : Setup}

theorem left_of_dealt {ρ : ℕ} {i : Party G} {o : PartyState G} {pts0 pts : dealt.Points} {c : program.Program}
    (hsm : SizesMade dealt.Sizes.KEY pts0 c pts) (hD : Key.DealtAt (Task.keygen ρ) i o pts0) :
    Check.Left (Task.keygen ρ : MoulinMajority.Task G).plan (Task.keygen ρ) i o pts := by
  have hcT : (Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) true =
      ((Task.keygen ρ : MoulinMajority.Task G).plan.kept + 8, (Task.keygen ρ : MoulinMajority.Task G).plan.keptModQ + 16) := rfl
  have hcF : (Task.keygen ρ : MoulinMajority.Task G).plan.count (Task.keygen ρ : MoulinMajority.Task G) false =
      ((Task.keygen ρ : MoulinMajority.Task G).plan.signs + (Task.keygen ρ : MoulinMajority.Task G).plan.masks + 32 + 16 * (Task.keygen ρ : MoulinMajority.Task G).plan.k1 +
        16 * (Task.keygen ρ : MoulinMajority.Task G).plan.k2, 16) := rfl
  have hd0 : sizesDealt dealt.Sizes.KEY false = (Task.keygen ρ : MoulinMajority.Task G).plan.signs + (Task.keygen ρ : MoulinMajority.Task G).plan.masks := by
    rw [Key.key_dealt]; rfl
  obtain ⟨hk, hq, hpl⟩ := hD
  rw [hcT] at hk hq
  by_cases hp : (pts0.plain : alloc.vec.Vec field.Fp).val = []
  · obtain ⟨-, rfl⟩ := hsm.1 hp
    refine ⟨hk, hq, ?_⟩
    split_ifs at hpl ⊢ with hi
    · exfalso
      have := hpl.1.1
      rw [hp, hcF] at this
      simp at this
    · exact hpl
  · obtain ⟨-, hdrop, hpq, hke, hkq⟩ := hsm.2 hp
    refine ⟨by rw [hke]; exact hk, by rw [hkq]; exact hq, ?_⟩
    split_ifs at hpl ⊢ with hi
    · obtain ⟨⟨hl, hv⟩, hql⟩ := hpl
      rw [hcF] at hl hql
      refine ⟨⟨?_, fun k hk' => ?_⟩, ?_⟩
      · rw [hdrop, List.length_drop, hl, hd0]; omega
      · have hk2 : sizesDealt dealt.Sizes.KEY false + k < (pts0.plain : alloc.vec.Vec field.Fp).val.length := by
          rw [hdrop, List.length_drop] at hk'; omega
        have e : (pts.plain : alloc.vec.Vec field.Fp).val[k] = (pts0.plain : alloc.vec.Vec field.Fp).val[sizesDealt dealt.Sizes.KEY false + k] := by
          simp only [hdrop, List.getElem_drop]
        rw [e]
        have := hv _ hk2
        convert this using 1
        simp only [Check.own, hd0]
      · rw [hpq]; exact hql
    · exact absurd hpl hp

end Refine.MoulinMajorityFull
