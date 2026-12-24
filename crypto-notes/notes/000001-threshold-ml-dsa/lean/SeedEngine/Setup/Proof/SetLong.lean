import SeedEngine.Setup.Proof.SetCalls
import SeedEngine.Keyed.Proof.Parts
/-! Long streams under hidden seeds, for a function that reads the name of the set-up. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Classical Common
open _root_.SeedEngine.Setup.Setting
open SeedEngine.Setting (hiddenKeys)
open Keyed.Proof

theorem Sets.sum_sets {E : SeedEngine.Setting} [E.Chosen] (C : Finset E.Sets) (f : E.Sets → ℝ) :
    ∑ a ∈ hiddenSets C, Sum.elim f (fun _ => 0) a = ∑ U ∈ C, f U := by
  rw [← sum_seeds]
  refine sum_subset sdiff_subset fun a ha hn => ?_
  obtain ⟨-, b, rfl⟩ := mem_filter.1 (by_contra fun k => hn (mem_sdiff.2 ⟨ha, k⟩) : a ∈ honestPairs E)
  rfl

theorem setLong : SetLong := by
  intro E _ X K P T π Y₀ _ _ F₀ gen long c h₁ h₂ h₃ B RB opens S C A n hn F
  rw [setTerms, ← Sets.sum_sets, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  refine (inParts _ _ _ _ _ π E.oracle _ _).trans ?_
  rcases a with U | p
  · exact longStreams _ _ _ _ _ _ E.oracle F₀ gen long _ _ h₃
      ((partCalls _ _ _ _ π _ c n).2.2 _ long h₁ h₂ (Sets.solver_distinct T X F opens S C _ hn))
  · have kc := keyCalls _ _ _ _ _ _ (fun k (z : P.Dg × K.Label) => F z.1 k z.2) (fun z => K.keyOf z.2) ∅ (hiddenSets C) (.inr p)
      (revealed T X F opens S C A) 0
    have z : Keyed.Distinct (fun z => K.Seeded z.2) 0 (setSolver T X F opens S C (.inr p) A) ∅ :=
      (longCalls _ _ _ _ _ (fun _ => id) _ _ 0 0).2.2.2.2 (kc.1.of_le fun x => by
        rcases x with y | ⟨m, l⟩
        · simp
        · simp only [Sum.elim_inr, decide_eq_true_eq]
          rintro ⟨n, U, rfl⟩ e
          cases e)
    exact longStreams _ _ _ _ _ _ E.oracle F₀ gen long _ 0 h₃ ((partCalls _ _ _ _ π _ c 0).2.2 _ long h₁ h₂ z)

end SeedEngine.Setup.Proof
