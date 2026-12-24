import MoulinHelped.Witness.Specs.CtlSpec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fast.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem alg_gateGapF_true (G : Setup) (t : Task G) c gv τ o : gateGapF true t c gv τ o = testGap t c gv τ o := by
  unfold gateGapF testGap; simp only [if_true]
theorem alg_fitSumB_true : fitSumB true = fitSum := by
  funext n r v; simp only [fitSumB, fitSum, if_true]
theorem alg_handingF_true (G : Setup) (t : Task G) i key ρ no : handingF true t i key ρ no = resharing t i key ρ no := by
  rw [handingF, alg_fitSumB_true]; rfl
theorem alg_flow_pure_bind {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type} (a : α) (f : α → PartySteps G O Q R β) :
    (pure a >>= f : PartySteps G O Q R β) = f a := rfl
theorem alg_bind_congr {G : Setup} {O Q : Type} {R : Q → Type} {α β : Type} (x : PartySteps G O Q R α) {f g : α → PartySteps G O Q R β}
    (h : ∀ a, f a = g a) : x >>= f = x >>= g := by rw [funext h]
theorem alg_tagTestF_false (G : Setup) (t : Task G) i of n x s more g1 :
    tagTestF false t i of n x s more g1 = tagTest t i of n x s more := by
  rw [tagTestF, tagTest]
  refine alg_bind_congr _ fun v => ?_
  exact alg_flow_pure_bind s _
end MoulinHelped.Fast.Ablation
