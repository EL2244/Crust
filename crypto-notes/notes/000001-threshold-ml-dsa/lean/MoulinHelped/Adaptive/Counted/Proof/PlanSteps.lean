import MoulinHelped.Adaptive.Counted.Proof.PlanBank
/-! # The certificate of the steps -/
open Common Cost Moulin Moulin.Proof MoulinMajority MoulinMajority.IdealSigner
noncomputable section
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Moulin.Proof MoulinHelped Cost.Val
variable {G : Setup} (k : Kit G)

abbrev stepPrice : Price := ⟨75 * 2 ^ 47, 77 * 2 ^ 17, 64, 0, 7, 2049⟩
/-- The draws for a session, and what falls show of them. -/
abbrev runPrice : Price := ⟨101 * 2 ^ 46 + 2 ^ 32, 129 * 2 ^ 18, 0, 1, 0, 0⟩
/-- Half the price of a patch. -/
abbrev patchPrice : Price := ⟨205 * 2 ^ 53 + 2 ^ 10, 5 * 2 ^ 20, 0, 0, 2, 0⟩
/-- What is paid ahead for the runs of a game of N moves. -/
def prepaid (G : Setup) (N π : ℕ) (φ : Fees) : ℕ := min (N / 2) G.maxRuns * runPrice.at π φ + min (N / 16) G.maxRuns * patchPrice.at π φ
abbrev endPrice : Price := ⟨2 ^ 39, 2 ^ 14, 0, 0, 0, 1⟩
def StepsCert : Prop := ∀ all, Each k true (2 ^ 33) fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Counted.Call.isOra N (Stored.steps G all) (callPort β (stepPrice.at π φ) (replyBits β (4 * N))) (atop E (notePort β φ)) S
    any (sized β) any (output β) (16 + prepaid G N π φ) (fun _ => endPrice.at π φ + u) fun _ => u
end MoulinHelped.Adaptive.Code
