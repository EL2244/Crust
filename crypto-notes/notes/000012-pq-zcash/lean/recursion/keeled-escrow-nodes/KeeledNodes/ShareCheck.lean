import EscrowLeaves.PublicGateTerm
/-! Lemma 1 in keeled-escrow-nodes: check (C5), added to the wallet protocol of the base page. -/
open Polynomial Finset Classical BinaryTwoChallenge
namespace HashProofs.KeeledNodes
variable {B K F E σ α ι Λ δ R H : Type} [Field B] [Field K] [Field F] [Field E] [Field R] [Algebra B K]
  [Algebra B F] [Algebra K F] [IsScalarTower B K F] [Algebra K E] [Fintype σ] [Fintype ι]

omit [IsScalarTower B K F] in
/-- Take a first challenge at which the conclusion of Theorem B1 holds. The message gains polynomials over an extension
R, with coefficients Fh h, and (C5) compares each with a combination of the rows, with weights wt h. If (C1) to (C5)
hold at A points, then some tuple of the list satisfies the gates and the glue, and its symbols give these coefficients. -/
theorem share_check (I : IOP B K F σ α ι Λ) (o : (δ → K[X]) → ℕ → K[X]) (Dm : Finset K) (A : ℕ)
    (hA : I.k + I.P ≤ A) (U : ι → K → K) (UM : K → E) (UV : δ → K → K) (r : F) (θ : E) (c : ι → E) (cM : E)
    (hs : I.SoundV o Dm A U UM UV r θ c cM) (φ : K →+* R) (wt : H → ι → R)
    (m : Msg K F E σ ι) (V : δ → K[X]) (Fh : H → ℕ → R)
    (h0 : I.msgFormOK θ m) (hV : ∀ a, (V a).natDegree < I.k + I.P)
    (hc : A ≤ (Dm.filter fun x => ((I.pub o V).Checks r θ c cM m U UM x ∧ ∀ a, (V a).eval x = UV a x) ∧
      ∀ h, ∑ q ∈ range I.k, φ x ^ q * Fh h q = ∑ i, wt h i * φ (U i x)).card) :
    ∃ T, I.InListV Dm A U UM UV (T, V) ∧ (I.pub o V).Gates (I.sym T) ∧ I.Glue (I.sym T) ∧
      ∀ h, ∀ q < I.k, Fh h q = ∑ i, wt h i * φ (I.sym T i q) := by
  obtain ⟨T, a1, a2, a3, -, a5⟩ := hs m V h0 hV
    (hc.trans (card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩))
  refine ⟨T, a1, a2, a3, fun h => coef φ _ I.k I.P (hA.trans hc) (Fh h) (wt h) T.1 U a1.1 (fun i x hx => ?_)
    fun x hx => (mem_filter.1 hx).2.2 h⟩
  obtain ⟨x1, ⟨x2, x3⟩, -⟩ := mem_filter.1 hx
  exact (a5 x x1 x2 x3).1.1 i

end HashProofs.KeeledNodes
#print axioms HashProofs.KeeledNodes.share_check
