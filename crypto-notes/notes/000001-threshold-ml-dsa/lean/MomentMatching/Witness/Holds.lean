import MomentMatching.Witness.Proof.Toy
/-! # The toy meets the premises, and the bound on shares is attained -/
namespace MomentMatching.Witness

theorem toyPremises : ToyPremises :=
  ⟨Proof.Ab0_surj, Proof.good_toy, by rw [Proof.pr_one]; norm_num, by rw [Proof.D0_toy]; norm_num, Proof.Lsum_toy,
    Proof.xiOK_toy, Proof.near_toy⟩

theorem shareLengthTight : ShareLengthTight := by
  obtain ⟨-, h2, h3⟩ := Proof.len_tight
  exact h2.trans h3.symm

end MomentMatching.Witness
