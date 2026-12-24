import Refine.GraupelKeygen.Statement
import Refine.GraupelKeygen.Proof.Sessions
import Refine.GraupelKeygen.Proof.Carried
import Refine.GraupelKeygen.Proof.Carries
import Refine.GraupelKeygen.Proof.Hash
import Refine.GraupelKeygen.Proof.Program.Follow
import Refine.GraupelKeygen.Proof.Program.Matrices
import Refine.GraupelKeygen.Proof.Program.Sums
import Refine.GraupelKeygen.Proof.Program.Sizes
import Refine.GraupelKeygen.Proof.Box
import Refine.GraupelKeygen.Witness
/-! # The crate graupel-keygen refines its specification: the theorems -/
namespace Refine.GraupelKeygen.Main
theorem refines : Claim := ⟨fun X => ⟨rounds, sessions X⟩, byChance, admits⟩
theorem lattice : Lattice := ⟨fun X => ⟨Program.meet, Met.boxed, fun U hU => by
  obtain ⟨pl, hp, -⟩ := Aeneas.Std.WP.spec_imp_exists (@Program.meet X)
  refine ⟨pl, hp, fun G D j σ hs => ?_⟩
  obtain ⟨B, ready, hr⟩ := Met.boxed hU.1 pl hp G D j σ hs
  exact ⟨B, ready, sessions X U hU _ _ _ _ _ _ _ B _ hp hr⟩, Met.lends⟩, Met.seats⟩
theorem program : Program.Once ∧ Program.Counts ∧ Program.Multiplies ∧ Program.Reaches :=
  ⟨Program.once, Program.counts, Program.multiplies, Program.reaches⟩
theorem means : Program.Means ∧ Program.Sums ∧ Program.Sizes ∧ Program.Possible :=
  ⟨Program.means, Program.sums, Program.sizes, Program.possible⟩
theorem honest : Deals ∧ Lands ∧ Joins ∧ Binds ∧ Carries := ⟨Honest.deals, Honest.lands, Honest.joins, Honest.binds, carries⟩
theorem tests : Tests ∧ Reads := ⟨Join.tests, Join.reads⟩
theorem carried : Carried := Join.carried_of fun _ => rounds
theorem hashes : Hash.Claim := GraupelKeygen.hashes
theorem met : Able ∧ Reaches := ⟨able, reaches⟩
end Refine.GraupelKeygen.Main
