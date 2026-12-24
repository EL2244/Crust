import Seed.Proof.Dealing.Hide
import Seed.Proof.Dealing.Extract
/-! # The claims on the dealing and the openings -/
namespace Seed.Dealing
theorem claim {F : Type} [Field F] [Fintype F] [DecidableEq F] : Claim (F := F) :=
  ⟨binding, hides, decoding, packing, extraction, squares⟩
end Seed.Dealing
