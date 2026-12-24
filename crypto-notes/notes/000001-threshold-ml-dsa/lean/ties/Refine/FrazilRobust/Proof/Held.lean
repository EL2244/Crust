import Refine.FrazilRobust.Proof.Held.Sign
/-! # The claims on a held list -/
namespace Refine.FrazilRobust.Proof
open frazil_robust (Ext)

theorem showings_holds [Ext] : Showings := Lists.showings
theorem disputes_holds [Ext] : Disputes := fun _ hX _ hh _ _ _ hl hf =>
  ⟨Lists.account_spec hX hh hl hf, Lists.dispute_spec hX hh hl hf, Lists.sign_spec hX hh hl hf⟩

end Refine.FrazilRobust.Proof
