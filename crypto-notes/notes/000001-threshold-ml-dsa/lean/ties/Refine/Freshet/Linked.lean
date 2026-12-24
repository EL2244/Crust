import Refine.Freshet.Proof.Links.Tables
import Refine.Freshet.Witness.Links
/-! # The crate freshet from Hello on, with a price for failed links: each claim proved -/
namespace Refine.Freshet.Whole.Links.Main

theorem vaulted : Vaulted := Links.vaulted
theorem vaultPrice : VaultPrice := Links.priced
theorem failedLinks : FailedLinks := Links.failedLinks
theorem linkCalls : LinkCalls := Links.linkCalls
theorem secureLinked : SecureLinked := Links.secureLinked
theorem hiddenOnTables : HiddenOnTables := Links.hiddenOnTables
theorem linksMet : LinksMet := Links.linksMet
theorem vaultBreaks : VaultBreaks := Links.vaultBreaks
theorem repeated : Repeats := Links.repeated

end Refine.Freshet.Whole.Links.Main
