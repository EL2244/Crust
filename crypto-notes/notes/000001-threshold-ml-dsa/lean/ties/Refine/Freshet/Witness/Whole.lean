import Refine.Freshet.Witness.Whole.Setting
import Refine.Freshet.Witness.Whole.Figures
import Refine.Freshet.Proof.Carry.Top
/-! # The premises from Hello on are met, and the bound holds in figures -/
namespace Refine.Freshet.Whole

theorem settingMet : SettingMet := Sound.settingMet
theorem secureAtRows : SecureAtRows := Sound.secureAtRows_of secure
theorem secureLateAtRows : SecureLateAtRows := Sound.secureLateAtRows_of secureLate

end Refine.Freshet.Whole
