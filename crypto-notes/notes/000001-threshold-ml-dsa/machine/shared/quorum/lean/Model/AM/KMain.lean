import Model.AM.KCore
import Model.AM.Keygen
namespace E2E.AD.MK

theorem specK : SpecKB (fun R => R.kind = .keygen) XK := specK_of coreM

end E2E.AD.MK
