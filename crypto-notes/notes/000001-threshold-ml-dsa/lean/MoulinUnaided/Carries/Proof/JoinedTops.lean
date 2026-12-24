import MoulinUnaided.Carries.Proof.Joined.Counts
import MoulinUnaided.Joined.Main
namespace MoulinUnaided

theorem joined_to_schemeC : Joined.ToSchemeC := Joined.toSchemeC engine_gives joined_translates
theorem joined_to_signerC : Joined.ToSignerC := Joined.toSignerC joined_to_schemeC online
theorem joined_countsC : Joined.CountedC := Joined.countedC
theorem joined_secureC : Joined.SecureC := Joined.secureC joined_to_schemeC (composes Moulin.IdealSigner.secure_classical)
end MoulinUnaided
