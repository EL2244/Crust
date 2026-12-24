import Shamir.Protocol.Assemble
import Shamir.Protocol.Agree
import Shamir.Protocol.Causal
import Shamir.Protocol.Cert
import Shamir.Protocol.Couple
import Shamir.Protocol.Miss
import Shamir.Protocol.Offsets
import Shamir.Protocol.Privacy
import Shamir.Protocol.Reach
import Shamir.Protocol.Reads
import Shamir.Protocol.Script
import Shamir.Protocol.Setup
import Shamir.Protocol.ValueOpen
import Rep3.Protocol.Check
/-! The theorem of `Shamir/Spec/Statement.lean`. `Defs.lean` states its steps. -/
namespace Faest.Shamir

theorem secure : Secure :=
  have value := valueStep Rep3.Three.checkStep
  Asm.secure {
    reads := readsStep, order := orderStep, extract := extractStep, causal := causalStep, clash := clashStep
    couple := coupleStep offsetStep value orderStep
    privacy := privacyStep twinStep reachStep value orderStep
    cert := certStep offsetStep twinStep reachStep causalStep orderStep extractStep
    miss := missStep offsetStep twinStep reachStep causalStep orderStep extractStep value
    setup := setupStep, script := scriptStep, agree := agreeStep value orderStep extractStep }

/-- info: 'Faest.Shamir.secure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms secure

end Faest.Shamir
