import MoulinHelped.Counted.Proof.Programs.GameWHost
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

def passSteps : ℕ := 2856 * 2 ^ 38
def passBoxes : ℕ := 6632
theorem host_made (H W B F P : Code) : Made (2 ^ 30 + 2 ^ 28 + 18 * (H.size + W.size + B.size + F.size + P.size) + 2 * H.size) fun c =>
    ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) ideal η first u f nW nB nF,
    Hooked β E δ J ideal η first u H W B F f nW nB nF → ∀ nP n (x : Move G) z wx wz, (isShort x → Padded β E δ J η.pad P nP) → n < 2 ^ 298 → moveCall β x wx → ¬ x.isOra →
    (ideal = false → ¬ x matches .reply ..) → wholly β ideal n z wz →
    _root_.Cost.Ex E δ J (pair u (pair wx wz)) (host (mode η first) x z)
                  (_root_.Cost.both (fun y => moveReply x (masked x z y)) (wholly β ideal (if isLook x then n else n + 4))) c
                  (if isLook x then 2 ^ 13 else if x matches .online _ then lateSteps + lateBoxes * π + 2 ^ 11 * f + (if isShort x then nP else nB) else
                    replySteps + replyBoxes * π + drawFee (tableSteps + 2 ^ 32) x z.1 + passFee (fun t => nF t + nW + nB + (passSteps + passBoxes * π)) x z.1) :=
  host_proved k H W B F P
theorem host_ora {Q : Type} {R : Q → Type} (η : Hooks G (Prog Q R)) (first) (y : Ora) (z : GameState G) :
    host (mode η first) (.online (.ora y)) z = (·, z) <$> η.lift (call y) := host_ora_proved η first y z
end MoulinHelped.Counted.Programs
