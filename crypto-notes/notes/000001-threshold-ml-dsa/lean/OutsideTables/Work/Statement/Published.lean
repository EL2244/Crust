import OutsideTables.Work.Statement
import Common.Ladder.Statement.OnSupport

/-! # Frazil for outside signers: the whole bound at the published problems

`InWork`, ended at the published form of SelfTargetMSIS. The step costs `oracleLoss` at the calls of the forger, which `RequestCalls` counts. It is `2^-128` at `2^128` calls, and it
reaches 1 at `2^192`. The limits of `Common/Ladder/Statement/OnSupport` hold. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Common.Ladder Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)
open MoulinTables (ChainsFit KeyShown feigning drawn devs roundings prime)

/-- **The bound of `InWork` with one oracle,** for `h` calls of the hash, `r` requests for List or Mask and `t` for a hand-off. -/
def ToPublished : Prop := (∀ (p : Profile) (F : Frame p) (Y : F.Deployment) (d : MoulinTables.Chains) (cap W h r t : ℕ) (a : ℝ),
  Y.Ok (2 ^ 256) (bits 256) (1 / prime ^ 4) → ChainsFit d → p.dev = devs 17 d → p.M ≤ 25 → p.h ≤ 12 → p.most ≤ 512 → Fintype.card F.Dg = 2 ^ 512 →
  Fintype.card F.Mac = 2 ^ 256 → cap ≤ 2 ^ 65 → 1 ≤ W → W ≤ 2 ^ 208 →
  ∀ (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder), C ⊆ C'.1 → #Cs < p.T →
  ∀ P : KeyShown → F.MailPlayer C C' (Bytes × Sig), (∀ w, MailCalls (P w) W W W W W W ∧ Law.Calls Sum.isLeft (P w) h ∧
    Law.Calls (fun | .inr (.late x) => Asks x | _ => false) (P w) r ∧ Law.Calls (fun | .inr (.hand ..) => true | _ => false) (P w) t) → let X := Y.rules C C'
  let B := forger C Cs cap (Wire.translate C C'.1 Cs cap (moving (roundings 17) (feigning fun w => Frame.translate X (through X (P w)))))
  onMessagesShown (drawn 17 d) Cs cap X P ≤ (bits 216 + 1.01 * cap * bits 159) + W * bits 238 + 1.002 * 2 ^ (0.19 + a / 256) *
      max (World.rom.mlwe65 (toMlwe .rom true 55 B) + stmsisPublished (toOne (toStmsis .rom true B)) + oracleLoss (h + 68 * r + 16 * p.most * t + 3) + W * bits 242) (bits a)) ∧
  oracleLoss (2 ^ 128 + 68 * 2 ^ 100 + 16 * 512 * 2 ^ 100 + 3) ≤ 1.001 / 2 ^ 128

end OutsideTables
