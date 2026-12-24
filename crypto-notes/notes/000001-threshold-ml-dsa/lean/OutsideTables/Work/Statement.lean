import OutsideTables.Statement.Lattices
import OutsideTables.Statement.Engine.Deployed

/-! # Frazil for outside signers: the whole bound in one count of work

The bound of `DeployedBound`, ended at the lattice problems as in `ToLattices`, at the sizes of specs/outside-tables.md and for an adversary that makes at most `W` calls
of each kind. It has the three parts that security/margins.md reads: an online error that no work raises, a term linear in `W`, and the problems under the power.
The model and its limits are those of `Engine/Joined`. Running time is not counted.

`ForgerCalls` and the counts of the translators charge the key-only forger for each move, calls of `H₊` and reads of known values among them, which need no honest party. Only hand-offs, List and Mask
make it call the hash, and each is a message to an honest party. This file counts them apart. -/
noncomputable section
namespace OutsideTables
open Common Common.KeyOnly Common.Ladder Finset SeedEngine Wire Run Run.Frame
open MoulinCores (bits)
open MoulinTables (ChainsFit KeyShown feigning drawn devs roundings prime)

/-- Requests for List and Mask, refused ones among them. -/
def Asks {p : Profile} {R : Rings p} : Move R → Bool | .call (.list ..) | .call (.mask ..) => true | _ => false
/-- **The forger calls the hash at most `h + 68 r + 16 b t` times,** for `h` calls of the adversary, `r` requests for List or Mask and `t` for a hand-off, in batches of at most `b` attempts,
whatever its other moves number. -/
def RequestCalls : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder) (X : F.Rules C C') (cap : ℕ) μ
  (P : KeyShown → F.MailPlayer C C' (Bytes × Sig)) (h r t : ℕ), (∀ w, Law.Calls Sum.isLeft (P w) h ∧ Law.Calls (fun | .inr (.late x) => Asks x | _ => false) (P w) r ∧
    Law.Calls (fun | .inr (.hand ..) => true | _ => false) (P w) t) → ∀ k, Law.Calls (fun _ => true)
  (forger C Cs cap (Wire.translate C C'.1 Cs cap (moving μ (feigning fun w => Frame.translate X (through X (P w))))) k) (h + 68 * r + 16 * p.most * t)
/-- **Up to `2^65` attempts and `2^208` calls of each kind,** with up to 25 helpers, on each profile that is built for up to 12 corrupt ones, and batches of up to 512 items of a kind. The online error is
`2^-94` at `2^65` attempts. `RequestCalls` counts the calls of the forger `B`. -/
def InWork : Prop := ∀ (p : Profile) (F : Frame p) (Y : F.Deployment) (d : MoulinTables.Chains) (cap W : ℕ) (a : ℝ),
  Y.Ok (2 ^ 256) (bits 256) (1 / prime ^ 4) → ChainsFit d → p.dev = devs 17 d → p.M ≤ 25 → p.h ≤ 12 → p.most ≤ 512 → Fintype.card F.Dg = 2 ^ 512 →
  Fintype.card F.Mac = 2 ^ 256 → cap ≤ 2 ^ 65 → 1 ≤ W → W ≤ 2 ^ 208 →
  ∀ (C : Finset p.Helper) (C' : Sets p.Helper p.h) (Cs : Finset p.Holder), C ⊆ C'.1 → #Cs < p.T →
  ∀ P : KeyShown → F.MailPlayer C C' (Bytes × Sig), (∀ w, MailCalls (P w) W W W W W W) → let X := Y.rules C C'
  let B := forger C Cs cap (Wire.translate C C'.1 Cs cap (moving (roundings 17) (feigning fun w => Frame.translate X (through X (P w)))))
  onMessagesShown (drawn 17 d) Cs cap X P ≤ (bits 216 + 1.01 * cap * bits 159) + W * bits 238 + 1.002 * 2 ^ (0.19 + a / 256) *
      max (World.rom.mlwe65 (toMlwe .rom true 55 B) + World.rom.stmsis65 (toStmsis .rom true B) + W * bits 242) (bits a)

end OutsideTables
