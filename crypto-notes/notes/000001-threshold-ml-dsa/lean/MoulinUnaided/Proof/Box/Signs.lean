import Common.Hops.Proof.Eval
import Common.Tools.Prog
import MoulinUnaided.Whole.KeyWhole
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.Calm
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (O : (z : Ora) → z.Ans)

def Reported (s : State G) (key : StoredShare) (k : Pair) : Prop :=
  s.Whole (O (.a key.rho)) key k ∧ ∀ j ∈ G.on key.home, (j, key) ∈ s.reports

variable (P : Finset (Party G))

def shiftOf (k : Fin 8192) : Vec 5 Fq :=
  rot (k.val : ZMod 512) (Pi.single 0 1) + rot (k.val / 512 : ℕ) (Pi.single 256 1)
def Answers (row : Proof.Row) (A : Mat) (key : StoredShare) (k : Pair) (mu : Bytes) (x : Pair) (u : Coin × Fp) (y : Party G → Pair)
    (tie : TestMask → Fp) (W : Fin 256 → F) (gv : F) (z : Vec 5 Fp) : Prop :=
  let yt := residue row (nonce tie) 0; let Y := ∑ j ∈ P, y j + yt
  modP Y = modP (residue row (modP x) 0) ∧ wTilde row A tie W = ∑ j ∈ P, enc' 14 (Common.image A (y j)) + enc' 14 (Common.image A yt) ∧
  ∀ p, fixed O (pickOffset row hash A mu (wTilde row A tie W)) = PMF.pure (some p) →
    let g : Fp := logRatio row x k p.c + u.1.gn + u.2; let z' : Vec 5 Fq := (fun i => ((z i).val : Fq)) + shiftOf p.k + modq yt.1
    gv = inF3 g ∧ (Accepts row g u.2 → z' = modq Y.1 + shiftOf p.k + scale p.c (modq k.1) ∧
      A.app z' - scale p.c key.T = Common.image A Y + A.app (shiftOf p.k) - modq Y.2 - scale p.c (modq k.2))
end MoulinUnaided.Box.Calm
