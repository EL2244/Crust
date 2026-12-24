import Faest.Spec.QProb
import Faest.Spec.Wire
/-!
# Security games against quantum adversaries

Signing queries and challenge oracles are classical. The random oracle can be asked in superposition.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

structure QForger (C : Ctx) where
  d : Nat
  run : PK C.P → QProg C.WSig C.P.M d (Bits × Bits)

def WQ.isSignOf (msg : Bits) : WQ → Bool
  | .ro _ => false
  | .sign m => m == msg

/-- At most `q t` classical or superposition queries to oracle `t` (a superposition over several oracles
counts once for each, over all basis states, whatever their amplitude) and at most `qs` signing queries. -/
def QBounded (A : C.QForger) (q : Tag → Nat) (qs : Nat) : Prop :=
  ∀ pk, (∀ t, (A.run pk).AtMost (WQ.isRO t) (·.tag = t) (q t)) ∧
    (A.run pk).AtMost WQ.isSign (fun _ => false) qs

/-- At most `qrep` signing queries for each message. -/
def QRepeats (A : C.QForger) (qrep : Nat) : Prop :=
  ∀ pk msg, (A.run pk).AtMost (WQ.isSignOf msg) (fun _ => false) qrep

/-- The signing oracle, with `ρ` drawn by `rho`. -/
def qOracles (rho : Prog C.O C.Key) (k : C.Key) (pk : PK C.P) :
    (q : WQ) → List Bits → Prog C.O (C.WSig.R q × List Bits)
  | .ro q, s => (ask (S := C.O) q).bind fun a => .pure (a, s)
  | .sign msg, s => rho.bind fun ρ => (C.sign k pk msg ρ).bind fun σ =>
      .pure (σ.map Signature.toBits, msg :: s)

def qEufWith (rho : Prog C.O C.Key) (A : C.QForger) (k : C.Key) (pk : PK C.P) :
    QProg C.O C.P.M A.d Bool :=
  ((A.run pk).simulate (C.qOracles rho k pk) (fun _ _ => none) []).bind fun ((msg, σ), signed) =>
    .ofProg do
      let ok ← C.verifyBits pk msg σ
      pure (ok && !signed.contains msg)

/-- Randomised signing: a fresh uniform `ρ` for each signature. -/
def advQEUF (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qEufWith (bits _) A k pk)

/-- Deterministic signing with a public constant `ρ`. -/
def advQEUFDet (ρ : C.Key) (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => C.qEufWith (.pure ρ) A k pk)

/-- A variant that is not in the specification: deterministic signing with a secret `ρ`, drawn once with the key. -/
def advQEUFSecret (A : C.QForger) : Rat :=
  probQROM ((QProg.ofProg C.keyGen).bind fun (k, pk) => (QProg.ofProg (bits _)).bind fun ρ =>
    C.qEufWith (.pure ρ) A k pk)

/-! ## Assumptions -/

/-- A1: the public key is pseudorandom. -/
def advQPrg {d : Nat} (η : Rat) (B : PK C.P → QProg C.O C.P.M d Bool) : Rat :=
  max 0 (probQROM ((QProg.ofProg C.keyGen).bind fun (_, pk) => B pk)
    - (1 + η) * probQROM ((QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
        B ⟨x, y⟩))

/-- A2*, as `advTree`. -/
def advQTree {d : Nat} (η : Rat) (B : QProg C.TreeSig C.P.M d Bool) : Rat :=
  max 0 (probQROM (B.lift C.treeReal) - (1 + η) * probQROM (B.lift C.treeIdeal))

open Classical in
/-- A3 (FAEST-EM only), as `advInj`. -/
noncomputable def advQInj {d : Nat}
    (B : QProg C.O C.P.M d (BitVec 128 × C.Mu × List (Nat × C.Com))) : Rat :=
  probQROM (B.bind fun (ivpre, mu, l) => .ofProg do
    let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
    pure (decide (l.length ≤ C.P.L ∧ ∃ iy ∈ l, iy.1 < C.P.tau ∧ ∃ r r' : C.Key, r ≠ r' ∧
      C.prg r iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2 ∧ C.prg r' iv (iy.1 + C.P.L - 1) C.P.ncom = iy.2)))

/-- The first correction vector `c₁` of a signature with root `r`. It does not depend on `uhash`. -/
def firstCorr (r : C.Key) (iv : BitVec 128) : BitVec C.P.ell :=
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
  (C.signerPre (C.streams iv (C.leaves 0 iv keys)) 0).c.getD 0 0

/-- A5: for every IV, no value of `c₁` has probability above `g`. This is a statistical property of
AES, a worst case over all IVs. For AES it is not proved, cannot be tested efficiently and is not implied by PRP
security. `IdealUnguessable` proves it for all but `2^-λ` of the ideal ciphers, with `g`
below `2^20 / 2^λ` (`2^14 / 2^λ` for FAEST-EM). -/
def Unguessable (g : Rat) : Prop :=
  ∀ iv c, ((bits C.P.lam).bind fun r => .pure (C.firstCorr r iv == c)).prob ≤ g

end Ctx
end Faest
