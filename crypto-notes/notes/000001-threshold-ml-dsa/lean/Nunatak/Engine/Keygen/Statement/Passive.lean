import Nunatak.Engine.Keygen.Statement.Wire
/-! # The solvers against ML-KEM need no decapsulation

The claims of `Statement.Game` and `Statement.Wire` pay one IND-CCA term for each run. The code of the solver `toCca` passes a
ciphertext other than the challenge to its decapsulation oracle. In these games the broadcasts of rounds 0 and 1 arrive
unchanged or not at all, and each party draws a new key pair for each peer and each run, so no such ciphertext arrives. This file
states that the term is one of IND-CPA. It does not change when the solver is cut off from the oracle (`Passive`), and it equals
the advantage of the same program in a game with no decapsulation (`Cpa`).

The bounds of `Whole` and `Whole.Kmac` pay the term of the first game's solver. Those of `Statement.Bind`, `Whole.Bytes` and the
units over it pay the term of the byte game's solver. So the claims cover them too.

**What is left out.** The claims rest on the ideal broadcasts and on keys that serve one run. They say nothing of a game in
which one decapsulation key meets a second ciphertext, or one that the adversary chose. A seed that is used again, a party
whose state is copied or restored, and the import of a key are outside the games, so the claims give no ground to do
without IND-CCA there. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Function Common Nunatak.Protocol

/-- A solver of the IND-CCA game with its calls of decapsulation answered by `none`, and not passed on. -/
def muted {Z CT : Type} (D : Z → Prog (Empty ⊕ CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop) (z : Z) :
    Prog (Empty ⊕ CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop :=
  (D z).via fun
    | .inl e => e.elim
    | .inr _ => pure none
/-- **IND-CPA suffices.** For every adversary and run, in the game with the ideal link and in the byte game, the advantage of
the solver against ML-KEM equals that of the solver cut off from decapsulation. A solver that is cut off makes no call. -/
def Passive : Prop :=
  (∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (expandA : Rho → Mat)
    (c : Party) (A : Adversary G κ Yb) (k : ℕ),
    κ.drawn.cca .closed (toCca F c expandA A k) = κ.drawn.cca .closed (muted (toCca F c expandA A k))) ∧
  (∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (B : Wire.Adversary G κ Yb) (k : ℕ),
    κ.drawn.cca .closed (Wire.toCca C nm Mac F c expandA B k) =
      κ.drawn.cca .closed (muted (Wire.toCca C nm Mac F c expandA B k))) ∧
  ∀ (Z CT : Type) (D : Z → Prog (Empty ⊕ CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop) (z : Z),
    (muted D z).Calls (fun _ => true) 0
/-- IND-CPA: tell the encapsulated key from a uniform one, with no decapsulation. -/
def cpa {Q : Type} {R : Q → Type} {K : Type} [Fintype K] [Nonempty K] (kem : Common.Kem Q R K) (E : Env Q R)
    (D : kem.EK × kem.CT × K → Prog Q R Prop) : ℝ :=
  let game (real : Bool) := E.Pr do
    let k ← kem.keygen; let c ← kem.encaps k.1; let u ← sample (unif K)
    D (k.1, c.1, if real then c.2 else u)
  game true - game false
/-- A solver of the IND-CCA game as a solver of the IND-CPA game: it answers its own calls of decapsulation by `none`. -/
def alone {Z CT : Type} (D : Z → Prog (Empty ⊕ CT) (Two (fun _ => Unit) fun _ => Option Str32) Prop) (z : Z) :
    Prog Empty (fun _ => Unit) Prop :=
  (D z).via fun
    | .inl e => e.elim
    | .inr _ => pure none
/-- **The term is one of IND-CPA.** For every adversary and run, in the game with the ideal link and in the byte game, the
IND-CCA advantage of the solver against ML-KEM equals its IND-CPA advantage. -/
def Cpa : Prop :=
  (∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (expandA : Rho → Mat)
    (c : Party) (A : Adversary G κ Yb) (k : ℕ),
    κ.drawn.cca .closed (toCca F c expandA A k) = cpa κ.drawn .closed (alone (toCca F c expandA A k))) ∧
  ∀ (G : FieldQ) (κ : Kem) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L) (nm : Str64 → Bytes → Str64)
    (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (c : Party)
    (B : Wire.Adversary G κ Yb) (k : ℕ),
    κ.drawn.cca .closed (Wire.toCca C nm Mac F c expandA B k) =
      cpa κ.drawn .closed (alone (Wire.toCca C nm Mac F c expandA B k))

end Nunatak.Engine.Keygen
