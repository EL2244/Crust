import Nunatak.Engine.Keygen.Statement.Signed
import Nunatak.Engine.Keygen.Statement.Order
/-! # Signed broadcasts, in time

`Statement.Signed` does not say how recent the message is on which a check passes. This file says it, with the notions of
`Statement.Order`. The game is that of `Statement.Signed`, and it also keeps the notes as they stood before each ask, which changes no
chance (`SameGame`). `Recent`: with no forged message, an instance is paired with a peer whose digest is older with chance at most
`n² / 2^255`. `Replays`: an instance passes its check on a signed message with an older digest only with that chance, by a forgery or
by a collision. So a replay fails, with its true signature, if its run answered round 1 while the instance was silent, whether that
run was opened or not. `Matched` joins this with the pairing in both directions, as one event.

**What is left out.** One forged message anywhere empties the event of `Recent`. By hand this is a loss of the proof, and so are the two
forgers in `Replays`. `Replays` and `Matched` read the lowest-numbered run that signed the message, and `Replays` says nothing of messages that were signed for imports or other groups. `ReducesLater` and `Finds`
have no twin here. `Witness.Signed.Order` shows a pass on an older message under a constant digest, on a written host from one
start, and no control shows it fail. The limits of both files hold. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Signed
open Classical Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Γ : Scheme} {Yb α : Type} {L : ℕ} (c : Party) (code : Party → Said κ → Bytes)
  [Fintype Yb] [Nonempty Yb] (C : Wire.Code G L) (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag)
  (F : Str32 → Name → (Yb × Wire.Link L) × KRec G) (expandA : Rho → Mat) (dg : Digest G κ Γ)
/-- The honest parties of `host`, with the notes as they stood before each ask. -/
def traced (pk : Party → Γ.PK) (x : Call G κ ⊕ Ask G κ Γ Yb) (u : List (Run G κ Γ (Yb × Wire.Link L)) × List (List (Bind.Note κ))) :
    SProg G κ Γ (Two Call.Reply Ask.Reply x × List (Run G κ Γ (Yb × Wire.Link L)) × List (List (Bind.Note κ))) :=
  (fun y => (y.1, y.2, bases (u.1.map Run.note) :: u.2)) <$> host c code C nm Mac F expandA dg pk x u.1
/-- **The chance of an event** of the adversary's result, the earlier notes and the last notes, with random oracles. -/
def timed (E : α → List (List (Bind.Note κ)) → List (Note κ Γ) → Prop) (B : Adversary G κ Γ Yb α) : ℝ :=
  (Env.random Call.law).Pr do
    let ks ← keys c
    ((fun y => E y.1 y.2.2 (y.2.1.map Run.note)) <$> B.serve (traced c code C nm Mac F expandA dg fun i => (ks i).1) ([], [])).via fun
      | .inl x => call x
      | .inr (i, m) => shut (Γ.sign (ks i).2 m)

/-- **The past changes no chance.** -/
def SameGame : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (E : α → List (Note κ Γ) → Prop)
    (B : Adversary G κ Γ Yb α),
    timed c code C nm Mac F expandA dg (fun y _ N => E y N) B = chance c code C nm Mac F expandA dg E B
/-- **A peer answers after the instance's string was sent or opened.** For every digest and every adversary that starts at most `n` runs and opens any
instances, no message is forged and an instance is paired with a peer whose digest is older with chance at most `n² / 2^255`. -/
def Recent : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α) (n : ℕ),
    Plain Γ code → B.Calls (fun x => x matches .inr (.start _)) n →
    timed c code C nm Mac F expandA dg (fun _ past N => ¬ Forged N ∧ Bind.Stale c past (bases N)) B ≤ n ^ 2 / 2 ^ 255
/-- **A replay fails.** An instance passes its check on a message that a run signed with an older digest at most as often as the
two forgers win, plus the chance of a collision of the digest, plus `n² / 2^255`. -/
def Replays : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α) (n : ℕ),
    Plain Γ code → B.Calls (fun x => x matches .inr (.start _)) n →
    timed c code C nm Mac F expandA dg (fun _ past N => Bind.Replayed c past (bases N)) B ≤
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255
/-- **Instances go on in matched pairs.** A forged message, an instance that is unbound, holds other keys than its peer or shares its
peer, and a pass on an older digest are one event, which pays the two forgers and the collision once, and `n² / 2^255` twice. -/
def Matched : Prop :=
  ∀ (G : FieldQ) (κ : Kem) (Γ : Scheme) [Nonempty Γ.Sig] (Yb : Type) [Fintype Yb] [Nonempty Yb] (L : ℕ) (C : Wire.Code G L)
    (nm : Str64 → Bytes → Str64) (Mac : Str32 → Bytes → Wire.Tag) (F : Str32 → Name → (Yb × Wire.Link L) × KRec G)
    (expandA : Rho → Mat) (c : Party) (code : Party → Said κ → Bytes) (dg : Digest G κ Γ) (α : Type) (B : Adversary G κ Γ Yb α) (n : ℕ),
    Plain Γ code → B.Calls (fun x => x matches .inr (.start _)) n →
    timed c code C nm Mac F expandA dg (fun _ past N => (Forged N ∨ Bind.Unbound c (bases N) ∨ Split c N ∨ Bind.Shared c (bases N)) ∨
      Bind.Replayed c past (bases N)) B ≤
      forgeries c code C nm Mac F expandA dg B + chance c code C nm Mac F expandA dg (fun _ => Collides) B + n ^ 2 / 2 ^ 255 +
        n ^ 2 / 2 ^ 255

end Nunatak.Engine.Keygen.Signed
