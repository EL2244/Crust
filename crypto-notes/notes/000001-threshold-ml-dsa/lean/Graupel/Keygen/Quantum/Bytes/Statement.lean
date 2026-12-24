import Graupel.Keygen.Links.Bytes.Statement
import Graupel.Keygen.Joins.Statement.OneKey
import Graupel.Keygen.Quantum.Statement.Claim
import Graupel.Keygen.Quantum.Joins.Statement.Claim
/-! # The running digest on bytes, for later games and for quantum calls

The step of Links/Bytes for the games on all rounds in which each party tests its own last echo. Their terms on keys read the hash on whole replies, so on the specified digest
two replies that differ in a field with no bytes put these terms at 1. Here the digest is a chain of a function H on bytes, and each of the two terms
for collisions gives way to the chance of a named solver against H and the chance that the solver's run meets a history that is not
formed, or a task that moves a key. No claim bounds these last chances or writes out the common parts of replies. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Bytes
open Classical Function Common Common.Channels Whole Links Links.Bytes
open MoulinUnaided MoulinUnaided.EngineWire
open Program (Sized)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Links.Joint (Program.setup T N C R)} {B : Type}
  (W : Writing J.late.Name (J.late.Past ⊕ Links.Part) B) (H : B ⊕ Digest × B → Digest) (Φ : Rooted J.late) (M : ℕ)

/-! ## The terms -/
/-- The histories whose digests two different inputs of streams read. -/
def served (x : J.Plain × J.Plain) (h : J.late.Hist) : Prop := x.1 ≠ x.2 ∧ (Serves h x.1 ∨ Serves h x.2)
/-- The terms on keys for a game Y under the keys of pairs and its form p on a random function, around the price x of the KEM and of the
PRF under keys of pairs. -/
def terms {O O' : Type} {RO : O → Type} {RO' : O' → Type} (E : Env O RO) (E' : Env O' RO') (Y : Drawer J.late RO)
    (p : Prog (O' ⊕ Option Bool × J.Plain) (Two RO' fun _ => Broad) Prop) (x : ℝ) : ℝ :=
  let q := Crossed.toClash (π := J.plan) J.flat p (.inr (0, 0, .stored J.late.neN.default))
  prfMany E Φ.F (rooted Y) + prfMany E J.late.own (toRuns Y) + prfMany E J.late.own (toErrors Y.reader) + onBytes E W H (met Y.reader) +
    M ^ 2 / 2 ^ 512 + x + onBytes E' W H (served <$> q) + E'.Pr ((fun x => Links.Bytes.Moves x.1 ∨ Links.Bytes.Moves x.2) <$> q)
variable {loads : Table → Prop} {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀]
  [Inhabited K₀] (party : Fin σ.U → Fin N) (G : K₀ → Written.Input (OnKem.format J) κ → Key)
/-- Game.keyTerms on bytes. -/
def rounds {E : Evaluator} {F : Primitives E} (A : Game.Adversary J loads F Q κ σ) : ℝ :=
  let D := Game.reading L n A; let F₀ := OnKem.half party G
  terms W H Φ M (.random (Game.Oracles.law J)) (.random (Game.Outer.law J)) (Game.real L n party G A) (Crossed.apart (Crossed.judged party F₀ D))
    (Crossed.faults κ σ + Crossed.terms party F₀ J.prf J.flat D (.random (Game.Outer.law J)))
/-- Joins.keyTerms on bytes. -/
def later {O α : Type} {RO : O → Type} {F : Keygen.Joins.Later O RO J.late.Hist α} {ρ : Joins.Routing O RO}
    (A : Joins.Adversary J loads F ρ Q κ σ) : ℝ :=
  let D := Joins.reading L n A; let F₀ := OnKem.half party G
  terms W H Φ M (.random (Joins.Oracles.law J ρ)) (.random (Joins.Outer.law J ρ)) (Joins.real L n party G A)
    (Crossed.apart (Crossed.judged party F₀ D)) (Crossed.faults κ σ + Crossed.terms party F₀ J.prf J.flat D (.random (Joins.Outer.law J ρ)))
/-- Links.Joins.Own.keyTerms on bytes. -/
def classical {α : Type} {F : Keygen.Joins.After J.late.Hist α}
    (A : Links.Joins.Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)) : ℝ :=
  let D := Links.Joins.Own.reading L n A; let F₀ := OnKem.half party G
  terms W H Φ M (.random Public.dist) (.random Outer.dist) (Links.Joins.Own.real L n party G A) (Crossed.apart (Crossed.judged party F₀ D))
    (Crossed.faults κ σ + Crossed.terms party F₀ J.prf J.flat D (.random Outer.dist))
/-- Links.Joins.OneKey.keyTerms on bytes. -/
def oneKey {α P : Type} {F : Links.Joins.OneKey.Opener κ σ P J.late.Hist α} {H' : K₀ → P × Fin σ.U × κ.CT → Key}
    (A : Links.Joins.OneKey.Adversary loads F Q H') : ℝ :=
  let D := Links.Joins.OneKey.reading L n A; let F₀ := Links.Joins.OneKey.joint party G H'
  terms W H Φ M (.random Public.dist) (.random Outer.dist) (Links.Joins.OneKey.played L n party G A) (Crossed.apart (Crossed.judged party F₀ D))
    (Crossed.faults κ σ + Crossed.terms party F₀ J.prf J.flat D (.random Outer.dist))

/-! ## Claims -/
abbrev Always (p : ∀ T N C R (J : Links.Joint (Program.setup T N C R)) (B : Type) (_ : Writing J.late.Name (J.late.Past ⊕ Links.Part) B) (_ : B ⊕ Digest × B → Digest)
    (_ : Rooted J.late) (_ : Table → Prop) (_ : ℕ) (_ : Limits) (_ : ℕ) (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀]
    [Inhabited K₀] (_ : Fin σ.U → Fin N) (_ : K₀ → Written.Input (OnKem.format J) κ → Key), Prop) : Prop :=
  ∀ T N C R J B W H Φ loads Q L n K₀ κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G, W.Takes J.late.hash H →
    p T N C R J B W H Φ loads Q L n K₀ κ σ party G
/-- **In each of these five games the terms on keys lie under their form on bytes**, for every program. So each bound that has these terms,
also in a sum over committees, holds with the terms on bytes. -/
def Terms : Prop := Always fun _ _ _ _ J _ W H Φ loads Q L n K₀ κ σ _ _ _ party G => ∀ M,
  (∀ (E : Evaluator) (F : Primitives E), (∀ A, Own.keyTerms (loads := loads) (F := F) (Q := Q) L n party G A Φ M ≤ byteTerms L n W H party G A Φ M) ∧
    ∀ A : Game.Adversary J loads F Q κ σ, Game.keyTerms L n party G Φ A M ≤ rounds W H Φ M L n party G A) ∧
  (∀ (α : Type) (F : Keygen.Joins.After J.late.Hist α) A,
    Links.Joins.Own.keyTerms (loads := loads) (F := F) (Q := Q) L n party G A Φ M ≤ classical W H Φ M L n party G A) ∧
  (∀ (α P : Type) (F : Links.Joins.OneKey.Opener κ σ P J.late.Hist α) (H' : K₀ → P × Fin σ.U × κ.CT → Key)
    (A : Links.Joins.OneKey.Adversary loads F Q H'), Links.Joins.OneKey.keyTerms L n party G A Φ M ≤ oneKey W H Φ M L n party G A) ∧
  ∀ (O α : Type) (RO : O → Type) (F : Keygen.Joins.Later O RO J.late.Hist α) ρ (A : Joins.Adversary J loads F ρ Q κ σ),
    Joins.keyTerms L n party G Φ A M ≤ later W H Φ M L n party G A
/-- Claim.Holds, where the hash reads bytes. -/
def Holds (b : Ideal.Bound) : Prop := Always fun T N C R J _ W H Φ loads Q L n _ κ σ _ _ _ party G =>
  ∀ (E : Evaluator) (F : Primitives E) (A : Game.Adversary J loads F Q κ σ) q d h M (ε : ℝ), Sized T N C → Injective party →
  Acts Claim.mark q d h A → Sends Claim.mark A M → M ≤ R → 0 ≤ ε → IdealKeygen.Blind E → IdealKeygen.Correct E ε → let X := Claim.left party G A
  Game.forgery L n party G Φ A ≤ rounds W H Φ M L n party G A + 1024 * M / 2 ^ 256 +
    Claim.total L n X q d h M (Late.summed b ε (Claim.lowered L n X) q d h M)
/-- **Theorem 2 for one committee, where the hash reads bytes**, down to the problems of the signing claim and to the standard ones. -/
def Secure : Prop := Holds Ideal.plain ∧ ∀ x ∈ generatorTerms, ∀ y ∈ Graupel.keyTerms, Holds (Ideal.replaced x y)
/-- **Each bound for a later game against quantum calls holds where the hash reads bytes.** -/
def Carries : Prop := Always fun T N C R J _ W H Φ loads Q L n _ κ σ _ _ _ party G =>
  ∀ (O α : Type) (RO : O → Type) (F : Keygen.Joins.Later O RO J.late.Hist α) ρ b, Joins.Within J loads F ρ b →
  ∀ (A : Joins.Adversary J loads F ρ Q κ σ) q d h M, Sized T N C → Injective party → Acts Joins.mark q d h A → Sends Joins.mark A M → M ≤ R →
  let X := Joins.left party G A
  Joins.forgery L n party G Φ A ≤ later W H Φ M L n party G A + 1024 * M / 2 ^ 256 + Joins.total L n X q d h M (Joins.summed L n b X q d h M)
/-- The steps of met, and then the walk. -/
def walker {O : Type} {RO : O → Type} : Layer Unit (Two RO (Tools.Secret.Ans J.late (S := J.late.Name) (D := J.late.Hist))) Prop Unit RO
    ((B ⊕ Digest × B) × (B ⊕ Digest × B)) :=
  behind (keeps (Tools.Secret.dist J.late)) (fun _ => none) fun r => found W H fun h => ∃ x, r.2 x ≠ none ∧ Reads h x
/-- **The two solvers against H are named layers**, with the counts of the solvers whose places they take. -/
def Solvers : Prop := Always fun _ N _ _ J _ W H _ loads Q L n _ κ σ _ _ _ party G =>
  let F₀ := OnKem.half party G; let x₀ : J.Plain := .inr (0, 0, .stored J.late.neN.default); let m := 2 ^ 14 + 8 * N
  (∀ (E : Evaluator) (F : Primitives E), let w := 2 ^ 15 + 4 * Q + 6 * N
    Is (((Quantum.Solvers.real loads F Q L n party G).comp Quantum.Solvers.reader).comp (walker W H))
      (fun (A : Game.Adversary J loads F Q κ σ) _ => found W H <$> met (Drawer.reader (Game.real L n party G A))) Claim.mark (fun _ => true) 0 w 0 ∧
    Is ((Quantum.Solvers.reading J loads F Q L n _).comp (Quantum.Solvers.toClash party F₀ J.flat x₀ (found W H ∘ served)))
      (fun (A : Game.Adversary J loads F Q κ σ) _ => found W H <$> served <$>
        Crossed.toClash (π := J.plan) J.flat (Crossed.apart (Crossed.judged party F₀ (Game.reading L n A))) x₀) Claim.mark Sum.isLeft 0 w m) ∧
  ∀ (O α : Type) (RO : O → Type) (F : Keygen.Joins.Later O RO J.late.Hist α) ρ, Joins.Answers F ρ → ∀ k l,
    let p := Joins.Paced F ρ k l; let w := 2 ^ 15 + 6 * N + 2 * k
    Joins.Codes p (((Joins.Layers.real loads F ρ Q L n party G).comp Quantum.Solvers.reader).comp (walker W H))
      (fun (A : Joins.Adversary J loads F ρ Q κ σ) _ => found W H <$> met (Drawer.reader (Joins.real L n party G A))) Joins.mark (fun _ => true) 0 w l 0 ∧
    Joins.Codes p ((Joins.Layers.reading loads F ρ Q L n _).comp (Quantum.Solvers.toClash party F₀ J.flat x₀ (found W H ∘ served)))
      (fun (A : Joins.Adversary J loads F ρ Q κ σ) _ => found W H <$> served <$>
        Crossed.toClash (π := J.plan) J.flat (Crossed.apart (Crossed.judged party F₀ (Joins.reading L n A))) x₀) Joins.mark Sum.isLeft 0 w l m
/-- Witness and control. At each size some format forms each history whose first reply carries the nonces of its name, one of them honest, and
whose other replies leave the fields of nonces and handles empty. For each H some model hash is its digest, and two inputs that differ in a later
field of nonces have one digest. Its bytes are not the specified ones. -/
def Met : Prop := ∀ T N C R, let G := Program.setup T N C R; let Reply := Moulin.Engine.Common G ⊕ Links.Part
  ∃ f : Format (Name G) Reply (Name G ⊕ Reply), (∀ s, f.Named s) ∧
    (∀ s (r : Moulin.Engine.Common G) (l : List Reply), (∃ j k, s.2 j = .inl k) → (∀ r, .inl r ∈ l → r.nonces = (fun _ => .inr 0) ∧ r.handle = 0) →
      f.Shaped s (l ++ [.inl { r with nonces := s.2, handle := 0 }])) ∧
    ∀ H, ∃ J : Links.Joint G, J.late.hash = f.hash H ∧ ∀ d (r : Moulin.Engine.Common G),
      let y (k : ℕ) : Name G ⊕ Digest × Reply := .inr (d, .inl { r with nonces := fun _ => .inr k }); J.late.hash (y 0) = J.late.hash (y 1)
end Graupel.Keygen.Quantum.Bytes
