import Graupel.Keygen.Joins.Statement.Flat
import Graupel.Keygen.Joins.Statement.Resharing
import Graupel.Keygen.Joins.Statement.Turns
import Graupel.Keygen.Joins.Witness.Spec
/-! # The forms as later games can be won, and their new rules do work

A forger with unbounded time wins each form once parties have stored one table whose key has a short solution, at both counts. It makes
four calls of the hash and sends no message. So the relays of Spec and OwnSpec, followed by this forger, win the joined games. No claim
here runs a step of signing or a move of the key, so none shows a signature, a release or a new share after key generation, and none tells
the two counts apart. The controls read the first moves after the stores alone. Two claims show that the games with plain signing
in Graupel.Keygen.Whole and Links.Statement.Wire are cases of the new games, at the count by answered attempts. -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Common.Threshold
open Turns
variable {D α : Type}

/-! ## The forger -/
/-- Finds a short solution for the key by search, and signs with the nonce 0. -/
def zero {Q : Type} {R : Q → Type} (H : Bytes → Prog Q R Out) (pk : PK) (msg : Bytes) : Prog Q R Sig := do
  let ct := take 48 (← H ((← digest H pk msg) ++ w1Encode 0))
  pure ⟨ct, scale (sampleInBall (← H ct)) (epsilon (Graupel.Control.Opens pk)), fun _ => false⟩
/-- This signature under the hash of signing, in the output that out forms. -/
def forger (F : After D α) (msg : Bytes) (out : PK → Sig → α) (t : Table) : Closer F :=
  out t.pk <$> zero (fun x => call (Sum.inr (Oracle.H x))) t.pk msg
/-- The forger wins. -/
def Wins (F : After D α) (msg : Bytes) (out : PK → Sig → α) : Prop := Sure F (forger F msg out)
/-- The flat form has a hash of its own, which a move of the later game reaches. -/
def flatForger {E : Flat.Evaluator} (F : Flat.Primitives E) (T N : ℕ) (C : Finset Party) (msg : Bytes) (t : Table) :
    Closer (Flat.Tamper.Joins.later F T N C D) := (⟨⟨t.pk, Flat.committee T N⟩, msg, ·⟩) <$>
  zero (fun x => call (Sum.inl (Sum.inr (Sum.inl (Flat.Top.inner (.inl (.H x))))))) t.pk msg

/-! ## Witnesses -/
/-- Both forgers make four calls of oracles and no other move. -/
def Four : Prop := ∀ (D : Type) msg, (∀ (α : Type) (F : After D α) out, Few (forger F msg out) 4 0) ∧
  ∀ (E : Flat.Evaluator) (F : Flat.Primitives E) T N C, Few (flatForger (D := D) F T N C msg) 4 0
/-- Graupel, whole and on request: a plain forgery, and a list of one by points and by one more. -/
def SigningWon : Prop := ∀ (c : Count) (E : Evaluator) (F : Primitives E) T N (C : Finset Party) (D : Type) msg, #C < T →
  let W := OnRequest.rule F T N; let h (pk : PK) : Threshold.Holding types := ⟨pk, committee T N⟩
  Wins ((plain F T N C).later T N C c D) msg (fun pk σ => ⟨h pk, msg, σ⟩) ∧
  Wins (((plain F T N C).held W).later T N C c D) msg (fun pk σ => ⟨h pk, msg, σ⟩) ∧ ∀ form n, 0 < n →
    Wins ((lists F T N C form n).later T N C c D) msg (fun pk σ => (h pk, msg, [σ])) ∧
    Wins (((lists F T N C form n).held W).later T N C c D) msg fun pk σ => (h pk, msg, [σ])
/-- Form 0, in the same cases. -/
def CrewsWon : Prop := ∀ (c : Count) (E : Evaluator) (F : Crew.Primitives E) (Z : Crew.Sizes) (C : Finset Party) (D : Type) msg,
  #C ≤ Z.f → Z.f + 1 ≤ Z.T → let W := Crew.Held.rule F Z; let t := Z.f + 1
  Wins ((crews C F Z).later t Z.N C c D) msg (fun pk σ => ⟨Crew.holding Z pk, msg, σ⟩) ∧
  Wins (((crews C F Z).held W).later t Z.N C c D) msg (fun pk σ => ⟨Crew.holding Z pk, msg, σ⟩) ∧ ∀ form n, 0 < n →
    Wins ((crewLists C F Z form n).later t Z.N C c D) msg (fun pk σ => (Crew.holding Z pk, msg, [σ])) ∧
    Wins (((crewLists C F Z form n).held W).later t Z.N C c D) msg fun pk σ => (Crew.holding Z pk, msg, [σ])
/-- Tokens. -/
def TokensWon : Prop := ∀ (c : Count) (E : Evaluator) (F : Turns.Whole.Primitives E) (Z : Turns.Whole.Sizes) (C : Finset Party) (D : Type) msg,
  #C ≤ Z.f → Z.f + 1 ≤ Z.T → let t := Z.f + 1; let h := Crew.holding Z.toSizes
  Wins ((tokens C F Z (Turns.Whole.Pass.goal F Z) id).later t Z.N C c D) msg (fun pk σ => ⟨h pk, msg, σ⟩) ∧
  ∀ (form : Keys.Strong.Form) n, 0 < n → Wins ((tokens C F Z (form.goal F Z) (first n)).later t Z.N C c D) msg fun pk σ => (h pk, msg, [σ])
/-- The flat form. -/
def FlatWon : Prop := ∀ (E : Flat.Evaluator) (F : Flat.Primitives E) T N (C : Finset Party) (D : Type) msg, #C < T →
  Sure (Flat.Tamper.Joins.later F T N C D) (flatForger F T N C msg)
/-- Signing and resharing. -/
def ResharingWon : Prop := ∀ (c : Count) (E : Evaluator) (L : Reshare.Line) (kem : Reshare.Kem) (F : Reshare.Prims E L kem.CT) C Λ msg,
  #(Reshare.bad C 0) < L.t 0 →
  Wins (Reshare.Joins.later F C Λ c Reshare.Joins.plainGoal id) msg (fun pk σ => ⟨⟨pk, Reshare.committee 0⟩, msg, σ⟩) ∧ ∀ n, 0 < n →
    Wins (Reshare.Joins.later F C Λ c Reshare.Strong.pointGoal (first n)) msg fun pk σ => (⟨pk, Reshare.committee 0⟩, msg, [σ])

/-! ## Controls -/
variable {O : Type} {RO : O → Type}
/-- After the stores l from the state s, the move x gets the reply r and changes nothing. -/
def Idle (F : Later O RO D α) (s : F.S) (l : List (Stored D)) (x : F.Q) (r : F.R x) : Prop :=
  F.answer x (l.foldr F.store s) = pure (r, l.foldr F.store s)
/-- Two stores of different tables win, whatever the output is. -/
def Split (F : After D α) : Prop := ∀ y y' : Stored D, y.secrets.table ≠ y'.secrets.table → ∀ a g,
  ∀ b ∈ (fixed g (F.last a (F.store y' (F.store y F.init)))).support, b
/-- **A party refuses each step before its store, and two tables win**, in each form with stages. -/
def FormRules : Prop := ∀ (E : Evaluator) (Aux Mark O X Y α D : Type) (RO : O → Type) (S : Scheme (Keys.terms Aux Mark) O RO)
  (P : Form E S X Y α) T N C c, Split (P.later T N C c D) ∧ ∀ (l : List (Stored D)) i run x, (∀ y ∈ l, y.secrets.id ≠ i) →
    Idle (P.signing T N C c D) (P.signing T N C c D).init l (.inl (i, run, x)) none
/-- The same in the flat form. -/
def FlatRules : Prop := ∀ (E : Flat.Evaluator) (F : Flat.Primitives E) T N C (D : Type), let G := Flat.Tamper.Joins.signing F T N C D
  Split (Flat.Tamper.Joins.later F T N C D) ∧ ∀ (l : List (Stored D)) i run x, (∀ y ∈ l, y.secrets.id ≠ i) → Idle G G.init l (.inl (i, run, x)) none
/-- The same across resharing, for all keys of the machines. Before the first store no machine of any committee takes a step. -/
def ResharingRules : Prop := ∀ (E : Evaluator) (L : Reshare.Line) (kem : Reshare.Kem) (F : Reshare.Prims E L kem.CT) C Λ c (α : Type) win
  (out : α → α), let G := Reshare.Joins.moving F C Λ c win out
  Split (Reshare.Joins.later F C Λ c win out) ∧ ∀ k run x, let s := Reshare.Joins.Board.first F C k
    (∀ (l : List (Stored Λ.Hist)) i, (∀ y ∈ l, y.secrets.id ≠ i) → Idle G s l (.inl ((0, i), run, x)) none) ∧ ∀ m, Idle G s [] (.inl (m, run, x)) none
/-- **The term for the first handle is 0** if no value of the hash of key generation is a handle of resharing. -/
def NoClash : Prop := ∀ (E : Evaluator) (L : Reshare.Line) (kem : Reshare.Kem) (F : Reshare.Prims E L kem.CT) C (Λ : Links.Tools) c (α : Type) win
  (out : α → α) (B : Ideal.Adversary (Reshare.Joins.later F C Λ c win out)), (∀ x v l, Λ.hash x ≠ F.hash (.inr (.handle v l))) →
  Reshare.Joins.clash B = 0
/-- An adversary of Graupel.Keygen.Links.Statement.Wire, with its calls under their new names. -/
def renamed {E : Evaluator} {F : Primitives E} {Λ : Links.Tools} {T N C loads} (A : Links.Adversary Λ T N C loads F) :
    Links.Joins.Adversary Λ T N C loads ((plain F T N C).later T N C .answered Λ.Hist) := fun _ => (A ()).via fun
  | .inl (.inl (.oracle z)) => .ask (.inl (.inr (.inl (.inl z)))) .ret
  | .inl (.inl (.step i run x)) => .ask (.inl (.inl (.inl (i, run, x)))) .ret
  | .inl (.inl (.corrupt _)) => pure none
  | .inl (.inl (.ideal _ x)) => x.elim
  | .inl (.inr (.inl z)) => .ask (.inl (.inr (.inl (.inr z)))) .ret
  | .inl (.inr (.inr (.inl x))) => .ask (.inl (.inr (.inr (.inl x)))) .ret
  | .inl (.inr (.inr (.inr x))) => .ask (.inl (.inr (.inr (.inr x)))) .ret
  | .inr σ => .ask (.inr σ) .ret
/-- **The game on real messages with plain signing is a case.** Each adversary of that game wins the new one at least as often. -/
def Contains : Prop := ∀ (E : Evaluator) (F : Primitives E) (Λ : Links.Tools) T N C loads (A : Links.Adversary Λ T N C loads F),
  (Links.wire Λ T N C loads F).chance N C A ≤ (Links.Joins.wire Λ T N C loads _).chance N C (renamed A)
/-- An adversary of Graupel.Keygen.Whole.Statement.Game, with its calls under their new names. -/
def renamedWhole {E : Evaluator} {F : Primitives E} {T N C loads} (A : Keygen.Whole.Adversary T N C loads F) :
    Keygen.Whole.Joins.Adversary T N C loads ((plain F T N C).later T N C .answered Unit) := fun _ => (A ()).via fun
  | .inl (.inl (.oracle z)) => .ask (.inl (.inr (.inl (.inl z)))) .ret
  | .inl (.inl (.step i run x)) => .ask (.inl (.inl (.inl (i, run, x)))) .ret
  | .inl (.inl (.corrupt _)) => pure none
  | .inl (.inl (.ideal _ x)) => x.elim
  | .inl (.inr (.inl z)) => .ask (.inl (.inr (.inl (.inr z)))) .ret
  | .inl (.inr (.inr (i, r))) => .ask (.inl (.inr (.inr (i, r, ())))) .ret
  | .inr σ => .ask (.inr σ) .ret
/-- **So is the game over ideal channels.** -/
def ContainsWhole : Prop := ∀ (E : Evaluator) (F : Primitives E) T N C loads (A : Keygen.Whole.Adversary T N C loads F),
  Keygen.Whole.forge T N C loads F A ≤ Keygen.Whole.Joins.forge T N C loads _ (renamedWhole A)
def FormsWon : Prop := Four ∧ SigningWon ∧ CrewsWon ∧ TokensWon ∧ FlatWon ∧ ResharingWon ∧ Contains ∧ ContainsWhole
def FormsControls : Prop := FormRules ∧ FlatRules ∧ ResharingRules ∧ NoClash
end Graupel.Keygen.Joins.Control
