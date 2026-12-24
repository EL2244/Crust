import Graupel.Statement.Strong.Release.Points
import Graupel.Turns.Keys.Strong.Statement.Lists
/-! # After key generation: the strong and one-more forms of Graupel, whole and on request

The goals are those of Graupel/Statement/Strong/Release, by points and by one more, in the game with stages of
Keys/Statement/Graupel, at its three counts. The bounds are those of that file plus the advantage against MSIS, over other
reductions, at 11 more calls of the hash for each listed signature by points and 7 by one more. The premises, caps and limits
are those of Keys/Statement/Stages and Graupel, and the limits of the two notions are those of Points and Claim in the folder
named above. For the whole form by points, Graupel/Statement/Tamper/Strong and IdealKeygen/Strong have bounds of the same
form in their own games. This file adds the one-more form and the response on request. For lists of up to 2 ^ 61 signatures
the figures are those of Keys/Statement/Graupel to one decimal (computed). On request the locks stand for the last message,
so an attempt excuses its point also if no share of z has left.

Not covered: marks by the commitment hash, random functions in place of the PRF, seeds from one coin, seeded dealers, and all that these
files leave out. No claim derives the one-more form from the form by points. -/
noncomputable section
namespace Graupel.Turns.Keys.Strong.Plain
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Proof.Solver (Lifts capped served)
open Graupel.Tamper (Change any refusal)
open Graupel.Tamper.Release (Test Opens entries)
open Graupel.IdealKeygen (fill fillState below)
open Graupel.Release.Marks (Mark pointGoal moreGoal beyondGoal)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The game -/
/-- The record of the last messages that meet the test, each with the hash that its party picked. -/
def noting (test : Test E) : Noting (scheme F T N) Mark := fun κ g x r => Release.Marks.marked F T N g (entries F T N test κ g x r)
abbrev Caller (α : Type) := Player o (scheme F T N) Change α
abbrev Aim (α : Type) := List Mark → Goal (scheme F T N) α
def goal : Form → Aim F T N Graupel.Many | .points => pointGoal F T N | .more => moreGoal F T N
/-- The chance that A reaches the goal win, whole and with the response on request. -/
def chance (test : Test E) (win : Aim F T N α) : Caller F T N o α → ℝ := (graupel F T N C).chance o C (model F T N) (noting F T N test) win
def chanceHeld (test : Test E) (win : Aim F T N α) := let W := Graupel.OnRequest.rule F T N
  ((graupel F T N C).held W).chance o C (Graupel.OnRequest.model F T N) (Noting.held W (noting F T N test)) fun l => W.goal (win l)
abbrev relay := Keys.relay (graupel F T N C) o (Graupel.OnRequest.rule F T N) (α := Graupel.Many)

/-! ## The reductions -/
/-- The reductions to the PRF and to the hash play the whole game. -/
def toPrf (win : Aim F T N α) := let L := Graupel.toPrf F T N .opened C
  (graupel F T N C).playing o C L.ν (fun z => call (Sum.inr z)) () L.host (noting F T N Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via fun z => call (Sum.inr z)) false
def toCollision := let L := Graupel.toCollision F T N C
  (graupel F T N C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) [] L.host (noting F T N Opens) (fun a _ g => L.last a g) none
/-- The layers of IdealKeygen/Layers down to the ideal signer, for each origin. -/
def toWide := IdealKeygen.relayed (D := o.Choice) (Tamper.toWide F T N C) (onBelow Move.isOracle) (IdealKeygen.refusal F T N)
  IdealKeygen.hide id fun (b : Halves) s => (s.1, ⟨{ s.2.log with pub := fill b s.2.log.pub }, fun i => fillState b (s.2.state i), s.2.numbers⟩)
def control := IdealKeygen.relayed (D := o.Choice) (Tamper.control F T N C) (onBelow Wide.Call.isOra) any id id
  fun (b : Halves) s => (s.1, below b s.2.1, s.2.2)
def toHanded := IdealKeygen.relayed (D := o.Choice) (Tamper.toHanded F T N C) (onBelow Wide.Op.isOra) any id id
  fun (b : Halves) s => (s.1, below b s.2.1, s.2.2)
variable (E) in
def toHeld := IdealKeygen.relayed (D := o.Choice) (Tamper.toHeld E T N C) (onBelow Up.Held.Ask.isOra) any id id
  fun (b : Halves) s => (s.1, ⟨below b s.2.T, s.2.d, s.2.y⟩)
variable (E) in
def toSign := IdealKeygen.relayed (D := o.Choice) (Tamper.Release.toSign E T N C) (onBelow Up.Held.Call.isOra) any id id
  fun (b : Halves) s => (s.1, below b s.2.1, s.2.2)
/-- The first layers, and the reduction to MSIS, whose dealer is that of the game for the given seed of the matrix. -/
def packs (n : ℕ) := packing Change (scheme F T N) o call n
def sifts (n : ℕ) := sifting Change (scheme F T N) o call n
def msis (n : ℕ) := toMsis o call n C (model F T N) (fun ρ => { graupel F T N C with deal := do
    let κ ← keysAt ρ; let a ← sample (unif (Fin (T - 1) → RQ)); let K ← sample (unif (Party × Party → Key))
    pure (κ, fun i => (⟨Release.dealt F T N κ a K i, fun _ => .idle, fun _ => none⟩ : State E), ()) }) OneMore.planted
abbrev Above (β I : Type) {Q : Type} (R : Q → Type) (γ : Type) := Layer (Given E) (Reply o (Moves F T N) Change) β I R γ
def first (n : ℕ) : Form → Above F T N o Graupel.Many (Given E) (Reply o (Moves F T N) Change) (Forgery types)
  | .points => (sifts F T N o n).comp (packs F T N o n) | .more => packs F T N o n
def solver (n : ℕ) : Form → Above F T N o Graupel.Many (Rho × Mat) (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq)
  | .points => (sifts F T N o n).comp (msis F T N o C n) | .more => msis F T N o C n
section
variable (P : Above F T N o α (Given E) (Reply o (Moves F T N) Change) (Forgery types))
/-- Below the first layer P: down to the ideal signer, with a uniform table, and with fresh blocks. -/
def central := ((((P.comp (toWide F T N o C)).comp (control F T N o C)).comp (toHanded F T N o C)).comp (toHeld E T N o C)).comp
  (toSign E T N o C)
def tableless := (central F T N o C P).comp (WithTokens.toCore o)
def freshBlocks := (tableless F T N o C P).comp (WithTokens.toInner o)
/-- The solvers below P. No output is a win by itself. -/
def keyed := P.comp (toPrf F T N o C (beyondGoal F T N))
def colliding := P.comp (toCollision F T N o C)
def opening := (central F T N o C P).comp (toOpening (fun _ => False) o)
def circling := (central F T N o C P).comp (toCircular (fun _ => False) o)
def generating := (tableless F T N o C P).comp (toBlocks o fun _ => False)
def locking (m : Fin 5) := ((freshBlocks F T N o C P).comp (toLock o fun _ => False)).comp (Lock.reduction (Sign.setup caps engine) m)
def forging := (freshBlocks F T N o C P).comp (toForger o)
variable (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (A : Caller F T N o α)
set_option exponentiation.threshold 600 in
/-- A bound f on the terms below P, with x at the reduction to the generator and y at the forger. -/
def terms' (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  f (advantage (prf F) ((keyed F T N o C P).run A ()) + collision F ((colliding F T N o C P).run A ()))
    (advantage (WithTokens.openingLwe o) ((opening F T N o C P).run A ()) + advantage (WithTokens.circular o) ((circling F T N o C P).run A ()) +
      x ((generating F T N o C P).run A ()) + ∑ m, advantage lockLwe ((locking F T N o C P m).run A ()))
    (2 ^ (1.21 : ℝ) * y ((forging F T N o C P).run A))
end
/-- The advantage against MSIS, plus the bound f on the other terms. -/
def limit (form : Form) (n : ℕ) (x : Generator.Blocks.Teller → ℝ) (y : Ladder.KeyOnly .rom → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (A : Caller F T N o Graupel.Many) : ℝ :=
  World.rom.msis65 ((solver F T N o C n form).run A) + terms' F T N o C (first F T N o n form) x y A f

/-! ## The claims -/
/-- The relay has the chance of A, with no more oracle calls or messages and no longer list. -/
def Relays : Prop := ∀ (E : Evaluator) (F : Primitives E) T N o C A,
  (∀ form test, chanceHeld F T N o C test (goal F T N form) A = chance F T N o C test (goal F T N form) ((relay F T N o C).run A)) ∧
  (∀ qH M, BoundedHeld o _ A qH M → Bounded o ((relay F T N o C).run A) qH M) ∧
  ∀ n, (∀ i, Leaves (·.2.2.length ≤ n) (A i)) → ∀ i, Leaves (·.2.2.length ≤ n) ((relay F T N o C).run A i)
/-- Against a classical adversary that lists at most n signatures, whole and on request. -/
def Unforgeable : Prop := ∀ (form : Form) (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ classicalTerms,
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (qH M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → o.Correct E ε →
  let f := Graupel.bound (calls (qH + form.calls * n) M) (c.error ε)
  (∀ A, Bounded o A qH M → (∀ i, Leaves (·.2.2.length ≤ n) (A i)) →
    chance F T N o C c.test (goal F T N form) A ≤ limit F T N o C form n x y f A) ∧
  ∀ A, BoundedHeld o _ A qH M → (∀ i, Leaves (·.2.2.length ≤ n) (A i)) →
    chanceHeld F T N o C c.test (goal F T N form) A ≤ limit F T N o C form n x y f ((relay F T N o C).run A)
abbrev Attacker := Quantum.Attacker (Given E) _ (Reply o (Moves F T N) Change) Graupel.Many
/-- The same in the quantum random oracle model, with the terms of the classical shadow. On request the terms are read at the
shadow of the quantum program that runs B under the relay, within the same caps and count of messages. -/
def QuantumUnforgeable : Prop := ∀ (form : Form) (o : Origin) (c : Count), ∀ x ∈ generatorTerms, ∀ y ∈ keyTerms,
  ∀ (E : Evaluator) (F : Primitives E) (T N : ℕ) (C : Finset Party) (ε : ℝ) (q d h M n : ℕ),
  T ≤ N → N ≤ 128 → #C < T → 0 ≤ ε → o.Correct E ε →
  let f := quantumBound (d * q + calls (q + (h + form.calls * n)) M) (c.error ε)
  (∀ B : Attacker F T N o, B.Caps (isOracle o) 1 q d h →
    (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M ∧ Leaves (·.2.2.length ≤ n) (B.shadow i)) →
    chance F T N o C c.test (goal F T N form) B.shadow ≤ limit F T N o C form n x y f B.shadow) ∧
  ∀ B : Quantum.Attacker _ _ (Reply o (Move.Reply (S := (Graupel.OnRequest.rule F T N).scheme)) Change) Graupel.Many,
    B.Caps (isOracle o) 1 q d h → (∀ i, Leaves (·.2.2.length ≤ n) (B.shadow i) ∧
      Law.Calls (Sum.elim (Sum.elim (Graupel.OnRequest.rule F T N).isMessage fun _ => true) fun _ => true) (B.shadow i) M) →
    let B' := B.inside (relay F T N o C)
    (B'.Caps (isOracle o) 1 q d h ∧ ∀ i, Law.Calls (!isOracle o ·) (B'.shadow i) M) ∧
    chanceHeld F T N o C c.test (goal F T N form) B.shadow ≤ limit F T N o C form n x y f B'.shadow
/-- The calls of the reductions. Lean counts no gates, time or memory. The uncounted work is that of
Graupel/Statement/Strong/Release/Costs and of the two origins. -/
def Costs : Prop := ∀ (form : Form) (E : Evaluator) (F : Primitives E) T N (o : Origin) (C : Finset Party)
  (A : Caller F T N o Graupel.Many) (qH M n : ℕ), Bounded o A qH M → let P := first F T N o n form
  (∀ a, Asks ((solver F T N o C n form).run A a) 0) ∧ Asks ((keyed F T N o C P).run A ()) (2 ^ 14 * (M + 2)) ∧
  Asks ((opening F T N o C P).run A ()) 1 ∧ Asks ((circling F T N o C P).run A ()) 1 ∧ Asks ((generating F T N o C P).run A ()) (2 ^ 64) ∧
  (∀ m, Asks ((locking F T N o C P m).run A ()) (2 ^ 60 * 768 * 64)) ∧
  Standard.Few (forging F T N o C P) (generating F T N o C P) A (qH + (2 ^ 23 * (M + 2) + 2 * form.calls * n)) ∧
  ∀ i, Asks ((forging F T N o C P).run A i) (qH + (2 ^ 23 * (M + 2) + 2 * form.calls * n))
/-- The counts of each reduction as a quantum program. -/
def Lifted : Prop := ∀ (form : Form) (E : Evaluator) (F : Primitives E) T N o C (B : Attacker F T N o) (q d h M n : ℕ),
  B.Caps (isOracle o) 1 q d h → (∀ i, Law.Calls (!isOracle o ·) (B.shadow i) M) →
  let P := first F T N o n form; let own := 2 ^ 23 * (M + 2) + 2 * form.calls * n
  let Row {I Q α : Type} {R : Q → Type} (L : Above F T N o Graupel.Many I R α) (mark : Bool) (k m : ℕ) : Prop :=
    ∀ a, Lifts L (fun _ => mark) B a k q d (own + k * h) m
  (Row (solver F T N o C n form) false 1 0 ∧ Row (keyed F T N o C P) false 1 (2 ^ 14 * (M + 2)) ∧ Row (colliding F T N o C P) false 1 0 ∧
    Row (opening F T N o C P) false 2 1 ∧ Row (circling F T N o C P) false 2 1 ∧ Row (generating F T N o C P) false 2 (2 ^ 64) ∧
    (∀ m, Row (locking F T N o C P m) false 2 (2 ^ 60 * 768 * 64)) ∧ Row (forging F T N o C P) true 2 0 ∧
    ∀ a k m, (capped (served (forging F T N o C P) B) (fun _ => true) a k m).Meets (fun _ => false)
      (Law.Calls (onBelow fun _ => true) · 1) q d 0) ∧
  Standard.Solved (forging F T N o C P) (generating F T N o C P) B q d (own + 2 * h)
end Graupel.Turns.Keys.Strong.Plain
