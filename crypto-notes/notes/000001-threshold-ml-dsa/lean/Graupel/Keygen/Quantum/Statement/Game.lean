import Graupel.Keygen.Quantum.Statement.Early
import Graupel.Keygen.Links.Statement.Own
/-! # All rounds on real messages, with G as a random oracle of the game

The game of Links.Statement.Own keeps the engine's tables of G in its state and fills them as they are read. Here the same code calls G
as an oracle, so that a call in superposition has a meaning. The definitions repeat those of MoulinUnaided.Statement.EngineApart and of Own,
and they call the same steps wherever G is not read. The claim Ties says that the two games have one chance for every program. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Finset Function Common Common.Threshold Common.Channels Whole Links
open Moulin.Engine (Setup Face After Rules Crs Top)
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rest rules)
open Links.Cut (session)

/-! ## The network of rounds 0 to 22 -/
section
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
/-- A call of G for a whole value or for one part. -/
abbrev Hashing (Γ : Suite G) := Tosses.Hash Γ.plan ⊕ Small Γ
abbrev Hashing.Ans (Γ : Suite G) : Hashing Γ → Type := Two (Tosses.Hash.Ans Γ.plan) Small.Ans
/-- What G returns: a uniform element of a finite type, which for a seed is a grid of coefficients. -/
abbrev Raw : Tosses.Hash Γ.plan → Type | .commit .. => Γ.plan.Fp × Γ.plan.W | .toss .. => Γ.plan.V | .crs _ => Early.Grid
def Raw.law : (x : Tosses.Hash Γ.plan) → PMF (Raw x) | .commit .. => unif _ | .toss .. => Γ.plan.μ | .crs _ => unif _
def Raw.value : (x : Tosses.Hash Γ.plan) → Raw x → x.Ans | .commit .. => id | .toss .. => id | .crs _ => Early.Grid.matrices
abbrev Lines (F : Face G) (Γ : Suite G) := Prog ((Top F ⊕ Read G) ⊕ Hashing Γ) (Two (Two (Top.Reply F) fun _ => Wide.Ans Γ) (Hashing.Ans Γ))
def ground : (x : (Op F ⊕ Prim Γ) ⊕ Small Γ) → EngineWire.Held Γ → Lines F Γ (Asked F Γ x × EngineWire.Held Γ)
  | .inl (.inr (.toss x)), z => (fun r => (r.1, z.1, (z.2.1.1, r.2), z.2.2)) <$>
      (Tosses.Lifted.real x z.2.1.2).via fun y => .ask (.inr (.inl y)) .ret
  | .inl x, z => (Named.ground ρ s (.inl x) z).via fun y => .ask (.inl y) .ret
  | .inr y, z => .ask (.inr (.inr y)) fun r => .ret (r, z)
def carried : (x : (Move F Γ ⊕ Small Γ) ⊕ Read G) → Desk G × EngineWire.Held Γ →
    Lines F Γ (Two (Asking F Γ) (fun _ => Wide.Ans Γ) x × Desk G × EngineWire.Held Γ)
  | .inl x, z => (fun r => (r.1.1, r.1.2, r.2)) <$> (wiring L s.W x z.1).serve (ground ρ s) z.2
  | .inr y, z => .ask (.inl (.inr y)) fun r => .ret (r, z)
def atop : (x : (Top F ⊕ Read G) ⊕ Hashing Γ) → K.σ →
    Named.Open K Γ (Two RX (Hashing.Ans Γ)) (Two (Two (Top.Reply F) fun _ => Wide.Ans Γ) (Hashing.Ans Γ) x × K.σ)
  | .inl x, k => Named.atop K x k
  | .inr y, k => .ask (.inr (.inl (.inr y))) fun r => .ret (r, k)
/-- The network answers one move. It leaves the further calls, the calls of G and all streams open. -/
def net : (x : (Move F Γ ⊕ Small Γ) ⊕ X) → EngineWire.Whole Γ × K.σ →
    Named.Open K Γ (Two RX (Hashing.Ans Γ)) (Two (Asking F Γ) RX x × EngineWire.Whole Γ × K.σ)
  | .inl x, t => (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$>
      ((Named.padding Φ x t.1.1).serve (carried ρ L s) t.1.2).serve (atop K) t.2
  | .inr y, t => .ask (.inr (.inl (.inl y))) fun r => .ret (r, t)
end

/-! ## The game -/
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {E : Evaluator} (F : Primitives E)
  (Q : ℕ) (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}
/-- The answers of Own.host, on this network. -/
def host (s : Crs (Program.setup T N C R)) : (x : (Move (J.face loads F Q) J.engine ⊕ Small J.engine) ⊕ X) → Own.State J loads F Q →
    Named.Open (Own.Later J loads F Q) J.engine (Two RX (Hashing.Ans J.engine)) (Two (Asking (J.face loads F Q) J.engine) RX x × Own.State J loads F Q)
  | .inl (.inl (.pass c v tags)), u => Own.host J loads F Q L n s (.inl (.inl (.pass c v tags))) u
  | .inl (.inl (.base (.inl (.name _)))), u => pure (some (), u)
  | .inl (.inl (.base (.inl (.within name (.inr (.inr (.inr (i, .begin ..)))))))), (u, p) => match p (name, i) with
    | some l => (fun r => (r.1, r.2, p)) <$> net J.wider (rules T N C R n) L s (Own.Later J loads F Q)
        (.inl (.inl (ordered J loads F Q name i (.begin name (closingReply :: l) (fun _ => some i) fun j =>
          if h : i.val < N ∧ j.val < N then u.1.2.2.2.1.1 (keyOf name ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)))) u
    | none => pure (some none, u, p)
  | x, (u, p) => (fun r => (r.1, r.2, p)) <$> net J.wider (rules T N C R n) L s (Own.Later J loads F Q) x u
/-- The random oracles that all may call: those of Links.Statement.Tools, and the engine's G. -/
abbrev Oracles := Links.Public ⊕ Tosses.Hash J.engine.plan
abbrev Oracles.Ans : Oracles J → Type := Two Links.Public.Ans Raw
def Oracles.law : (z : Oracles J) → PMF (Oracles.Ans J z) | .inl z => z.dist | .inr z => Raw.law z
/-- These oracles and the coins of honest parties. -/
abbrev Outer := Oracles J ⊕ J.late.Drawn J.late.Hist
abbrev Outer.Ans : Outer J → Type := Two (Oracles.Ans J) fun _ => Coins
def Outer.law : (z : Outer J) → PMF (Outer.Ans J z) | .inl z => Oracles.law J z | .inr _ => unif _
variable {J loads F Q}
/-- **The game of all rounds**, with the further calls and the streams of honest pairs left open. -/
def reading (A : Player J loads F Q RX) : Prog ((Outer J ⊕ X) ⊕ Bool × J.Plain) (Two (Two (Outer.Ans J) RX) fun _ => Broad) Prop :=
  (do let s ← constants
      let (a, t) ← (A ((), s)).serve (host J loads F Q L n s) ((Program.Fixed.start L s, (J.late.neN.default, []), []), fun _ => none)
      (· = true) <$> ((Own.Later J loads F Q).last a t.1.2).via fun y => .ask (.inl y) .ret :
    Named.Open (Own.Later J loads F Q) J.engine (Two RX (Hashing.Ans J.engine)) Prop).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl (.inl z)))) .ret
    | .inl (.inr (.inl y)) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
    | .inl (.inr (.inr y)) => .ask (.inl (.inl (.inr y))) .ret
    | .inr (.inl (.inl z)) => .ask (.inl (.inr z)) .ret
    | .inr (.inl (.inr (.inl y))) => .ask (.inl (.inl (.inl (.inr y)))) fun v => .ret (Raw.value y v)
    | .inr (.inl (.inr (.inr y))) => Early.part (fun x => .ask (.inl (.inl (.inl (.inr x)))) fun v => .ret (Raw.value x v)) y
    | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
variable (J loads F Q κ σ) in
abbrev Adversary := Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)
variable (A : Adversary J loads F Q κ σ)
/-- The game under the keys of pairs, with the coins left open. -/
def real : Prog (Outer J) (Outer.Ans J) Prop := Crossed.real party (OnKem.half party G) J.prf J.flat (reading L n A)
/-- **The chance of a forgery.** -/
def forgery : ℝ := (Env.random (Oracles.law J)).Pr (derived Φ (real L n party G A))
/-- The finder of a collision of the hash, as in Links.collisions. -/
def finder : Prog (Outer J) (Outer.Ans J) (Hashed (Program.setup T N C R) × Hashed (Program.setup T N C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 then h.choose
    else (.inr closingReply, .inr closingReply)) <$> Crossed.toClash (π := J.plan) J.flat
      (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A))) (.inr (0, 0, .stored J.late.neN.default))
/-- The terms of Own.keyTerms, on this game. -/
def keyTerms (M : ℕ) : ℝ := rootTerms Φ (real L n party G A) (.random (Oracles.law J)) M + Crossed.faults κ σ +
  Crossed.terms party (OnKem.half party G) J.prf J.flat (reading L n A) (.random (Outer.law J)) +
  Common.collision (.random (Outer.law J)) (fun y => pure (J.hash y)) (finder L n party G A)
/-- **This is the game of Own**, for every program. -/
def Ties : Prop := ∀ T N C R (J : Joint (Program.setup T N C R)) loads (E : Evaluator) (F : Primitives E) Q L n (K₀ : Type) (κ : Capsule K₀) σ
  [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G Φ (A : Adversary J loads F Q κ σ), forgery L n party G Φ A = Own.forgery L n party G A Φ
end Graupel.Keygen.Quantum.Game
