import Graupel.Keygen.Quantum.Joins.Statement.Late
import Graupel.Keygen.Quantum.Statement.Game
import Graupel.Keygen.Joins.Statement.Own
/-! # All rounds followed by any later game, with all random oracles as oracles of the game

The game of Graupel.Keygen.Joins.Statement.Own keeps the engine's tables of G and the table of the later game's further oracles in its state.
Here the same code calls them as oracles, so that a call in superposition has a meaning. The network is that of Game in the folder above. The
claim Ties says that the two games have one chance for every program. -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Common.Channels Whole Links _root_.Graupel.Keygen.Joins
open Moulin.Engine (Crs)
open MoulinUnaided MoulinUnaided.EngineWire
open Program (rules draw)
open Links.Cut (session)
open Links.Joins (face ordered Player)
variable {T N : ℕ} {C : Finset Party} {R : ℕ} (J : Joint (Program.setup T N C R)) (loads : Table → Prop) {O α : Type} {RO : O → Type}
  (F : Later O RO J.late.Hist α) (ρ : Routing O RO) (Q : ℕ) (L : Limits) (n : ℕ) {X K₀ : Type} {RX : X → Type}

/-! ## The later rounds, with the further oracles open -/
/-- Rounds 23 to 32 with the later game, as the engine's network reads them. -/
abbrev Closed := Links.Joins.Own.Later J loads (F.over ρ) Q
/-- The same, where fn answers all calls but the moves of the later game, and the later game calls its further oracles. The table in its state
is not read. -/
@[reducible] def opened (fn : (x : (face J loads (F.over ρ) Q).Q) → (Closed J loads F ρ Q).σ →
    Base J.late ((face J loads (F.over ρ) Q).R x × (Closed J loads F ρ Q).σ)) : Moulin.Engine.After (face J loads (F.over ρ) Q) α :=
  let K := Closed J loads F ρ Q
  let up {β : Type} (p : Base J.late β) : Prog (K.Z ⊕ ρ.Z) (Two K.V ρ.V) β := p.via fun z => .ask (.inl z) .ret
  let routed {β : Type} (p : Prog O RO β) : Prog (K.Z ⊕ ρ.Z) (Two K.V ρ.V) β := (p.via ρ.route).via fun
    | .inl z => .ask (.inl (.inl (.inl (.inl z)))) .ret | .inr z => .ask (.inr z) .ret
  { σ := K.σ, Z := K.Z ⊕ ρ.Z, V := Two K.V ρ.V, ν := laws K.ν ρ.ν, init := up K.init
    answer := fun
      | .inl (.later x), (((s, o, g, t), l), w) => (fun r => (r.1, ((s, o, r.2, t), l), w)) <$> routed (F.answer x g)
      | x, w => up (fn x w)
    enter := fun v e w => up (K.enter v e w)
    last := fun a w => (fun b => decide (w.1.1.2.1.isSome ∧ b ∨ Links.Joins.Twice N C w.1.2)) <$> routed (F.last a w.1.1.2.2.1) }
/-- With the functionality of the game, and with the written draw that the engine's solvers run. -/
abbrev later := opened J loads F ρ Q (Closed J loads F ρ Q).answer
abbrev drawn := opened J loads F ρ Q ((draw (Links.Joins.many J.late T N C loads (F.over ρ) Q) T N C R).after Program.layout).answer

/-! ## The game -/
/-- The answers of Links.Joins.Own.host, on the network of Game. -/
def host (s : Crs (Program.setup T N C R)) : (x : (Move (face J loads (F.over ρ) Q) J.engine ⊕ Small J.engine) ⊕ X) →
    Links.Joins.Own.State J loads (F.over ρ) Q → Named.Open (later J loads F ρ Q) J.engine (Two RX (Game.Hashing.Ans J.engine))
      (Two (Asking (face J loads (F.over ρ) Q) J.engine) RX x × Links.Joins.Own.State J loads (F.over ρ) Q)
  | .inl (.inl (.pass c v tags)), u => (Links.Joins.Own.host (RX := Two RX (Game.Hashing.Ans J.engine)) J loads (F.over ρ) Q L n s
      (.inl (.inl (.pass c v tags))) u).via fun
      | .inl z => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inr y) .ret
  | .inl (.inl (.base (.inl (.name _)))), u => pure (some (), u)
  | .inl (.inl (.base (.inl (.within name (.inr (.inr (.inr (i, .begin ..)))))))), (u, p) => match p (name, i) with
    | some l => (fun r => (r.1, r.2, p)) <$> Game.net J.wider (rules T N C R n) L s (later J loads F ρ Q)
        (.inl (.inl (ordered J loads (F.over ρ) Q name i (.begin name (closingReply :: l) (fun _ => some i) fun j =>
          if h : i.val < N ∧ j.val < N then u.1.2.2.2.1.1 (keyOf name ⟨i, h.1⟩ ⟨j, h.2⟩) ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)))) u
    | none => pure (some none, u, p)
  | x, (u, p) => (fun r => (r.1, r.2, p)) <$> Game.net J.wider (rules T N C R n) L s (later J loads F ρ Q) x u
/-- The random oracles: those of Game, which all may call, and the further oracles, which the adversary reaches only through moves of the later game. -/
abbrev Oracles := Game.Oracles J ⊕ ρ.Z
abbrev Oracles.Ans : Oracles J ρ → Type := Two (Game.Oracles.Ans J) ρ.V
def Oracles.law : (z : Oracles J ρ) → PMF (Oracles.Ans J ρ z) := laws (Game.Oracles.law J) ρ.ν
/-- These oracles and the coins of honest parties. -/
abbrev Outer := Oracles J ρ ⊕ J.late.Drawn J.late.Hist
abbrev Outer.Ans : Outer J ρ → Type := Two (Oracles.Ans J ρ) fun _ => Coins
def Outer.law : (z : Outer J ρ) → PMF (Outer.Ans J ρ z) | .inl z => Oracles.law J ρ z | .inr _ => unif _
variable (RX) in
/-- The game before its calls are named anew. -/
def code : _root_.Quantum.Code ((face J loads (F.over ρ) Q).I × Crs (Program.setup T N C R)) (Two (Asking (face J loads (F.over ρ) Q) J.engine) RX) α Unit
    (Two (later J loads F ρ Q).V (Two (Two RX (Game.Hashing.Ans J.engine)) fun _ : EngineWire.Read (Program.setup T N C R) => Wide.Ans J.engine)) Prop where
  σ := Crs (Program.setup T N C R) × Links.Joins.Own.State J loads (F.over ρ) Q
  first _ := (fun s => (((), s), s, (Program.Fixed.start L s, ((J.late.neN.default, none, (F.over ρ).init), []), []), fun _ => none)) <$> constants
  host x u := (fun r => (r.1, u.1, r.2)) <$> host J loads F ρ Q L n u.1 x u.2
  last a u := (· = true) <$> ((later J loads F ρ Q).last a u.2.1.2).via fun y => .ask (.inl y) .ret
variable {J loads F ρ Q}
/-- The new names of the calls. -/
def outward : (y : (later J loads F ρ Q).Z ⊕ (X ⊕ Game.Hashing J.engine) ⊕ EngineWire.Read (Program.setup T N C R)) →
    Prog ((Outer J ρ ⊕ X) ⊕ Bool × J.Plain) (Two (Two (Outer.Ans J ρ) RX) fun _ => Broad)
      (Two (later J loads F ρ Q).V (Two (Two RX (Game.Hashing.Ans J.engine)) fun _ => Wide.Ans J.engine) y)
  | .inl (.inl (.inl z)) => .ask (.inl (.inl (.inl (.inl (.inl z))))) .ret
  | .inl (.inl (.inr (.inl y))) => .ask (.inr (y.1.1 = some y.1.2.2, .inr y.2)) fun r => .ret r.2
  | .inl (.inl (.inr (.inr y))) => .ask (.inl (.inl (.inr y))) .ret
  | .inl (.inr z) => .ask (.inl (.inl (.inl (.inr z)))) .ret
  | .inr (.inl (.inl z)) => .ask (.inl (.inr z)) .ret
  | .inr (.inl (.inr (.inl y))) => .ask (.inl (.inl (.inl (.inl (.inr y))))) fun v => .ret (Game.Raw.value y v)
  | .inr (.inl (.inr (.inr y))) => Early.part (fun x => .ask (.inl (.inl (.inl (.inl (.inr x))))) fun v => .ret (Game.Raw.value x v)) y
  | .inr (.inr y) => .ask (.inr (y.1 = some (session y.2).2.2, .inl y.2)) fun r => .ret r.1
/-- **The game of all rounds**, with the further calls and the streams of honest pairs left open. -/
def reading (A : Player J loads (F.over ρ) Q RX) : Prog ((Outer J ρ ⊕ X) ⊕ Bool × J.Plain) (Two (Two (Outer.Ans J ρ) RX) fun _ => Broad) Prop :=
  ((code J loads F ρ Q L n RX).run A ()).via outward
variable {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key) (Φ : Rooted J.late)
variable (J loads F ρ Q κ σ) in
abbrev Adversary := Player J loads (F.over ρ) Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key)
variable (A : Adversary J loads F ρ Q κ σ)
/-- The game under the keys of pairs, with the coins left open. -/
def real : Prog (Outer J ρ) (Outer.Ans J ρ) Prop := Crossed.real party (OnKem.half party G) J.prf J.flat (reading L n A)
/-- **The chance of a win.** -/
def forgery : ℝ := (Env.random (Oracles.law J ρ)).Pr (derived Φ (real L n party G A))
/-- The finder of a collision of the hash, as in Links.collisions. -/
def finder : Prog (Outer J ρ) (Outer.Ans J ρ) (Hashed (Program.setup T N C R) × Hashed (Program.setup T N C R)) :=
  (fun x => if h : ∃ y : _ × _, Hashes J y.1 x.1 ∧ Hashes J y.2 x.2 ∧ y.1 ≠ y.2 ∧ J.hash y.1 = J.hash y.2 then h.choose
    else (.inr closingReply, .inr closingReply)) <$> Crossed.toClash (π := J.plan) J.flat
      (Crossed.apart (Crossed.judged party (OnKem.half party G) (reading L n A))) (.inr (0, 0, .stored J.late.neN.default))
/-- The terms of Links.Joins.Own.keyTerms, on this game. -/
def keyTerms (M : ℕ) : ℝ := rootTerms Φ (real L n party G A) (.random (Oracles.law J ρ)) M + Crossed.faults κ σ +
  Crossed.terms party (OnKem.half party G) J.prf J.flat (reading L n A) (.random (Outer.law J ρ)) +
  Common.collision (.random (Outer.law J ρ)) (fun y => pure (J.hash y)) (finder L n party G A)
abbrev Always (p : ∀ T N C R (J : Joint (Program.setup T N C R)) (_ : Table → Prop) (O α : Type) (RO : O → Type) (_ : Later O RO J.late.Hist α)
    (_ : Routing O RO) (_ : ℕ) (_ : Limits) (_ : ℕ) (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀]
    (_ : Fin σ.U → Fin N) (_ : K₀ → Written.Input (OnKem.format J) κ → Key) (_ : Rooted J.late), Prop) : Prop :=
  ∀ T N C R J loads O α RO F ρ Q L n K₀ κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G Φ,
    p T N C R J loads O α RO F ρ Q L n K₀ κ σ party G Φ
/-- **This is the game of Links.Joins.Own**, for every program and every later game. -/
def Ties : Prop := Always fun _ _ _ _ J loads _ _ _ F ρ Q L n _ κ σ _ _ _ party G Φ => ∀ A : Adversary J loads F ρ Q κ σ,
  forgery L n party G Φ A = Links.Joins.Own.forgery L n party G A Φ
end Graupel.Keygen.Quantum.Joins
