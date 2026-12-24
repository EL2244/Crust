import Quantum.Statement.Built
import Common.Prog
import Common.Oracle
/-! # Controls and small witnesses for the model of quantum adversaries

A control drops one hypothesis or lowers one count and shows that the named conclusion then fails. A witness meets the
hypotheses with a layer whose values change the law. The adversaries here keep multiples of basis vectors, so they gain nothing
from superposition; Quantum.Witness.Examples has those that do. No control here separates one layer from several at equal slots. -/
noncomputable section
namespace Quantum.More
open Classical Common Matrix
variable {Q α : Type} {R : Q → Type} {S : Regs}

/-! ## Parts -/
/-- K slots with inputs in X and one bit an answer. -/
abbrev reg (X : Type) [Fintype X] (K : ℕ) : Regs := { X := X, V := ZMod 2, W := Unit, K := K }
def point (z : S.Basis) : S.Basis → ℂ := fun y => if y = z then 1 else 0
def bit (r : Bool) : ZMod 2 := if r then 1 else 0
abbrev all (_ : Q) : Bool := true
/-- If some slot holds an answer other than 0, the outcome is 1 with chance t. Else it is 0. -/
def tilt (t : ℝ) : Tree S Q R Bool := .act 1 (fun o => diagonal fun z =>
  if ∃ i, z.2.1 i ≠ 0 then ((√(if o = 1 then t else 1 - t) : ℝ) : ℂ) else if o = 1 then 0 else 1) fun o => .ret (o = 1)
/-- One slot, one layer with the routine f, and then tilt t. -/
def reads (f : Prog Q R (ZMod 2)) (t : ℝ := 1) : Attacker Unit Q R Bool :=
  ⟨reg Unit 1, point (fun _ => (), 0, ()), fun _ => .layer Finset.univ (fun _ => f) (tilt t)⟩
abbrev Bits (Q : Type) := fun _ : Q => Bool
def one (x : Q) : Prog Q (Bits Q) (ZMod 2) := .ask x fun r => .ret (bit r)

/-! ## Controls for the norm: Real -/
/-- The conclusion of Real for an adversary that makes no call, at the sure event. -/
def Born (A : Attacker Unit Empty (Bits Empty) Bool) : Prop := ((fixed (fun x => x.elim) (A.shadow ())).toOuterMeasure
  {_a | True}).toReal = (A.tree ()).real (fun x => x.elim) (fun _ => 0) (fun _ => True) A.start
def NeedsNorm : Prop := let ψ := point (S := reg Unit 0) (Fin.elim0, Fin.elim0, ())
  mass ψ = 1 ∧ ¬ Born ⟨reg Unit 0, ψ, fun _ => .act 0 (fun _ => (2 : ℂ) • 1) fun _ => .ret true⟩
def NeedsUnit : Prop := let t : Tree (reg Unit 0) Empty (Bits Empty) Bool := .ret true
  t.Caps all (Once all fun _ => bit) 0 0 0 ∧ ¬ Born ⟨reg Unit 0, (2 : ℂ) • point (Fin.elim0, Fin.elim0, ()), fun _ => t⟩

/-! ## Controls for the counts: the rule Hide on a table of eight points -/
/-- The rule fails at the share 1/8 and at the values that HideOn of Quantum.Statement.Rules gives for these counts. -/
def Fails (A : Attacker Unit (Fin 8) (Bits _) Bool) (j q d h : ℝ) : Prop :=
  ¬ Hide.Resists (Hide.playerLaw all (A.shadow ())) (1 / 8) (2 * √(j * d * q * (1 / 8))) (h * (1 / 8))
/-- Calls the listed points until one answers true. -/
def scan : List Q → Prog Q (Bits Q) (ZMod 2)
  | [] => .ret 0
  | x :: l => .ask x fun r => if r then .ret 1 else scan l
/-- Eight slots hold the eight points. -/
def wide : Attacker Unit (Fin 8) (Bits _) Bool :=
  ⟨reg (Fin 8) 8, point (id, 0, ()), fun _ => .layer Finset.univ one (tilt 1)⟩
/-- Eight classical calls and no layer. -/
def slow : Attacker Unit (Fin 8) (Bits _) Bool :=
  ⟨reg Unit 0, point (Fin.elim0, Fin.elim0, ()), fun _ => after (scan (List.finRange 8)) fun v => .ret (v = 1)⟩
def NeedsSlots : Prop := wide.Caps all 1 8 1 0 ∧ Fails wide 1 1 1 0
def NeedsLayers : Prop := Fails wide 1 8 0 0
def NeedsDepth : Prop := (reads (scan (List.finRange 8))).Caps all 8 1 1 0 ∧ Fails (reads (scan (List.finRange 8))) 1 1 1 0
def NeedsCount : Prop := slow.Caps all 0 0 0 8 ∧ Fails slow 0 0 0 1

/-! ## Controls for Shadow and Unroll -/
/-- A relay that notes in its state that true was called, and shows the note. -/
def noting : Relay (Bits Bool) (Bits Empty) := ⟨Bool, Empty, Bits Empty, fun z => z.elim, false, fun x s => .ret (s, x || s)⟩
/-- A layer calls true, and then the adversary sends false. -/
def noted : Attacker Unit Bool (Bits _) Bool :=
  ⟨reg Unit 1, point (fun _ => (), 0, ()), fun _ => .layer Finset.univ (fun _ => one true) (.ask false .ret)⟩
/-- Shadow's equation fails here, also for laws. If true is a call of an oracle, only Pointwise fails. If true is a
message, Pointwise holds, and the routine is one that Caps refuses. -/
def NeedsPointwise : Prop := ¬ Same (noting.run (noted.shadow ())) (aside noting.ν ((noted.under noting).shadow ())) ∧
  noted.Caps id 1 1 1 0 ∧ Law.Pointwise (fun _ => false) (Sum.elim all all) 1 noting.answer ∧
  noted.Meets (fun _ => false) (fun _ => True) 1 1 0 ∧ ∀ j, ¬ noted.Caps (fun _ => false) j 1 1 0
/-- The conclusion of Unroll, with the clause Still on hosts if still holds, and for all hosts if not. -/
def Unrolled (still : Prop) (A : Attacker Unit Unit (Bits _) Bool) (enc : Unit → Bool → ZMod 2) (q d : ℕ) : Prop :=
  ∃ (B : Attacker Unit Unit (Bits _) Bool) (e : ZMod 2 ≃+ B.S.V), mass B.start = 1 ∧
    (∀ i, (B.tree i).Caps all (Once all fun x r => e (enc x r)) q d 0) ∧
    ∀ i (σ : Type) (host : Unit → σ → PMF (Bool × σ)) t, (still → Still all host) →
      lawWith host (B.shadow i) t = lawWith host (A.shadow i) t
/-- A layer on no slot, whose routine calls again if the first answer is true. -/
def again : Attacker Unit Unit (Bits _) Bool := ⟨reg Unit 1, point (fun _ => (), 0, ()), fun _ =>
  .layer ∅ (fun _ => .ask () fun r => if r then one () else .ret 0) (.ret true)⟩
def NeedsStill : Prop := again.Caps all 2 0 1 0 ∧ Function.Injective bit ∧ ¬ Unrolled False again (fun _ => bit) 0 4
def NeedsCode : Prop := (reads (one ())).Caps all 1 1 1 0 ∧ ¬ Unrolled True (reads (one ())) (fun _ _ => 0) 2 2

/-! ## Witnesses -/
/-- A program with coins plays an adversary whose chances are 16/25 and 0, as the oracle says. -/
def Played : Prop := let A := reads (one ()) (16 / 25)
  A.Usual all (fun _ => bit) 1 1 0 ∧ (A.Plays fun _ => .ask () fun r => .coin 24 fun i => .ret (r && i.1 < 16)) ∧
  fixed (fun _ => true) (A.shadow ()) true = 16 / 25 ∧ fixed (fun _ => false) (A.shadow ()) true = 0
/-- No program with coins plays an adversary with a chance that is not rational. -/
def Unplayed : Prop := let A := reads (one ()) (√2 / 2)
  A.Usual all (fun _ => bit) 1 1 0 ∧ ¬ ∃ c, A.Plays c
/-- A relay that reads a side oracle for the point at which it calls the game. -/
def picking : Relay (Bits Unit) (Bits Bool) :=
  ⟨Unit, Unit, Bits Unit, fun _ => unif Bool, (), fun _ s => .ask (.inr ()) fun z => .ask (.inl z) fun r => .ret (r, s)⟩
def Picked : Prop := let A := reads (one ()); let p := aside picking.ν ((A.under picking).shadow ())
  Law.Pointwise all (Sum.elim all all) 2 picking.answer ∧ ¬ Law.Pointwise all (Sum.elim all all) 1 picking.answer ∧
  A.Caps all 1 1 1 0 ∧ fixed id p true = 1 / 2 ∧ fixed (fun _ => false) p true = 0
/-- A reduction keeps a table of at most one set point. inl x calls the oracle, and inr (x, y) sets x to y. -/
def table : Keeps (Bits (Bool ⊕ Bool × Bool)) (Bits Bool) := ⟨Empty, Bits Empty, fun z => z.elim, List (Bool × Bool),
  fun l => l.length ≤ 1, fun l x => x.elim (fun p => (l.lookup p).elim (.ask (.inl p) .ret) .ret) fun _ => .ret true⟩
def setting : Wrap table Unit Bool Bool := ⟨Option (Bool × Bool), .ret ((), none),
  fun x s => (·, x.elim (fun _ => s) some) <$> table.ans s.toList x, fun a _ => .ret a, Option.toList⟩
/-- The reduction's own code. -/
def setter (c : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) : Prog Bool (Bits _) Bool := Prod.fst <$> c.serve (fun
  | .inl p, s => if s.any (·.1 == p) then .ret (s.any (·.2), s) else .ask p fun r => .ret (r, s)
  | .inr y, _ => .ret (true, some y)) (none : Option (Bool × Bool))
/-- On the oracle that is false everywhere, the layer reads true at the set point and false at the other. -/
def Tabled : Prop :=
  let A (x : Bool) : Attacker Unit (Bool ⊕ Bool × Bool) (Bits _) Bool :=
    ⟨reg Unit 1, point (fun _ => (), 0, ()), fun _ => .ask (.inr (true, true)) fun _ => (reads (one (.inl x))).tree ()⟩
  setting.Ok Sum.isLeft all 1 ∧ Built table Sum.isLeft all 1 0 (fun _ => True) (fun c (_ : Unit) => c) setter ∧
  ∀ x, (A x).Caps Sum.isLeft 1 1 1 0 ∧
    fixed (fun _ => false) (aside table.ν (((A x).wrap setting).shadow ())) x = 1
/-- Two calls of one stem count once for Stems and twice for Plain. -/
def Stemmed : Prop :=
  let f : Prog (Bool × Bool) (Bits _) (ZMod 2) :=
    .ask (true, false) fun a => .ask (true, true) fun b => .ret (bit (a && b))
  (reads f).Meets all (Stems all (fun x => (x.1, false)) · [] 1) 1 1 0 ∧ ¬ Stems all (fun x => (x.1, false)) f [] 0 ∧
  ¬ Stems all id f [] 1 ∧ ¬ Law.Plain all f 1 ∧ ∀ g, fixed g ((reads f).shadow ()) (g (true, false) && g (true, true)) = 1
/-- Unroll's hypotheses at j = 2, where the second point is the first answer. -/
def Chased : Prop := let A := reads (.ask false fun a => one a)
  Function.Injective bit ∧ A.Caps all 2 1 1 0 ∧ ¬ A.Caps all 1 1 1 0 ∧ ∀ g, fixed g (A.shadow ()) (g (g false)) = 1

def Controls : Prop := NeedsNorm ∧ NeedsUnit ∧ NeedsSlots ∧ NeedsLayers ∧ NeedsDepth ∧ NeedsCount ∧ NeedsPointwise ∧
  NeedsStill ∧ NeedsCode
def Witnesses : Prop := Played ∧ Unplayed ∧ Picked ∧ Tabled ∧ Stemmed ∧ Chased
end Quantum.More
