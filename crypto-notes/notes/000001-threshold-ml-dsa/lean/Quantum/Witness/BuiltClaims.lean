import Quantum.Witness.Examples
import Quantum.Witness.ModelClaims
import Common.Prog
import Common.Oracle
/-! # Last controls and witnesses for the model of quantum adversaries

The controls show that Built needs its count of own calls and its clause on data, that Rational needs a positive η, and
that Unroll needs Still for a layer with a slot. The witnesses meet the hypotheses of Rational, Unroll and Shadow on a
vector in superposition, where the values of the layer decide the law. -/
noncomputable section
namespace Quantum.Last
open Classical Common Matrix Quantum.More

/-! ## Controls for Built -/
/-- A private oracle with one uniform bit, which a call reads. The problem has no oracle. -/
def secret : Keeps (Bits Unit) (Bits Empty) :=
  ⟨Unit, Bits Unit, fun _ => unif Bool, Unit, fun _ => True, fun _ _ => .ask (.inr ()) .ret⟩
/-- The reduction keeps the bit that the adversary's calls drew, and says whether the output is that bit. -/
def logs (c : Prog Unit (Bits Unit) Bool) : Prog Empty (Bits Empty) Bool :=
  let read (_ : Unit) (s : Option Bool) : Prog Empty (Bits Empty) (Bool × Option Bool) :=
    s.elim (.draw (unif Bool) fun b => .ret (b, some b)) fun b => .ret (b, s)
  c.serve read none >>= fun r => read () r.2 >>= fun y => .ret (r.1 == y.1)
/-- Code that reads the bit by one call of its own has the reduction's law, and no code with no such call has it. -/
def NeedsCounted : Prop := Built secret all all 1 1 (fun _ => True) (fun c (_ : Unit) => c) logs ∧
  ¬ Built secret all all 1 0 (fun _ => True) (fun c (_ : Unit) => c) logs
/-- The table of Quantum.Witness.ModelClaims, with at most cap entries. -/
def capped (cap : ℕ) : Keeps (Bits (Bool ⊕ Bool × Bool)) (Bits Bool) := { table with fits := fun l : List _ => l.length ≤ cap }
/-- The reduction's host keeps each set point. -/
def keepAll : (x : Bool ⊕ Bool × Bool) → List (Bool × Bool) → Prog Bool (Bits _) (Bool × List (Bool × Bool))
  | .inl p, l => (l.lookup p).elim (.ask p fun r => .ret (r, l)) fun r => .ret (r, l)
  | .inr y, l => .ret (true, y :: l)
def lists (c : Prog (Bool ⊕ Bool × Bool) (Bits _) Bool) : Prog Bool (Bits _) Bool := Prod.fst <$> c.serve keepAll []
/-- For adversaries that set at most two points, two entries serve, and one entry serves no code at any count. -/
def NeedsFits : Prop := let P c := Law.Calls Sum.isRight c 2
  Built (capped 2) Sum.isLeft all 1 0 P (fun c (_ : Unit) => c) lists ∧
  ∀ n, ¬ Built (capped 1) Sum.isLeft all 1 n P (fun c (_ : Unit) => c) lists

/-! ## Adversaries on Deutsch's first vector -/
abbrev Bit2 := fun _ : Fin 2 => ZMod 2
/-- One layer with the routines f, and then Deutsch's measurement, which gives the sum of their two values. -/
def summing {α : Type} (f : Fin 2 → Prog (Fin 2) Bit2 (ZMod 2)) (k : Fin 2 → Tree (Wit.one 2) (Fin 2) Bit2 α) :
    Attacker Unit (Fin 2) Bit2 α := ⟨Wit.one 2, Wit.first 2, fun _ => .layer {0} f (.act 1 Wit.signs k)⟩
/-- If the sum is 1, an operation gives true with chance sqrt 2 / 2. -/
def leaning : Attacker Unit (Fin 2) Bit2 Bool := summing (fun x => .ask x .ret) fun i => if i = 1 then
  .act 1 (fun o => ((√(if o = 1 then √2 / 2 else 1 - √2 / 2) : ℝ) : ℂ) • 1) fun o => .ret (o = 1) else .ret false
/-- Rational's hypotheses hold, the oracle decides the chance, and no program with coins plays the adversary. -/
def Leans : Prop := leaning.Usual all (fun _ r => r) 1 1 0 ∧
  (∀ g, fixed g (leaning.shadow ()) true = if g 0 + g 1 = 1 then ENNReal.ofReal (√2 / 2) else 0) ∧ ¬ ∃ c, leaning.Plays c
/-- Rational's last clause, which is on laws, fails at η = 0 for each program with coins. -/
def NeedsRoom : Prop := ¬ ∃ c : Common.Coin.Prog (Fin 2) Bit2 Bool,
  ∀ (σ : Type) (host : (x : Fin 2) → σ → PMF (ZMod 2 × σ)) t (E : Set (Bool × σ)),
    |((lawWith host (leaning.shadow ()) t).toOuterMeasure E).toReal -
      ((lawWith host (ofCoins c) t).toOuterMeasure E).toReal| ≤ 0
/-- The output is the measured sum. -/
def told (i : Fin 2) : Tree (Wit.one 2) (Fin 2) Bit2 (ZMod 2) := .ret (if i = 1 then 1 else 0)
/-- Unroll's hypotheses at j = 2, where the first answer at input 0 is the second point. The output is g (g 0) + g 1,
which is not g 0 + g 1 at some g, so the second answer shows in the law. -/
def Follows : Prop := let A := summing (fun x => .ask x fun a => if x = 0 then .ask a .ret else .ret a) told
  A.Caps all 2 1 1 0 ∧ ¬ A.Caps all 1 1 1 0 ∧ (∀ g : Fin 2 → ZMod 2, fixed g (A.shadow ()) (g (g 0) + g 1) = 1) ∧
  ∃ g : Fin 2 → ZMod 2, g (g 0) + g 1 ≠ g 0 + g 1
/-- A relay that adds a private bit of its own at each point. -/
def masking : Relay Bit2 Bit2 := ⟨Unit, Fin 2, Bit2, fun _ => unif (ZMod 2), (),
  fun x s => .ask (.inr x) fun z => .ask (.inl x) fun r => .ret (r + z, s)⟩
/-- Shadow's hypotheses at k = 2. On each table z of the side oracle, one slot gives the sum of both masked values. -/
def Masks : Prop := Law.Pointwise all (Sum.elim all all) 2 masking.answer ∧ Wit.deutsch.Caps all 1 1 1 0 ∧
  ∀ g z : Fin 2 → ZMod 2, fixed (fun | .inl x => g x | .inr x => z x) ((Wit.deutsch.under masking).shadow ())
    (g 0 + z 0 + (g 1 + z 1)) = 1

/-! ## A control for Still -/
/-- One slot and three inputs. Each routine calls again if the first answer is true. -/
def thrice : Attacker Unit Unit (Bits _) Bool := ⟨reg (Fin 3) 1, point (0, 0, ()), fun _ =>
  .layer Finset.univ (fun _ => .ask () fun r => if r then one () else .ret 0) (tilt 1)⟩
/-- Unroll's conclusion at j = 2 and q = d = 1 fails for all hosts. -/
def NeedsStillSlot : Prop := thrice.Caps all 2 1 1 0 ∧ ¬ Unrolled False thrice (fun _ => bit) 4 4

def Controls : Prop := NeedsCounted ∧ NeedsFits ∧ NeedsRoom ∧ NeedsStillSlot
def Witnesses : Prop := Leans ∧ Follows ∧ Masks
end Quantum.Last
