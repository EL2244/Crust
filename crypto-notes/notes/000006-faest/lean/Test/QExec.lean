import Faest.Spec.QProb
import Faest.Proof.ProbBasic
/-! Executable checks of the quantum semantics, on oracles with 1- or 2-bit answers. -/
open Faest

def pt (i : Nat) : Query := ⟨.H0, [i % 2 == 1, i / 2 % 2 == 1]⟩

theorem sf2 (f : Fin 2 → Rat) : Prog.sumFin 2 f = f 0 + f 1 := by
  show (0 + f 0) + f 1 = _; grind

/-- Rotation by (3/5, 4/5). -/
def rot : Fin 2 → Fin 2 → Rat := fun i j =>
  if i = j then 3 / 5 else if i = 0 then - 4 / 5 else 4 / 5
theorem rot_short (ψ : QState 2) : qnorm (applyGate rot ψ) ≤ qnorm ψ := by
  simp only [qnorm, applyGate, sf2, rot]; simp; grind

-- measurement: outcome 1 has probability 16/25, and the two branches add up
def meas : QProg (RO 1) 1 2 Bool := .gate rot rot_short (.measure (· == 1) .pure)
#guard probQROM meas == 16 / 25
-- measuring between two rotations destroys the interference: 576/625 without, 288/625 with
def twice : QProg (RO 1) 1 2 Bool := .gate rot rot_short (.gate rot rot_short (.measure (· == 1) .pure))
def twiceM : QProg (RO 1) 1 2 Bool :=
  .gate rot rot_short (.measure (· == 1) fun _ => .gate rot rot_short (.measure (· == 1) .pure))
#guard probQROM twice == 576 / 625
#guard probQROM twiceM == 288 / 625

/-! Grover on four items with one query. Basis state `w = 4 i + z`: item `i`, and two ancilla bits `z`,
of which the low one receives the answer. The ancillas are put in the state `(1, −1, 1, −1)/2`. -/
def orth {d : Nat} (U : Fin d → Fin d → Rat) : Bool :=
  (List.finRange d).all fun a => (List.finRange d).all fun b =>
    Prog.sumFin d (fun i => U i a * U i b) == if a = b then 1 else 0
theorem orth_short {d : Nat} {U : Fin d → Fin d → Rat} (h : orth U = true) (ψ : QState d) :
    qnorm (applyGate U ψ) ≤ qnorm ψ := by
  simp only [orth, List.all_eq_true, beq_iff_eq, Prog.sumFin_eq] at h
  simp only [qnorm, applyGate, Prog.sumFin_eq]
  have e : ∀ i, lsum (List.finRange d) (fun w => U i w * ψ w) * lsum (List.finRange d) (fun w => U i w * ψ w) =
      lsum (List.finRange d) fun a => lsum (List.finRange d) fun b => ψ a * ψ b * (U i a * U i b) := fun i => by
    rw [← lsum_mul_right]
    refine lsum_congr fun a _ => ?_
    rw [← lsum_mul_left]
    exact lsum_congr fun b _ => by grind
  simp only [e]
  rw [lsum_comm]
  refine lsum_mono fun a ha => ?_
  rw [lsum_comm]
  have : ∀ b ∈ List.finRange d, (lsum (List.finRange d) fun i => ψ a * ψ b * (U i a * U i b)) =
      ψ a * ψ a * ind (b = a) := fun b hb => by
    rw [lsum_mul_left, h a ha b hb]
    by_cases k : a = b
    · subst k; simp [ind_true]
    · simp [k, ind_false (Ne.symm k)]
  rw [lsum_congr this, lsum_mul_left, lsum_ind_eq_of_nodup (List.nodup_finRange d), ind_true ha, Rat.mul_one]
  exact Rat.le_refl

def mat (f : Nat → Nat → Rat) : Fin 16 → Fin 16 → Rat := fun i j => f i.val j.val
def had (a b : Nat) : Rat := if (a % 2 * (b % 2) + a / 2 * (b / 2)) % 2 = 1 then -1 / 2 else 1 / 2
/-- `H⊗H` on the item, and `H⊗H` after a flip of the low bit on the ancillas. -/
def prep := mat fun i j => had (i / 4) (j / 4) * had (i % 4) ((j % 4) ^^^ 1)
/-- Diffusion `2|s⟩⟨s| − 1` on the item. -/
def diff := mat fun i j => if i % 4 = j % 4 then (if i = j then -1 / 2 else 1 / 2) else 0
def xflip (y : BitVec 1) (w : Fin 16) : Fin 16 := if y = 1 then ⟨w.val ^^^ 1, by
  have := w.isLt; exact Nat.xor_lt_two_pow (n := 4) this (by decide)⟩ else w
theorem xkeeps : ∀ y w, pt ((xflip y w).val / 4) = pt (w.val / 4) ∧ xflip y (xflip y w) = w := by decide
def xq {α} (k : QProg (RO 1) 1 16 α) : QProg (RO 1) 1 16 α :=
  .qquery (fun w => pt (w.val / 4)) xflip xkeeps k
def readItem : QProg (RO 1) 1 16 Nat :=
  .measure (·.val / 4 % 2 == 1) fun a => .measure (·.val / 8 == 1) fun b => .pure (a.toNat + 2 * b.toNat)
def grover : QProg (RO 1) 1 16 Nat :=
  .gate prep (orth_short (by decide +kernel)) <| xq <| .gate diff (orth_short (by decide +kernel)) readItem
example : grover.AtMost (fun _ => true) (fun _ => true) 1 := by
  simp [grover, xq, readItem, QProg.AtMost]
/-- Exactly one of the four points has answer 1. -/
def ones : Prog (RO 1) (List (BitVec 1)) := Prog.mapList (fun i => Prog.ask (S := RO 1) (pt i)) [0, 1, 2, 3]
-- exactly one point is marked with probability 4/16; Grover then finds it with probability 1
#guard probQROM (grover.bind fun i => .ofProg (ones.bind fun l => .pure (l.count 1 == 1 && l.getD i 0 == 1))) == 1 / 4
#guard probQROM (grover.bind fun _ => .ofProg (ones.bind fun l => .pure (l.count 1 == 1))) == 1 / 4

/-! Override: answer point 2 by 1 and all others by 0. Grover returns 2 whatever the oracle is. -/
def ovAll : Unit → Query → Option (BitVec 1) := fun _ q => some (if q = pt 2 then 1 else 0)
def fwd : (q : (RO 1).Q) → Unit → Prog (RO 1) ((RO 1).R q × Unit) :=
  fun q _ => (Prog.ask (S := RO 1) q).bind fun a => .pure (a, ())
#guard probQROM ((grover.simulate fwd ovAll ()).bind fun r => .pure (r.1 == 2)) == 1
-- overriding only point 2: Grover returns 2 surely iff the others are 0 (1/8), with 1/4 if one or
-- three others are 1 (3/8 and 1/8), and never if two others are 1
#guard probQROM ((grover.simulate fwd (fun _ q => if q = pt 2 then some 1 else none) ()).bind
  fun r => .pure (r.1 == 2)) == 1 / 8 + 3 / 8 * (1 / 4) + 1 / 8 * (1 / 4)
-- classical and superposition queries see the same function
#guard probQROM (xq (.measure (·.val % 2 == 1) fun b => .query (pt 0) fun a => .pure (b == (a == 1)))) == 1
