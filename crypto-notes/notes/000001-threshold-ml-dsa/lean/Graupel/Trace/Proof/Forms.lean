import Graupel.Proof.NoiseShapeSound
import Graupel.Proof.RowsField
import Graupel.Trace.Proof.Calls
open Graupel.Proof.Noise.Shapes
/-! # The table of forms for the list of calls

The table of forms takes the level of a sum or a product and the special primes of a switch from the list, and all else
from the forms of the inputs. -/
noncomputable section
namespace Graupel.Trace
open Graupel.Proof.Noise Graupel.Proof.Noise.Shapes
open Graupel.Proof.Noise.Slots (Env program)

def amend (c : Line) (g : ℕ) : Step → ℕ
  | .sum .. => (g.land 0x7FE0).add c.level
  | .product .. => ((g.land 0x7F00).add c.level).add (Nat.mul 32 c.special)
  | .image .. | .extend _ => (g.land 0x7F1F).add (Nat.mul 32 c.special)
  | _ => g
def fillSteps (c : Line) (P : Program) : ℕ → ℕ := P.rec id fun t _ rest S => strict (S.mod 65536) fun i =>
  strict (S.succ.add ((amend c (guess (cell S) i [] t) t).shiftLeft (Nat.mul 16 i.succ))) rest
def fill (E : Env) (l : List Line) : ℕ → ℕ := l.rec id fun c _ rest S => strict (fillSteps c (c.steps (·.element E)) S) rest
def agree (S : ℕ) (l : List Line) : ℕ → Bool := l.rec (fun _ => true) fun c _ rest n =>
  c.first.beq n && test S (c.first + c.call.main) (fun f => f.level.beq c.level && f.special.beq c.special) &&
    test S c.out (fun f => f.level.beq (c.level - c.call.drop) && f.e.beq c.e) && strict (c.out + 1) rest
theorem agree_get {S : ℕ} : ∀ (l : List Line) n, agree S l n → Numbered n l ∧ ∀ c ∈ l, let x := Shapes.read S (c.first + c.call.main)
    x.level = c.level ∧ x.special = c.special ∧ (Shapes.read S c.out).level = c.level - c.call.drop ∧ (Shapes.read S c.out).e = c.e
  | [], _, _ => ⟨trivial, fun _ h => nomatch h⟩
  | c :: l, n, h => by
    have h : (c.first.beq n && test S (c.first + c.call.main) (fun f => f.level.beq c.level && f.special.beq c.special) &&
      test S c.out (fun f => f.level.beq (c.level - c.call.drop) && f.e.beq c.e) && strict (c.out + 1) (agree S l)) = true := h
    simp only [test_eq, strict_eq, Bool.and_eq_true, Nat.beq_eq, and_assoc] at h
    obtain ⟨a, b1, b2, b3, b4, more⟩ := h
    have k := agree_get l _ more
    exact ⟨⟨a, k.1⟩, List.forall_mem_cons.2 ⟨⟨b1, b2, b3, b4⟩, k.2⟩⟩
/-- Each call writes its wires inside the program. -/
theorem inside (E) : ∀ (l : List Line) n, Numbered n l → ∀ c ∈ l, c.out < n + (l.flatMap (·.steps E)).length
  | [], _, _ => fun _ h => nomatch h
  | c :: l, n, h => by
    have k := inside E l _ h.2
    rw [List.flatMap_cons, List.length_append, steps_length]
    refine List.forall_mem_cons.2 ⟨?_, fun d hd => (k d hd).trans_eq ?_⟩ <;> rw [Line.out, h.1] <;> omega
theorem main_le (c : Call) : c.main ≤ c.last := by cases c <;> simp [Call.main, Call.last]
def steps (E : Env) : Program := lines.flatMap (·.steps (·.element E))
def suits (E : Env) : Bool := strict (fill E lines 0) fun S => allFit S (steps E) 0
def agrees (E : Env) : Bool := strict (fill E lines 0) fun S =>
  ends (Shapes.read S) (steps E).length results && agree S lines 0
end Graupel.Trace
