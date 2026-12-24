import Graupel.Proof.PassesCalls
import Graupel.Statement.Circuit.Program
open Graupel.Proof.Noise.Slots
noncomputable section
namespace Graupel.Proof.Passes
open Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Noise.Shapes (Stage strict strict_eq)

def holds (S j : ℕ) : Bool := S.testBit (j + 16)
def put (S i : ℕ) (b : Bool) : ℕ := (bif b then S.lor (Nat.shiftLeft 1 (i + 16)) else S).xor ((i.xor i.succ).mod (2 ^ 16))
def exact (C : ℕ) : Step → Bool
  | .seed _ | .sbar _ | .absorb .. => false
  | t => t.inputs.all (holds C)
def low (n C S : ℕ) : Step → Bool
  | .down x e _ _ => e.beq n && holds C x
  | .cover x | .fold x => holds S x
  | _ => false
def walk (k : ℕ → ℕ → Bool) (P : Program) : ℕ → ℕ → ℕ → ℕ → Bool := P.rec (fun _ _ => k) fun t _ rest i C S S' =>
  strict (put C i (exact C t)) fun C₁ => strict (put S i (low 1 C S t)) fun S₁ => strict (put S' i (low 4 C S' t)) fun S₂ =>
    strict (i + 1) fun j => rest j C₁ S₁ S₂

variable {r : Stage} {i C S : ℕ} {t : Step}
def Marks (r : Stage) (p : Wire → Prop) (S : ℕ) : Prop := ∀ j, holds S j → p (r.ws j)
theorem marks_zero (p) : Marks r p 0 := fun j h => by simp [holds] at h
theorem Marks.put {p b} (h : Marks r p S) (k : b = true → p (r.ws i)) : Marks r p (Passes.put S i b) := fun j hj => by
  have hj : ((bif b then S ||| 1 <<< (i + 16) else S) ^^^ (i ^^^ i.succ) % 2 ^ 16).testBit (j + 16) := hj
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, decide_eq_false (by omega), Bool.false_and, Bool.xor_false] at hj
  cases b
  · exact h j hj
  · rw [cond_true, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at hj
    exact hj.elim (h j) fun e => Nat.add_right_cancel e ▸ k rfl
theorem exact_sound (h : Marks r Exact C) (k : Tight r i t) (e : exact C t) : Exact (r.ws i) := by
  have all (e : t.inputs.all (holds C)) (j) (hj : j ∈ t.inputs) := h j (List.all_eq_true.1 e j hj)
  cases t with
  | seed | sbar | absorb => cases e
  | sum t k0 => exact k.2 fun j hj => .inr (all e _ (List.mem_map_of_mem hj))
  | product t n => exact k.2.2 fun j hj =>
      ⟨all e _ (List.mem_append_left _ (List.mem_map_of_mem hj)), all e _ (List.mem_append_right _ (List.mem_map_of_mem hj))⟩
  | down => exact (k.2.2 (all e _ (List.mem_singleton_self _))).1
  | cover => exact (show r.ws i = _ from k.2) ▸ all e _ (List.mem_singleton_self _)
  | _ => exact k.2 (all e _ (List.mem_singleton_self _))
theorem low_sound {n} (h : Marks r Exact C) (h' : Marks r (Low n) S) (k : Tight r i t) (e : low n C S t) : Low n (r.ws i) := by
  cases t with
  | down x =>
    simp only [low, Bool.and_eq_true, Nat.beq_eq] at e
    exact e.1 ▸ k.2.2 (h x e.2)
  | cover x => exact (show r.ws i = _ from k.2) ▸ h' x e
  | fold x => exact ⟨k.2 (h' x e).1, by rw [show r.ws i = _ from k.1]; exact (h' x e).2⟩
  | _ => cases e
theorem walk_sound {k} : ∀ (P : Program) {i C S S'}, (∀ j : Fin P.length, Tight r (i + j) P[j]) → Marks r Exact C →
    Marks r (Low 1) S → Marks r (Low 4) S' → walk k P i C S S' → ∃ S S', Marks r (Low 1) S ∧ Marks r (Low 4) S' ∧ k S S'
  | [], _, _, S, S', _, _, a, b, h => ⟨S, S', a, b, h⟩
  | t :: P, i, C, S, S', run, c, a, b, h => by
    have h : walk k P (i + 1) (put C i (exact C t)) (put S i (low 1 C S t)) (put S' i (low 4 C S' t)) := by
      simpa only [walk, strict_eq] using h
    have now : Tight r i t := run ⟨0, Nat.succ_pos _⟩
    exact walk_sound P (fun j => by simpa [add_assoc, add_comm 1] using run j.succ) (c.put (exact_sound c now))
      (a.put (low_sound c a now)) (b.put (low_sound c b now)) h

def upTo {β : Type} (k : (Fin 4 → Ct) → Ct → (Fin 7 → Ct) → Build β) : Build β := do
  let φ ← inputs
  let table ← each fun i : Fin 6 => do liftTable (.ofNat 2 (i / 3)) (← cellWire (.ofNat 2 (i / 3)) (φ (i.castAdd 2)))
  let pairs ← each fun i : Fin 2 => do signPair (← Slots.quarter (φ (i.natAdd 6)))
  let sign := ![(pairs 0).1, (pairs 0).2, (pairs 1).1, (pairs 1).2]
  let hot ← onehot (sign 3)
  let lifted ← each fun w => liftSign (sign w)
  let t ← wires table
  let x ← Slots.nonce t lifted
  let h ← Slots.heads (t 4) (lifted 3)
  k x hot h
def front : Build ((Fin 4 → Ct) × Ct × (Fin 7 → Ct)) := upTo fun x hot h => pure (x, hot, h)
def last (S S' : ℕ) : Bool := let x := (front 0).1
  (List.finRange 4).all (fun w => holds S' (x.1 w).wire && (x.1 w).level.beq 7 && (x.1 w).e.beq 4) &&
    holds S x.2.1.wire && x.2.1.level.beq 7 && holds S' (outputs.x 0) && holds S' (outputs.x 1) &&
    (List.finRange 7).all (fun k => holds S' (outputs.heads k)) && holds S' outputs.holder
def starts : ℕ := (List.finRange 8).foldr (fun i S => put S ((inputs 0).1 i).wire true) 0
def marked (E : Env) : Bool := strict (inputs 0).2.length fun n => strict starts fun C => walk last ((program E.C E.α).drop n) n C 0 0
end Graupel.Proof.Passes
