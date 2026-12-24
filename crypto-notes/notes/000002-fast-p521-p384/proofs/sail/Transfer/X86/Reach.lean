import Compose.Core
import Isa.LinkFast
/-! # Sets of instructions that are closed under jumps and names, checked in pieces -/
namespace SailX86
open Isa Isa.Core Isa.Link Compose

/-- Each set that holds i holds j. -/
def follow (ks : List Nat) (i j : Nat) : Bool := ks.all fun k => !k.testBit i || k.testBit j
def _root_.Isa.X86.keepsTo (ks : List Nat) : List Instr → Nat → Bool
  | [], _ => true
  | x :: xs, i => (sem x).all (within (follow ks i) (follow ks i (i + 1))) && Isa.X86.keepsTo ks xs (i + 1)
open Isa.X86
rewire keepsTo._f
rewire keepsTo

theorem named_mono {K K' : Nat → Bool} (h : ∀ j, K j = true → K' j = true) (n : nx = true → nx' = true) (e : E) (a : named K nx e = true) : named K' nx' e = true := by
  induction e with
  | next => exact n a
  | sym s => cases s <;> first | exact h _ a | rfl
  | op o a b c ia ib ic => simp only [named, Bool.and_eq_true] at *; exact ⟨⟨ia a.1.1, ib a.1.2⟩, ic a.2⟩
  | sel x _ ix => exact ix a
  | src => rfl
theorem within_mono {K K' : Nat → Bool} (h : ∀ j, K j = true → K' j = true) (n : nx = true → nx' = true) (a : within K nx μ = true) : within K' nx' μ = true := by
  obtain ⟨acc, sets, undef, leaks, req, next⟩ := μ
  have m := named_mono h n
  simp only [within, Bool.and_eq_true, List.all_eq_true] at a ⊢
  refine ⟨⟨⟨⟨?_, fun x y => m _ (a.1.1.1.2 x y)⟩, fun x y => m _ (a.1.1.2 x y)⟩, fun x y => m _ (a.1.2 x y)⟩, ?_⟩
  · have := a.1.1.1.1; cases acc; rfl
    simp only [Option.all_some, Bool.and_eq_true, List.all_eq_true] at this ⊢; exact ⟨m _ this.1, fun x y => m _ (this.2 x y)⟩
  · have := a.2; cases next <;> simp only [Bool.and_eq_true] at this ⊢
    · exact n this
    · exact m _ this
    · exact ⟨⟨n this.1.1, m _ this.1.2⟩, m _ this.2⟩
theorem keeps_at {xs i} (h : keepsTo ks xs i = true) (j x) (e : xs[j]? = some x) : (sem x).all (within (follow ks (i + j)) (follow ks (i + j) (i + j + 1))) = true := by
  induction xs generalizing i j with
  | nil => cases e
  | cons y xs ih =>
    rw [keepsTo, Bool.and_eq_true] at h
    cases j with
    | zero => cases e; exact h.1
    | succ j => rw [← Nat.add_assoc, Nat.add_right_comm i j 1]; exact ih h.2 j e
/-- The pieces a to b - 1 pass. -/
def Kept (C : Cut) (ks : List Nat) (a b : Nat) : Prop := ∀ j, a ≤ j → j < b → keepsTo ks (C.code j) (C.t * C.r * j) = true
theorem Kept.nil : Kept C ks a a := fun _ x y => absurd x (Nat.not_le.2 y)
theorem Kept.more (h : Kept C ks a b) (k : keepsTo.k ks (C.code b) (C.t * C.r * b) = true) : Kept C ks a (b + 1) := fun j x y => if e : j = b then e ▸ keepsTo.k_eq ▸ k else h j x (by omega)
theorem Kept.join (h : Kept C ks a b) (k : Kept C ks b d) : Kept C ks a d := fun j x y => if e : j < b then h j x e else k j (by omega) y
theorem Kept.closed {C : Cut} (h : Kept C ks 0 n) (f : C.Fits p O ∧ C.t * C.r = m) (len : p.code.length ≤ m * n) (hk : k ∈ ks) : closed k.testBit p = true := List.all_eq_true.2 fun (x, i) hx => by
  have hx := List.mem_zipIdx_iff_getElem?.1 hx
  have lt := (List.getElem?_eq_some_iff.1 hx).1
  have m0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at len; simp [len] at lt
  have e := Nat.div_add_mod i m; have := Nat.mod_lt i m0
  have w := h (i / m) (Nat.zero_le _) (Nat.div_lt_of_lt_mul (by omega))
  rw [f.1.code, f.2] at w
  have := keeps_at w (i % m) x (by rw [List.getElem?_take, if_pos (by omega), List.getElem?_drop, e, hx])
  rw [e] at this
  cases c : k.testBit i; rfl
  have g j (q : follow ks i j = true) : k.testBit j = true := by simpa [c] using List.all_eq_true.1 q k hk
  cases s : sem x; rfl
  rw [s] at this; exact within_mono g (g _) this

end SailX86
