import Graupel.Trace.Statement.Line
/-! # The list of calls: one line for each operation on ciphertexts

The four files of this folder write out the list `lines` by a program that the kernel and compiled code can run. They copy
the transcription in `Graupel/Statement/Circuit` name by name, with one line where the transcription writes the steps of
an operation. A reader need not compare the copy with the transcription, since `Listed` claims that the list unfolds to
the program. The copy fixes three things that the program leaves open: the name of each constant, the level of each
sum, which is that of the transcription's record, and the count of special primes, which follows `count`. -/
namespace Graupel.Trace.Copy
open Graupel.Proof.Rows hiding Name
open Graupel.Proof.Noise (Name dropped)
open Graupel.Proof.Noise.Slots (Ct U)

/-! ## Lists under construction -/
/-- From the number of the next wire and the lines so far, last first, to a result and the same two data. -/
def Draw (β : Type) := ℕ → List Line → β × ℕ × List Line
instance : Monad Draw where
  pure b n l := (b, n, l)
  bind m f n l := match m n l with | (b, n, l) => f b n l
/-- This is f n. The kernel finds the value of n first, so that terms stay small. -/
def force {β : Type} (n : ℕ) (f : ℕ → β) : β := match n with | 0 => f 0 | m + 1 => f m.succ
/-- The unit with the value v and the inverse w, or 1 if these are not inverses. -/
def unitOfPair (v w : ℕ) : U := if h : (v : ZMod P4) * w = 1 then ⟨v, w, h, (mul_comm ..).trans h⟩ else 1
/-- This is f u, with the values of u and of its inverse found first. -/
def pin {β : Type} (u : U) (f : U → β) : β := force u.val.val fun v => force u.inv.val fun w => f (unitOfPair v w)
def unitOf (n : ℕ) : U := unitOfPair n (n : ZMod P4)⁻¹.val
def gone (l d : ℕ) : U := unitOf (dropped l d).prod
/-- Writes the line of the call c with the level l, s special primes and the power e, and returns the wire of its result. -/
def put (c : Call) (l s e : ℕ) : Draw ℕ := fun n acc => force s fun s => force (n + c.last) fun o => force (o + 1) fun m =>
  (o, m, ⟨n, c, l, s, e⟩ :: acc)
/-- This is Fin.cons, in a form whose compiled code reads one entry. -/
def first {β : Type} {n : ℕ} (b : β) (f : Fin n → β) : Fin (n + 1) → β
  | ⟨0, _⟩ => b
  | ⟨m + 1, h⟩ => f ⟨m, Nat.lt_of_succ_lt_succ h⟩
def each {β : Type} : {n : ℕ} → (Fin n → Draw β) → Draw (Fin n → β)
  | 0, _ => pure Fin.elim0
  | _ + 1, f => do let b ← f 0; pure (first b (← each fun i => f i.succ))
def loop {β : Type} (f : ℕ → β → Draw β) (b : β) : ℕ → Draw β
  | 0 => pure b
  | n + 1 => do f n (← loop f b n)
/-- The record of the wire w, after the record a has lost d primes. -/
def lowered (a : Ct) (d w : ℕ) : Draw Ct := force (a.level - d) fun l => pin (a.factor / gone a.level d) fun f => pure ⟨w, l, f, a.e⟩

/-! ## The operations, each as one line -/
def rescale (a : Ct) (d : ℕ) : Draw Ct := put (.rescale a.wire d) a.level 0 a.e >>= lowered a d
def apply (a : Ct) (n : Name) : Draw Ct := put (.apply a.wire n) a.level (count a.level n 0) a.e >>= lowered a 0
def ptdot (a : Ct) (t : List (Ct × Constant)) (k0 : Constant := .int 0) : Draw Ct := force a.level fun l =>
  put (.lin (t.map fun x => (x.1.wire, x.2)) k0) l 0 a.e >>= fun w => pure { a with wire := w, level := l }
def truncate (a : Ct) (l : ℕ) : Draw Ct := ptdot { a with level := l } [(a, .int 1)]
def add (a b : Ct) : Draw Ct := ptdot { a with level := min a.level b.level } [(a, .int 1), (b, .int 1)]
def sub (a b : Ct) : Draw Ct := ptdot { a with level := min a.level b.level } [(a, .int 1), (b, .int (-1))]
def lincomb (t : List (Ct × ZMod P4)) (k0 : ZMod P4) (l : ℕ) (f : U) (e n : ℕ) : Draw Ct := pin f fun f =>
  ptdot ⟨0, l, f, e⟩ (t.map fun x => (x.1, .scalar n (x.2 * (f / x.1.factor : U)))) (.scalar n (k0 * f))
def mulSum (t : List (Ct × Ct)) (rest : Option Ct) (l : ℕ) (f : U) (e : ℕ) (n : Name) (d : ℕ) : Draw Ct := force l fun l =>
  put (.mulsum (t.map fun x => (x.1.wire, x.2.wire)) (rest.map (·.wire)) n d) l (count l n d) e >>= lowered ⟨0, l, f, e⟩ d
def mul (a b : Ct) (d : ℕ) (n : Name := Proof.Noise.Slots.mid) : Draw Ct :=
  mulSum [(a, b)] none (min a.level b.level) (a.factor * b.factor) a.e n d
def widen (a : Ct) : Draw Ct := put (.widen a.wire) a.level 0 4 >>= fun w => pure ⟨w, a.level, 1, 4⟩
def raise (a : Ct) : Draw Ct := put (.raise a.wire) a.level 0 4 >>= fun w => pure { a with wire := w, e := 4 }
def absorb (a : Ct) (i : Fin 8) : Draw Ct := put (.absorb a.wire i) a.level 0 a.e >>= fun w => pure { a with wire := w }
def mixsum (a : Ct) (t : List (ℕ × Constant)) (s : ℕ) : Draw Ct := put (.mixsum t) a.level s a.e >>= lowered a 0
end Graupel.Trace.Copy
