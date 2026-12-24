import Common.Hardness
/-! # Tags under keys that two parties share

A program gives tags, tests tags and has keys shown, by calls. This file says how the calls are answered, keeps a book of them,
and writes the two distinguishers for the keyed function F. -/
noncomputable section
namespace WiderHalves
open Classical Common
variable {ι O Q α : Type} {RO : O → Type} {R : Q → Type}

/-- A string of 32 bytes: a key or a tag. -/
abbrev Key := Fin 32 → Fin 256
/-- What F reads beside its key: the number of the sender and a digest of 64 bytes. -/
abbrev Input := ℕ × Dig
/-- F at the use TAG, cut to 32 bytes. It is any fixed function. A distinguisher for the cut function is one for F. -/
abbrev Prf := Key → Input → Key

/-- The calls on the key of the pair e: give the tag on u, test the tag t on u, and show the key. -/
inductive Tagging (ι : Type) | give (e : ι) (u : Input) | test (e : ι) (u : Input) (t : Key) | shown (e : ι)
abbrev Tagging.Ans : Tagging ι → Type | give .. => Key | test .. => Bool | shown _ => Key
/-- The true answers, under the keys k. -/
def Tagging.real (F : Prf) (k : ι → Key) : (y : Tagging ι) → y.Ans
  | give e u => F (k e) u | test e u t => decide (F (k e) u = t) | shown e => k e
/-- A program that calls the oracles O and the tags. -/
abbrev Tagged (ι : Type) {O : Type} (RO : O → Type) := Prog (O ⊕ Tagging ι) (Two RO Tagging.Ans)
/-- Marks the tests of tags. -/
def isTest : O ⊕ Tagging ι → Bool | .inr (.test ..) => true | _ => false
/-- The program under uniform keys, with all tags from F. -/
def keyed [Fintype ι] (F : Prf) (p : Tagged ι RO α) : Prog O RO α := do
  let k ← sample (unif (ι → Key))
  p.via fun | .inl z => call z | .inr y => pure (y.real F k)

/-- The inputs of given tags, the pairs whose key was shown, and the pairs under whose key a tag passed on an input that had
no given tag, at a time when the key was not shown. -/
structure Book (ι : Type) where (given : List (ι × Input)) (shown forged : List ι)
/-- Answers with a book. Here f e stands for F under the key of e, and a key that is shown comes from k. -/
def keeping (ora : (z : O) → Prog Q R (RO z)) (f : ι → Input → Prog Q R Key) (k : ι → Key) :
    (x : O ⊕ Tagging ι) → Book ι → Prog Q R (Two RO Tagging.Ans x × Book ι)
  | .inl z, b => (·, b) <$> ora z
  | .inr (.give e u), b => (·, { b with given := (e, u) :: b.given }) <$> f e u
  | .inr (.test e u t), b => (fun v => (decide (v = t),
      if v = t ∧ (e, u) ∉ b.given ∧ e ∉ b.shown then { b with forged := e :: b.forged } else b)) <$> f e u
  | .inr (.shown e), b => pure (k e, { b with shown := e :: b.shown })

variable [Fintype ι] (F : Prf)
/-- A distinguisher calls the oracles, and F under one unknown key or a random function. -/
abbrev Distinguisher {O : Type} (RO : O → Type) := Prog (O ⊕ Input) (Two RO fun _ => Key) Prop
/-- Its advantage against F, where E answers the oracles. -/
abbrev advantage (E : Env O RO) (D : Distinguisher RO) : ℝ := prf E (fun k u => pure (F k u)) D
/-- The place of a pair in one fixed order. -/
def rank (e : ι) : ℕ := Fintype.equivFin ι e
/-- For static corruption of the keys in C. The key of e is the unknown one, the other keys outside C that come before e give way
to random functions of its own, and the rest are drawn. It accepts if a false tag passed under a key outside C. -/
def hybrid (C : Finset ι) (p : Tagged ι RO α) (e : ι) : Distinguisher RO := aside (fun _ : ι × Input => unif Key) do
  let k ← sample (unif (ι → Key))
  (fun r => ∃ e' ∉ C, e' ∈ r.2.forged) <$> p.serve (keeping (fun z => call (Sum.inl (Sum.inl z))) (fun e' u =>
    if e' = e then call (Sum.inl (Sum.inr u)) else if e' ∉ C ∧ rank e' < rank e then call (Sum.inr (e', u)) else pure (F (k e') u)) k)
    ⟨[], [], []⟩
/-- For adaptive corruption. The key of e is the unknown one and all others are drawn. If the key of e is to be shown, it shows
an unused value, and its verdict no longer changes. It accepts if a false tag passed under the key of e. -/
def guess (p : Tagged ι RO α) (e : ι) : Distinguisher RO := do
  let k ← sample (unif (ι → Key))
  (fun r => e ∈ r.2.forged) <$> p.serve (keeping (fun z => call (Sum.inl z)) (fun e' u =>
    if e' = e then call (Sum.inr u) else pure (F (k e') u)) k) ⟨[], [], []⟩
end WiderHalves
