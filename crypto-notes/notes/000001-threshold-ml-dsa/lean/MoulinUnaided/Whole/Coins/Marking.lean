import Common.Hops.Statement.Boxes
/-! # Keys of draws

This module lets the secret draws of a game come from a PRF `g` under uniform 512-bit keys instead of fresh
randomness. A marking names a key and a label for each keyed draw. Each key numbers its draws in order, and `g`
computes a draw from the key, the number, the label and the law. The ideal oracle answers each draw from its exact
law, so the term `seeds` covers both the PRF and the distance between the output of `g` and the exact laws. The
statement `Seeds` bounds the winning chance in the keyed game by that term for the solver plus the winning chance in
`Γ`; it holds for every marking, including one that keeps some draws fresh, and the model shows no key of draws to the
adversary and does not model erasure of keys. -/
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common
variable {ι L Z β I Q α : Type} {V : Z → Type} {R : Q → Type}

/-- `code p` maps the support of `p` one-to-one into the natural numbers. -/
def code (p : PMF β) : β → ℕ := (Set.countable_iff_exists_injOn.1 p.support_countable).choose
/-- `value p n` returns the point of the support of `p` whose code is `n`. If no point has that code, it returns a fixed
point of the support. -/
def value (p : PMF β) (n : ℕ) : β := if h : ∃ b ∈ p.support, code p b = n then h.choose else p.support_nonempty.some
/-- A keyed draw names its key in `ι`, carries a label in `L`, and gives a law on the natural numbers. -/
abbrev Draw (ι L : Type) := ι × L × PMF ℕ
/-- A keyed program asks for keyed draws, which are answered by natural numbers, and makes the calls of the game in `Z`,
which are answered in `V`. -/
abbrev Keyed (ι L : Type) (V : Z → Type) := Prog (Draw ι L ⊕ Z) (Two (fun _ => ℕ) V)
/-- `Marks P P'` holds when `P'` is the program `P` with some of its draws keyed and the rest left fresh. The calls of the
game pass through unchanged. A keyed draw from `p` asks for a number with the law of `p` under `code p`, and `value p`
decodes the answer. The constructor `cut` splits one draw into a draw followed by a second draw that may depend on it.
It can be used at any point and more than once, so one draw can become several. For example, one draw for all parties
can become one draw for each party. -/
inductive Marks : Prog (Empty ⊕ Z) (Two Nothing V) β → Keyed ι L V β → Prop
  | ret (b : β) : Marks (.ret b) (.ret b)
  | ask (z : Z) {k : V z → _} {k' : V z → _} : (∀ v, Marks (k v) (k' v)) → Marks (.ask (.inr z) k) (.ask (.inr z) k')
  | fresh {γ : Type} (p : PMF γ) {k : γ → _} {k' : γ → _} : (∀ c, Marks (k c) (k' c)) → Marks (.draw p k) (.draw p k')
  | keyed {γ : Type} (p : PMF γ) (c : ι) (l : L) {k : γ → _} {k' : γ → _} : (∀ c, Marks (k c) (k' c)) →
      Marks (.draw p k) (.ask (.inl (c, l, p.map (code p))) fun n : ℕ => k' (value p n))
  | cut {γ δ ε : Type} (p : PMF γ) (q : γ → PMF δ) (f : γ → δ → ε) {k : ε → _} {k'} :
      Marks (.draw p fun a => .draw (q a) fun b => k (f a b)) k' → Marks (.draw (p.bind fun a => (q a).map (f a)) k) k'
/-- A marking of the game `Γ` gives a keyed program for the first step, for each oracle step and for the last step of `Γ`.
The field `marks` proves that each keyed program marks the matching step of `Γ`. -/
structure Marking (ι L : Type) (Γ : Game I R α) where
  (first : Keyed ι L Γ.V (I × Γ.σ)) (host : (x : Q) → Γ.σ → Keyed ι L Γ.V (R x × Γ.σ)) (last : α → Γ.σ → Keyed ι L Γ.V Bool)
  (marks : Marks (Γ.first ()) first ∧ (∀ x s, Marks (Γ.host x s) (host x s)) ∧ ∀ a s, Marks (Γ.last a s) (last a s))
/-- This layer plays the game `Γ` through the marking `m`. It passes each keyed draw to the layer below as a call. -/
def Marking.layer {Γ : Game I R α} (m : Marking ι L Γ) : Layer I R α Unit (fun _ : Draw ι L => ℕ) Bool :=
  ⟨Γ.σ, Γ.Z, Γ.V, Γ.ν, fun _ => m.first, m.host, m.last⟩
/-- This layer keeps a counter for each key name. It passes each draw on with the current number of its key and then
raises that number by one. -/
def number (ι L : Type) : Layer Unit (fun _ : Draw ι L => ℕ) Bool Unit (fun _ : ι × ℕ × L × PMF ℕ => ℕ) Bool :=
  ⟨ι → ℕ, Empty, Nothing, fun e => e.elim, fun _ => pure ((), 0),
    fun y n => (·, Function.update n y.1 (n y.1 + 1)) <$> call (Sum.inl (y.1, n y.1, y.2)), fun b _ => pure b⟩
variable (g : (Fin 512 → ZMod 2) → ℕ × L × PMF ℕ → ℕ)
/-- With `true`, the oracle draws a uniform 512-bit key for each name and answers a query `(c, n, l, p)` with `g` applied
to the key of `c` and to `(n, l, p)`. With `false`, the oracle is ideal: a random function whose value at each query
is drawn from the law `p` in that query. -/
def keying (ι : Type) : Bool → Game Unit (fun _ : ι × ℕ × L × PMF ℕ => ℕ) Bool
  | true => box (V := fun _ : ι => Fin 512 → ZMod 2) (fun _ => unif _) () (fun y u => (fun k => (g k y.2, u)) <$> call y.1)
      fun _ => True
  | false => box (V := fun _ : ι × ℕ × L × PMF ℕ => ℕ) (·.2.2.2) () (fun y u => (·, u) <$> call y) fun _ => True
/-- `seeds g D` is the advantage of the caller `D` in distinguishing the keyed oracle from the ideal oracle. This PRF term
also covers the distance between the output of `g` and the exact laws. -/
def seeds (D : Caller fun _ : ι × ℕ × L × PMF ℕ => ℕ) : ℝ := |(keying g ι true).chance D - (keying g ι false).chance D|
/-- This is the game `Γ` with its keyed draws computed by `g` under uniform keys. It stacks the keyed layer of `m`, the
numbering layer and the keyed oracle. -/
def Marking.seeded {Γ : Game I R α} (m : Marking ι L Γ) : Game I R α := (m.layer.comp (number ι L)).comp (keying g ι true)
/-- The solver stacks the keyed layer of the marking `m` on the numbering layer. Run with an adversary, it becomes a
caller that asks an outside oracle for the numbered keyed draws. -/
def Marking.solver {Γ : Game I R α} (m : Marking ι L Γ) := m.layer.comp (number ι L)
def Seeds : Prop := ∀ (ι L I Q α : Type) (R : Q → Type) (Γ : Game I R α) (m : Marking ι L Γ) g A,
  (m.seeded g).chance A ≤ seeds g (m.solver.run A) + Γ.chance A
end MoulinUnaided.Whole.Draws
