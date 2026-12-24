import MoulinUnaided.Whole.Coins.Marking
/-! # Draws from G under keys of 64 bytes

This module defines a random oracle G on keys of 512 bits and the game of a `Marking`, whose keyed draws are read from
G. The layer `number` numbers the draws of each name in order. In the ideal model, G returns `K`
cells at a key at once, and these cells stand for all bytes under that key. Draw number `n` reads cell `n`. A cell is
read by at most one draw unless two names draw one key, since `number` gives each draw of a name a new number. Draws past `K` or
not served by `read` come from their own distribution. Beyond the oracles of the game, the adversary may call G
directly, and the statement of the hop lets it make these calls in superposition. -/
noncomputable section
namespace MoulinUnaided.Whole.Draws
open Classical Common
variable {ι L I Q α B : Type} {R : Q → Type} [Fintype B] [Nonempty B]

/-- A key of G: 512 bits, that is, 64 bytes. -/
abbrev Key := Fin 512 → ZMod 2
/-- A numbered draw: the name of its key, its number, its label and its distribution. -/
abbrev Indexed (ι L : Type) := ι × ℕ × L × PMF ℕ
variable (K : ℕ) (B) in
/-- The calls `R` of a game, together with calls of G at a `Key`. G answers each call with `K` cells of `B`. -/
abbrev With (R : Q → Type) : Q ⊕ Key → Type := Two R fun _ : Key => Fin K → B
variable (K : ℕ) (read : L → PMF ℕ → Option (B → ℕ))
/-- Each reading that `read` gives for a label and a distribution turns a uniform cell of `B` into a value. The chance
that this value falls in any set exceeds the chance under the distribution by at most `δ`. -/
def Reads (δ : ℝ) : Prop := ∀ l p, ∀ r ∈ read l p, ∀ E : Set ℕ,
  ((unif B).map r).toOuterMeasure E ≤ p.toOuterMeasure E + .ofReal δ
/-- The random oracle G, with a uniform table of `K` cells per key, and the numbered draws that it gives. A draw whose
number `n` is below `K` and whose label and distribution `read` serves returns the reading of cell `n` of G at the key
of its name. A name draws its key uniformly at its first such draw. Every other draw comes from its distribution, and
a direct call of G returns the table at that key. -/
def hashing : Game Unit (With B K fun _ : Indexed ι L => ℕ) Bool :=
  Hop.box (V := fun _ : Key => Fin K → B) (fun _ => unif _) (fun _ => none : ι → Option Key) (fun
    | .inl (c, n, l, p), s => if h : n < K then (read l p).elim ((·, s) <$> sample p) fun r => do
        let k ← (s c).elim (sample (unif Key)) pure
        let w : Fin K → B ← call k
        pure (r (w ⟨n, h⟩), Function.update s c (some k))
      else (·, s) <$> sample p
    | .inr k, s => (·, s) <$> call k) fun _ => True
variable {Γ : Game I R α} (m : Marking ι L Γ)
variable (B) in
/-- The layer that runs the game of the marking `m` and sends its keyed draws below as calls. It passes calls of G below
unchanged. -/
def Marking.beside : Layer I (With B K R) α Unit (With B K fun _ : Indexed ι L => ℕ) Bool :=
  let up {β : Type} (p : Prog (Indexed ι L ⊕ m.solver.Z) (Two (fun _ => ℕ) m.solver.V) β) :
      Prog ((Indexed ι L ⊕ Key) ⊕ m.solver.Z) (Two (With B K fun _ => ℕ) m.solver.V) β :=
    p.via fun | .inl y => .ask (.inl (.inl y)) .ret | .inr z => .ask (.inr z) .ret
  ⟨m.solver.σ, m.solver.Z, m.solver.V, m.solver.ν, fun i => up (m.solver.first i),
    fun | .inl x, s => up (m.solver.host x s) | .inr k, s => .ask (.inl (.inr k)) fun w => .ret (w, s),
    fun a s => up (m.solver.last a s)⟩
/-- The game of the marking `m`, with its keyed draws read from G through `read`. -/
def Marking.hashed : Game I (With B K R) α := (m.beside B K).comp (hashing K read)
variable (B I R α) in
/-- The layer that answers calls of G from a uniform table of its own and passes all other calls on. -/
def apartG : Layer I (With B K R) α I R α :=
  ⟨Unit, Key, fun _ => Fin K → B, fun _ => unif _, fun i => pure (i, ()),
    fun | .inl x, u => (·, u) <$> call (Sum.inl x) | .inr k, u => (·, u) <$> call (Sum.inr k), fun a _ => pure a⟩
/-- Marks the calls of the game's oracles by `o`, and marks every call of G. -/
abbrev marked (o : Q → Bool) : Q ⊕ Key → Bool := Sum.elim o fun _ => true
def Hashed : Prop := ∀ (ι L I Q α B : Type) (R : Q → Type) [Fintype ι] [Fintype B] [Nonempty B] (Γ : Game I R α)
  (m : Marking ι L Γ) K (read : L → PMF ℕ → Option (B → ℕ)) (o : Q → Bool) (k : ℕ) δ A (v : Gains), 0 ≤ δ → Reads read δ →
  Γ.Profile o (fun _ => false) (fun _ => k) → v.Bounds (marked o) A → let N : ℝ := Fintype.card ι
  Near ((m.hashed K read).chance A) (Γ.chance ((apartG I α B R K).run A) + N * K * δ) (v.hideX (max k 1) 0 (N / 2 ^ 512))
    (v.hideE (max k 1) 0 (N / 2 ^ 512) + N ^ 2 / 2 ^ 513)
def Passing : Prop := ∀ (ι L I Q α B : Type) (R : Q → Type) [Fintype B] [Nonempty B] K (o : Q → Bool),
  (∀ (Γ : Game I R α) (m : Marking ι L Γ) (read : L → PMF ℕ → Option (B → ℕ)) k, Γ.Profile o (fun _ => false) (fun _ => k) →
    (m.hashed K read).Profile (marked o) (fun _ => false) fun _ => max k 1) ∧
  let S := apartG I α B R K
  (∃ ans, S.Reads (marked o) o (fun _ => ()) ans (max · 1)) ∧ S.Steps (marked o) (Sum.elim o fun _ => true) (fun _ => True) 0 ∧
    S.Steps (marked o) (onBelow (!o ·)) (fun _ => True) 1
end MoulinUnaided.Whole.Draws
