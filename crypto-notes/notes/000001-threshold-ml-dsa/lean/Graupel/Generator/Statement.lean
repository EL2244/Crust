import Common.Oracle
import Common.Dist
/-! # The generator follows from LWE with one noise distribution

The generator holds a secret vector `k r o` for each row `r` and orbit `o`. A query names an orbit and one step map for
each row. Its answer shows a uniform vector `a`, which all rows share, and the value of each row's map at `⟨a, k r o⟩` mod `p`.
If `p` is prime and each arc has `w` residues or more, telling these values from values at uniform residues is at least as hard as
decision LWE mod `p` in one dimension less, with noise from the ramp on `w` values. The reduction takes one LWE sample
for each query, and the loss is the count of rows.

The design has `p = 769`, `n + 1 = 768`, `w = 16`, 60 rows and two orbits. So it assumes decision LWE mod 769 in
dimension 767 with noise on 16 values. This is not an instance of ML-DSA's own proof. Bounded noise falls to linear
algebra once about `2 ^ 109` samples are given, so the count of samples is part of the assumption: `2 ^ 64` blocks of
`2 ^ 11` vectors take `2 ^ 75` samples. The game draws fresh uniform vectors and hidden uniform secrets. That the
design's vectors are fresh (a random oracle at names that do not repeat) and that its seed is hidden and near uniform are
steps of the design's proof, and not of this claim. `Blocks` joins whole blocks to this game. -/
noncomputable section
namespace Graupel.Generator
open Common Classical Matrix
open scoped ENNReal
variable {p n w R O : ℕ} {J : Type}

/-- The ramp on `0, .., w - 1`: the mass at `i` is in proportion to `w - i`. -/
def ramp (w : ℕ) [NeZero w] : PMF (Fin w) :=
  let m : Fin w → ℝ≥0∞ := fun i => (w - i.val : ℕ)
  if h : tsum m ≠ 0 ∧ tsum m ≠ ⊤ then .normalize m h.1 h.2 else pure 0

/-- A step map on the residues mod `p`: from `lo` on, arc `c` has `len c ≥ w` residues, and the map is `val c` there. -/
structure Steps (p w : ℕ) (J : Type) where
  (lo : ZMod p) (arcs : ℕ) (len : Fin arcs → ℕ) (val : Fin arcs → J)
  (wide : ∀ c, w ≤ len c) (total : ∑ c, len c = p)
/-- The arc that holds the residue `y`. -/
def Steps.arc [NeZero p] (f : Steps p w J) (y : ZMod p) : Fin f.arcs :=
  (finSigmaFinEquiv.symm (Fin.cast f.total.symm ⟨(y - f.lo).val, ZMod.val_lt _⟩)).1
/-- The value of the map at `y`. -/
def Steps.at [NeZero p] (f : Steps p w J) (y : ZMod p) : J := f.val (f.arc y)
/-- The first residue of arc `c`. -/
def Steps.first (f : Steps p w J) (c : Fin f.arcs) : ZMod p := f.lo + (∑ d ∈ Finset.Iio c, f.len d : ℕ)

variable [Fact p.Prime] [NeZero w]

/-! ## The two problems -/
/-- An oracle that draws a secret once, and gives a fresh sample at each call. -/
def samples {Q σ : Type} {A : Q → Type} (secret : PMF σ) (draw : σ → (x : Q) → PMF (A x)) : Env Q A :=
  ⟨σ, secret, fun x s => (·, s) <$> draw s x⟩

/-- An LWE sample in dimension `n`. -/
abbrev Sample (p n : ℕ) := (Fin n → ZMod p) × ZMod p
/-- Decision LWE mod `p` with a uniform secret and noise from the ramp. The count of samples is that of `B`'s calls. -/
def lweRamp (p n w : ℕ) [Fact p.Prime] [NeZero w] (B : Prog Unit (fun _ => Sample p n) Prop) : ℝ :=
  (samples (unif (Fin n → ZMod p)) fun s _ => do
    let a ← unif (Fin n → ZMod p); let e ← ramp w
    pure (a, a ⬝ᵥ s + e.val)).Pr B -
  (samples (pure ()) fun _ _ => unif (Sample p n)).Pr B

/-- A query names an orbit and a step map for each row. -/
abbrev Query (p w R O : ℕ) (J : Type) := Fin O × (Fin R → Steps p w J)
/-- The answer is the shared vector and one value for each row. -/
abbrev Answer (p n R : ℕ) (J : Type) := (Fin (n + 1) → ZMod p) × (Fin R → J)
abbrev Distinguisher (p n w R O : ℕ) (J : Type) := Prog (Query p w R O J) (fun _ => Answer p n R J) Prop
abbrev Secrets (p n R O : ℕ) := Fin R → Fin O → Fin (n + 1) → ZMod p
/-- The generator's game: values at inner products with uniform secrets, or values at uniform residues. -/
def generator (D : Distinguisher p n w R O J) : ℝ :=
  (samples (unif (Secrets p n R O)) fun k x => do
    let a ← unif (Fin (n + 1) → ZMod p)
    pure (a, fun r => (x.2 r).at (a ⬝ᵥ k r x.1))).Pr D -
  (samples (pure ()) fun _ x => do
    let a ← unif (Fin (n + 1) → ZMod p); let u ← unif (Fin R → ZMod p)
    pure (a, fun r => (x.2 r).at (u r))).Pr D

/-! ## The reduction -/
/-- A direction and a place in an arc of `L ≥ w` residues. A ramp that falls from the place (`true`) or rises to it
(`false`) then ends at a uniform place of the arc. Out of `2 L`, the ramps that fall from `s` and that rise to
`s + w`, for `s < L - w`, have weight 1 each, and the ramp that falls from 0 and the one that rises to `L - 1` have `w` more. -/
def split (w L : ℕ) [NeZero w] : PMF (Bool × ℕ) :=
  (fun | .inl _ => (true, 0) | .inr (.inl _) => (false, L - 1)
       | .inr (.inr (s, true)) => (true, s.val) | .inr (.inr (s, false)) => (false, s.val + w)) <$>
    unif (Fin w ⊕ Fin w ⊕ Fin (L - w) × Bool)
/-- From one LWE sample `(a, b)` on `s`: a vector `v`, and the value of the map `f` at `⟨v, (1, s)⟩`. The arc is picked
first, and the first coordinate of `v` moves the inner product into it. -/
def plant (f : Steps p w J) (ab : Sample p n) : PMF ((Fin (n + 1) → ZMod p) × J) := do
  let c := f.arc (← unif (ZMod p)); let (falls, z) ← split w (f.len c)
  pure (if falls then vecCons (f.first c + z + ab.2) (-ab.1) else vecCons (f.first c + z - ab.2) ab.1, f.val c)
/-- The answer to one query from one LWE sample on `s`. Row `h` has the secret `P o (1, s)` in orbit `o`. Rows before `h` take
uniform residues, and rows after it take the secrets `k`. The inverse of `P o` is the same at each query, so a program
computes it once for each orbit. -/
def answer (h : Fin R) (P : Fin O → GL (Fin (n + 1)) (ZMod p)) (k : Secrets p n R O) (x : Query p w R O J) :
    Prog Unit (fun _ => Sample p n) (Answer p n R J) := do
  let ab ← call (); let (v, j) ← sample (plant (x.2 h) ab); let u ← sample (unif (Fin R → ZMod p))
  let a := v ᵥ* ((P x.1)⁻¹).val
  pure (a, fun r => if r = h then j else (x.2 r).at (if r < h then u r else a ⬝ᵥ k r x.1))
/-- The reduction for row `h`. It draws a uniform invertible matrix for each orbit and secrets other than zero, and it
answers each query from one sample. -/
def reduction (h : Fin R) (D : Distinguisher p n w R O J) : Prog Unit (fun _ => Sample p n) Prop := do
  let P ← sample (unif (Fin O → GL (Fin (n + 1)) (ZMod p)))
  let k ← sample (given (unif (Secrets p n R O)) fun k => ∀ r o, k r o ≠ 0)
  D.via (answer h P k)

/-- The generator's advantage is the sum of `R` advantages against LWE, up to the chance that some secret is zero. Each
reduction asks for as many samples as the distinguisher does. -/
def Claim : Prop :=
  ∀ (p n w R O : ℕ) [Fact p.Prime] [NeZero w] (J : Type) (D : Distinguisher p n w R O J),
    |generator D - ∑ h : Fin R, lweRamp p n w (reduction h D)| ≤ R * O / (p : ℝ) ^ (n + 1) ∧
    ∀ h m, D.Calls (fun _ => true) m → (reduction h D).Calls (fun _ => true) m
end Graupel.Generator
