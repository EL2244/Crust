import OneRound.Game

/-! The games of the primitives: PRF, hiding and binding, each relative to a random oracle `Y` that the primitive and its
adversary may query. An adversary draws its coins from `R`. -/

open scoped BigOperators Classical

namespace OneRound

variable {X X' : Type} {α : Type}

/-- Two oracles side by side. -/
@[reducible] def Both (Y : X → Type) (Z : X' → Type) : X ⊕ X' → Type
  | .inl x => Y x
  | .inr x => Z x

variable {Y : X → Type} {Z : X' → Type}

def Oracle.both (O : Oracle Y) (O' : Oracle Z) : Oracle (Both Y Z)
  | .inl x => O x
  | .inr x => O' x

noncomputable instance [∀ x, Fintype (Y x)] [∀ x, Fintype (Z x)] : ∀ x, Fintype (Both Y Z x)
  | .inl _ => inferInstance
  | .inr _ => inferInstance

instance [∀ x, Nonempty (Y x)] [∀ x, Nonempty (Z x)] : ∀ x, Nonempty (Both Y Z x)
  | .inl _ => inferInstance
  | .inr _ => inferInstance

def Alg.inl (x : X) : Alg (Both Y Z) (Y x) := .ask (.inl x) .ret

def Alg.inr (x : X') : Alg (Both Y Z) (Z x) := .ask (.inr x) .ret

/-- The same algorithm, with a second oracle that it does not use. -/
def Alg.left (A : Alg Y α) : Alg (Both Y Z) α := A.sub .inl

/-- The same algorithm, with the answer to its first query to the second oracle used again for later ones. -/
def Alg.once {Γ : Type} : Alg (Both Y fun _ : X' => Γ) α → Alg (Both Y fun _ : X' => Γ) α
  | .ret a => .ret a
  | .ask (.inl x) next => .ask (.inl x) fun y => (next y).once
  | .ask (.inr x) next => .ask (.inr x) fun γ => (next γ).sub fun
    | .inl x => .inl x
    | .inr _ => .ret γ

variable [Fintype X] [∀ x, Fintype (Y x)] {R : Type} [Fintype R]

section PRF
variable {Key In V : Type} [Fintype Key] [Fintype In] [Fintype V] (F : Key → In → Alg Y V)

/-- The advantage in telling `F` under one uniform key from a uniform function. -/
noncomputable def prfAdv (B : R → Alg (Both Y fun _ : In => V) Bool) : ℝ :=
  |Pr (fun ((O, key, r) : Oracle Y × Key × R) => (B r).run (O.both fun x => (F key x).run O) = true) -
    Pr fun ((O, f, r) : Oracle Y × (In → V) × R) => (B r).run (O.both f) = true|

/-- The PRF `F(key; x) = H(key, x)`, for a domain of the oracle beside `Y`. -/
def hashPRF (key : Key) (x : In) : Alg (Both Y fun _ : Key × In => V) V := .inr (key, x)

/-- From an adversary against one key for each `j : ι` to an adversary against one key: the function at `i` is the
challenge, those in `J` are uniform, and the others are `F`. -/
noncomputable def hybrid {ι : Type} (B : R → Alg (Both Y fun _ : ι × In => V) Bool) (J : Finset ι) (i : ι) :
    R × (ι → Key) × (ι → In → V) → Alg (Both Y fun _ : In => V) Bool
  | (r, key, f) => (B r).sub fun
    | .inl x => .inl x
    | .inr (j, x) => if j = i then .inr x else if j ∈ J then .ret (f j x) else (F (key j) x).left

end PRF

/-- A commitment scheme for elements of `F`, with contexts. -/
structure Commitment (Y : X → Type) (Ctx F : Type) where
  (Rand Γ Opening : Type)
  [finite : Fintype Rand]
  [nonempty : Nonempty Rand]
  [finiteΓ : Fintype Γ]
  [inhabited : Inhabited Opening]
  commit : Ctx → F → Rand → Alg Y (Γ × Opening)
  opens : Ctx → Γ → F → Opening → Alg Y Bool
  complete : ∀ O c x ρ, (opens c ((commit c x ρ).run O).1 x ((commit c x ρ).run O).2).run O = true

attribute [instance] Commitment.finite Commitment.nonempty Commitment.finiteΓ Commitment.inhabited

variable {Ctx F : Type} (Com : Commitment Y Ctx F)

/-- The advantage in telling a commitment to `x` from one to 0, for one chosen pair of a context and `x`. -/
noncomputable def hideAdv [Zero F] (B : R → Alg (Both Y fun _ : Ctx × F => Com.Γ) Bool) : ℝ :=
  |Pr (fun ((O, ρ, r) : Oracle Y × Com.Rand × R) =>
      (B r).once.run (O.both fun p : Ctx × F => ((Com.commit p.1 p.2 ρ).run O).1) = true) -
    Pr fun ((O, ρ, r) : Oracle Y × Com.Rand × R) =>
      (B r).once.run (O.both fun p : Ctx × F => ((Com.commit p.1 0 ρ).run O).1) = true|

/-- The probability of finding one string with openings to two values, under any two contexts. -/
noncomputable def bindAdv (B : R → Alg Y (Option (Com.Γ × (Ctx × F × Com.Opening) × Ctx × F × Com.Opening))) : ℝ :=
  Pr fun ((O, r) : Oracle Y × R) => ∃ γ c x ω c' x' ω', (B r).run O = some (γ, (c, x, ω), c', x', ω') ∧ x ≠ x' ∧
    (Com.opens c γ x ω).run O = true ∧ (Com.opens c' γ x' ω').run O = true

end OneRound
