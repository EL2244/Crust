import Common.Channels.Statement
/-! # The running digest, and the figure

Parties do not hash a whole view at once. A digest starts at the hash of the session's name and takes in each common part
of a reply. A collision of this digest gives a collision of the hash, found by walking both chains back. -/
noncomputable section
namespace Common.Channels
open Classical
variable {O S C D V : Type} {RO : O → Type} (h : S ⊕ D × C → D)

/-- The digest of the name `s` and the common parts so far, newest first. The two kinds of input carry different labels. -/
def chain (s : S) : List C → D
  | [] => h (.inl s)
  | c :: l => h (.inr (chain s l, c))
/-- The input of the last call of the hash. -/
def lastInput (s : S) : List C → S ⊕ D × C
  | [] => .inl s
  | c :: l => .inr (chain h s l, c)
/-- The last inputs at which two chains differ. -/
def parting (s s' : S) : List C → List C → (S ⊕ D × C) × (S ⊕ D × C)
  | c :: l, c' :: l' => if chain h s l = chain h s' l' ∧ c = c' then parting s s' l l'
      else (lastInput h s (c :: l), lastInput h s' (c' :: l'))
  | l, l' => (lastInput h s l, lastInput h s' l')
/-- **The running digest.** Let `read` give each view its name and its list of common parts, one to one. -/
def Running : Prop := ∀ (O S C D V : Type) (RO : O → Type) (E : Env O RO) (h : S ⊕ D × C → D) (read : V → S × List C)
  (B : Prog O RO (V × V)), Function.Injective read →
  collision E (fun v => pure (chain h (read v).1 (read v).2)) B ≤ collision E (fun x => pure (h x))
    ((fun p => parting h (read p.1).1 (read p.2).1 (read p.1).2 (read p.2).2) <$> B)
/-- With tags of 256 bits and openings and fingerprints of 512 bits, the guesses cost under `2^-149` at `2^72` steps,
256 parties a round, 256 acts a step and `2^180` calls of `G`. -/
def Figure : Prop := ∀ (τ : Threshold.Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ) (n q b : ℕ),
  Fintype.card Γ.Tag = 2 ^ 256 → Fintype.card Γ.Rnd = 2 ^ 512 → Fintype.card Γ.Fp = 2 ^ 512 → ρ.N ≤ 256 → b ≤ 256 →
  n ≤ 2 ^ 72 → q ≤ 2 ^ 180 → guesses Γ n q b ≤ 1 / 2 ^ 149
end Common.Channels
