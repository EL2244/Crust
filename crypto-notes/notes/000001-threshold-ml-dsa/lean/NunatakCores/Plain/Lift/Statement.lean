import NunatakCores.Lift.Statement
import NunatakCores.Plain.Statement.Attempt
/-! # Cores with the hash left alone: the engine's rule for the lift, on values

The rules and coins of `NunatakCores.Lift.Statement`, with the rule for a block of the exact form: the carry reads `b₂` middle digits against
`J = ⌊(2^(b₂ + 5) D + q)/2q⌋`, and the lower range has no 16. -/
noncomputable section
namespace NunatakCores.Plain.Lift
open Common Classical
open MoulinCores (Engine Word)
open NunatakCores.Lift (least place)

def reply (b₂ D : ℕ) : ℕ := (2 ^ (b₂ + 5) * D + q) / (2 * q)
/-- A pair of residue and coins that no batch gives takes the lift that lies first above the remainder. -/
def onto (e e' : Engine) (b₂ slots : ℕ) (slot : Vec 6 (Fin slots)) : Profile :=
  let p := NunatakCores.Lift.onto e e' 0 b₂ slots slot
  { p with
    below' := fun i => least e' (e'.seat i).2
    lift' := fun _ _ D ξ' ω i => let x := ξ' i + 16 * (D i : Fq); let ϱ := ⌈rest p (D i)⌉
      if ξ' i = e'.residues ω.2 i then e'.liftOf (b₂ + 4) (b₂ + 4) (ω.2 (e'.seat i).1) (e'.seat i).2 (reply b₂ (D i)) x else ϱ + (x - ϱ).val }
/-- The premises on an engine for blocks: those of `Engine.Ok` on rank and ranges, with `b₂` middle digits. -/
def Serves (e' : Engine) (b₂ : ℕ) : Prop := Engine.Ok { e' with cuts := [] } 4 4 ∧ b₂ ≤ e'.b ∧ e'.cuts.sum = b₂
/-- **Lemma 1** (the range of the lift of a block), on values. -/
def InRange : Prop := ∀ (e' : Engine) (p : Profile) (B : Fin e'.dealers → Word) (l : Fin e'.lines) (D : Fq), Serves e' p.r₂ →
  let x := e'.residue B l + 16 * D; let n := e'.liftOf (p.r₂ + 4) (p.r₂ + 4) B l (reply p.r₂ D.val) x
  (n : Fq) = x ∧ rest p D - least e' l ≤ n ∧ n < rest p D + q + e'.above l
/-- **The engines fit the ideal steps.** Coins are those of the coarse form. -/
def Fits : Prop := ∀ (e e' : Engine) (b₂ slots : ℕ) (slot : Vec 6 (Fin slots)) (w : Widths), e.Ok 4 4 → Serves e' b₂ →
  1 ≤ w.T ∧ 1 ≤ w.W ∧ 1 ≤ w.I ∧ 1 ≤ w.W' ∧ 1 ≤ w.I' → 188 ≤ 16 * w.R' + 15 * w.T → let p := onto e e' b₂ slots slot
  Ok p w ∧ ∀ v v' D ξ' i, ∀ ω ∈ (p.coins' v ξ').support,
    p.lift' v v' D ξ' ω i = e'.liftOf (b₂ + 4) (b₂ + 4) (ω.2 (e'.seat i).1) (e'.seat i).2 (reply b₂ (D i)) (ξ' i + 16 * (D i : Fq))
end NunatakCores.Plain.Lift
