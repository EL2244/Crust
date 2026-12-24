import LowerBounds.Rounds.Proof.OneOracleFamily
/-! The events of the family that the coupling compares with the one oracle: the session of a member signs, a host of
a coalition hashes its point, and the forger with a guess wins on the whole oracle. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle Fips204

variable {n ℓ nb : ℕ} {Ω St Msg Cl : Type} [Inhabited St]

namespace Signer
variable (S : Signer n ℓ nb Ω St Msg) (X₀ : Xof) (b : Bound) (c₀ : Chal) (T : Move (Pk × (Fin n → St)) Cl) (D f : ℕ)

/-- The set-up of the member `r`, on the points `H`. -/
def famSetup (r : Fam ℓ nb) (ω : Ω) (H : Str 64 → W1 → Str 48) : (Pk × (Fin n → St)) × List (Str 64) :=
  (S.setup ω).run (merge r.1 H)

/-- The table of the session on `μ` of the member `r`. -/
def famO (r : Fam ℓ nb) (ω : Ω) (μ : Str 64) (H : Str 64 → W1 → Str 48) : Input ℓ → Answer nb :=
  merge (famTable r (S.famSetup r ω H).1.1 μ) H

/-- The format of the member `r` under the key `pk`. -/
def famFmt (r : Fam ℓ nb) (pk : Pk) : Format W1 (Str 48) Chal Bytes := ballFmt (withStream X₀ (streamsOf r.1)) b c₀ pk.1

/-- The session on `μ` of the member `r` signs at a point `w` that moves for the coalition `F`, and a host in `F` queries this point in a useful step. -/
def famHashesE (F : Finset (Fin n)) (r : Fam ℓ nb) (μ : Str 64) (ω : Ω) (H : Str 64 → W1 → Str 48) : Prop :=
  let s := S.famSetup r ω H
  let O := S.famO r ω μ H
  ∃ σ w, (S.session (r.2 μ) (fun _ _ => True) s.1.2 D).run O = some σ ∧
    (famFmt X₀ b c₀ r s.1.1).Lands (H μ) (some σ) w ∧
    Moves X₀ b c₀ T (S.view F s.1) w ((famFmt X₀ b c₀ r s.1.1).chal σ.1) σ.2 ∧
    ∃ e ∈ (S.session (r.2 μ) (S.net.Useful D) s.1.2 D).tr O, e.2 ∈ F ∧ asPoint e.1 = some (μ, w)

/-- The set-up, with its queries marked `none`, then the useful steps of the session on `μ` of the member `r`, on the
whole oracle. The result holds the key and the signature. -/
def famProg (r : Fam ℓ nb) (ω : Ω) (μ : Str 64) :
    Tree (Option (Fin n)) (Str 64 × W1) (Str 48) (Pk × Option (Str 48 × Bytes)) :=
  ((expose r.1 (S.setup ω)).relabel (fun _ => none) id).bind fun s =>
    ((expose (famTable r s.1.1 μ) (S.session (r.2 μ) (S.net.Useful D) s.1.2 D)).relabel some id).map fun o => (s.1.1, o)

/-- The chance that the forger with guess `t`, which holds the coordinator alone, wins on the whole oracle of the member
`r`: the form of `FreshOmitted`, with the set-up's queries honest. -/
def famGuess [Fintype Ω] (r : Fam ℓ nb) (t : ℕ) : ℝ :=
  pr fun x : Str 64 × Ω × Str 64 × (Str 64 → W1 → Str 48) =>
    let (μ', ω, μ, H) := x
    let o := redirect (fun l => l = none ∨ ∃ h, l = some h ∧ h ≠ S.coord) (H μ) (H μ') t
      (onRow μ H (S.famProg D r ω μ))
    μ' ≠ μ ∧ (famFmt X₀ b c₀ r o.1).Valid (H μ') o.2

end Signer
end LowerBounds.Rounds
