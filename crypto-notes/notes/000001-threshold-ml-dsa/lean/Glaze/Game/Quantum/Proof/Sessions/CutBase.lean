import Glaze.Game.Quantum.Proof.Sessions.Plan
/-! # Sessions against quantum calls: the steps of the parties over the desk, by cases -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting}

/-- How the calls of party `i` reach the desk, the hash and the check. -/
def hand (i : Party Γ.ρ) : (x : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Sess.Pools Γ → Over Γ (Two (Hashes Γ) Ask.Ans x × Sess.Pools Γ)
  | .inl (.inl y), z => (·, z) <$> hash y
  | .inl (.inr y), z => (·, z) <$> desk (.look y)
  | .inr x, z => checked (some i) x z
abbrev Drawn := Option ((ℤ × MeasureTheory.Measure (Vec 257)) × Pair)
/-- The draws of a block at Commit, with the pads from `pad`. -/
def drawing (k : Public) (i : Party Γ.ρ) (v : Vault Γ) (id : B32) (S : Finset (Party Γ.ρ)) (b : ℕ) (pad : Fin Γ.ρ.K → Calls Γ (Pad 10)) :
    Calls Γ (Block Γ (Drawn × Pad 10)) := each Γ.ρ.K fun n => do
  match ← Game.ask (.twist id (number b n)), v.listed (id, number b n) with
  | some w, some p => do
    let d ← sample (committed Γ.ρ k.1.2 (Γ.Δ.rest v.key S i) p (w i)); pure (some d, cells (image k.1.2 d.2) + (← pad n))
  | _, _ => pure (none, 0)
/-- The vault with the draws of a block. -/
def stored (v : Vault Γ) (id : B32) (b : ℕ) (r : Block Γ (Drawn × Pad 10)) : Vault Γ :=
  { v with drawn := fun x => if h : ∃ n, x = (id, number b n) then (r h.choose).1 else v.drawn x }
variable (U : Finset (Party Γ.ρ)) (k : Public) (i : Party Γ.ρ) (s : Sess.Real Γ)
theorem operate_commit (v : Vault Γ) (id S b) : operate k i (.commit id S b) v = (do
    let sd ← sample (Common.unif B32); let cm ← ora (.padCommit id i b sd)
    let r ← drawing k i v id S b fun n => ora (.cellPad id i b sd n)
    pure ((cm, fun n => (r n).2), { stored v id b r with seed := update v.seed (id, b) sd })) := rfl
theorem parties_commit (id S b) : parties U k (.act i (.commit id S b)) s = (do
    let c ← desk (.seal (id, b, i))
    let r ← (drawing k i (s.vault i) id S b fun n => pure (c.2 n)).serve (hand i) s.pools
    pure ((c.1, fun n => (r.1 n).2), ⟨update s.vault i (stored (s.vault i) id b r.1), r.2⟩)) := rfl
/-- The operations that name no handle. -/
def Direct : Op Γ → Prop | .commit .. | .open .. | .respond .. => False | _ => True
theorem parties_direct {x : Op Γ} (h : Direct x) : parties U k (.act i x) s =
    (fun r => (r.1.1, ⟨update s.vault i r.1.2, r.2⟩)) <$> (operate k i x (s.vault i)).serve (hand i) s.pools := by
  cases x <;> first | exact h.elim | rfl

end Glaze.Game.Quantum.Sessions.Cutting
