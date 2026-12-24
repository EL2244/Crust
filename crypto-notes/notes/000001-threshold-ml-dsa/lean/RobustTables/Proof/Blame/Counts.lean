import RobustTables.Proof.Luck.Base

/-! # Runs with counts of calls, and progress within a budget -/
noncomputable section
namespace RobustTables.Blame
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open scoped ENNReal
variable {p : Profile} {X : Firm p}

/-- Calls of the hash, calls of other oracles or tests on keys, and other moves. -/
abbrev Count := ℕ × ℕ × ℕ
/-- The host that passes each call on and adds its fee. -/
def counting {Q : Type} {R : Q → Type} (fee : Q → Count) (x : Q) (n : Count) : Prog Q R (R x × Count) := (·, n + fee x) <$> call x
def moveFee : Bytes ⊕ X.Move → Count | .inl _ => (1, 0, 0) | .inr x => if x.Tries then (0, 1, 0) else (0, 0, 1)
/-- The run of `Progress`. It tells whether the end is not sound, and gives the counts. -/
def idealRun (C C' : Finset p.Party) (Q : ℕ) (key : Key) (H : Bytes → Out) (Z : X.Cheats) (next : Books p → Turn p) (n : ℕ) : X.Whole (Prop × Count) := do
  let r ← played C C' Q key ((Firm.together C Z Q next n).serve (counting moveFee) 0)
  let m ← honestly C' key r.2.1 r.2.2.2 (r.1.1.1.given.map (·.attempt))
  pure (¬ Firm.Sound C next H key r.1.1.1 r.1.1.2 r.2 m, r.1.2)
/-- **Progress on the runs that keep within the counts,** with no premise on other runs. -/
def Budget : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (H : Bytes → Out) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m : ℕ), X.Fine C C' ε →
  mean (lazy (Luck.cellLaw H ν) (idealRun C C' Q key H Z next n) fun _ => none) (fun r => ind (r.1 ∧ r.2 ≤ (h, h', m))) ≤ .ofReal (X.slip ε h' m)

end RobustTables.Blame
