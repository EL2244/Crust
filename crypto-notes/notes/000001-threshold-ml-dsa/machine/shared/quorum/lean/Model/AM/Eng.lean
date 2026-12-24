import Model.AM.Defs
/-! One run in which places are corrupted. -/
namespace E2E.AD
open MM Fields Classical Skel

/-- N holds the sizes of the committees. -/
inductive NQ
  | init (R : Par) (N : Nat × Nat)
  | act (x : RunIn)
  | corruption (i : Id)
inductive EA
  | out (o : RunOut)
  | opened (ω : Om)
abbrev ES := Par × Om × RunSt
/-- A place from 128 on in a run that is no resharing. -/
def far (R : Par) (i : Id) : Bool := decide (R.kind ≠ .reshare) && decide (128 ≤ i.val)
/-- What a corruption reveals of the table ω. -/
def shows (R : Par) (i : Id) (ω : Om) : Om := if far R i then Om.zero else slice R.C i ω
noncomputable def stA : Step (Option ES) NQ EA := fun s q => match s, q with
  | none, .init R _ => if R.Ok then (unifT Om).map fun ω => (.out .quiet, some (R, ω, .init)) else .zero
  | some (R, ω, t), .act x => .pure (.out (R.step ω t x).1, some (R, ω, (R.step ω t x).2))
  | some (R, ω, t), .corruption i => .pure (.opened (shows R i ω), some (R.addC i, ω, release R.C ω t i))
  | _, _ => .zero
/-- The real engine. -/
noncomputable def engA : Sys NQ EA := ⟨Option ES, .pure none, stA⟩
/-- The number of sets of at most k among n. -/
def UB.B : Nat → Nat → Nat
  | 0, _ => 1
  | _ + 1, 0 => 1
  | n + 1, k + 1 => B n (k + 1) + B n k
theorem UB.B_succ (n k : Nat) : B n k ≤ B n (k + 1) := by
  induction n generalizing k with
  | zero => exact Nat.le_refl _
  | succ n ih => cases k with
    | zero => exact Nat.le_trans (show 1 ≤ B n 0 by cases n <;> exact Nat.le_refl _) (Nat.le_add_left _ _)
    | succ k => exact Nat.add_le_add (ih _) (ih _)
theorem UB.B_more (n : Nat) {k m : Nat} (h : k ≤ m) : B n k ≤ B n m := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (B_succ _ _)
/-- ν bounds the number of sets to which the corrupt set may grow. -/
def Start (ν : Nat) (N : Nat × Nat) (R : Par) : Prop := (∀ j ∈ R.cOld, j.val < N.1) ∧ UB.B N.1 (R.f - R.cOld.length) ≤ ν
def Corruptible (R : Par) (i : Id) : Prop := R.C i = false ∧ (R.addC i).Ok
def Can (N : Nat × Nat) (R : Par) (i : Id) : Prop := Corruptible R i ∧ (i.val < 128 → i.val < N.1)

end E2E.AD
