import Refine.MoulinMajorityFull.Proof.RelaySteps
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem after_helper_pass (s : St G) (h : Party G) (p : Proc G) (f : Fault) (n : ℕ) (r : RunOf G)
    (key common private' m : Bytes) (hk : r.kind = 2) (hs : r.slots ≠ 0) (hp : r.passed = false)
    (hf : r.round + 1 = packedPassAt) (hw : ¬ ∃ t ∈ r.task s, r.party ∈ t.signers) (hm : m.length ≠ 1) :
    St.after s h p f n r key common private' (some m) = (.sent (leaving m), s.put h (p.dropOwner r.owner)) := by
  have hf' : r.round = 17 := by simp [packedPassAt] at hf; omega
  unfold St.after
  dsimp only
  rw [if_neg hm, if_neg (by simp [hk]), if_neg (by simp [hk]), if_neg (by simp [hk]), if_neg (by simp [hk]),
    if_neg (by simp [hf', readyAt]), if_neg (by simp [hk]), if_neg (by simp [hf', packedPassAt]),
    if_pos ⟨hk, hs, by simp [hp], hf, hw⟩]

theorem after_helper_end (s : St G) (h : Party G) (p : Proc G) (f : Fault) (n : ℕ) (r : RunOf G)
    (key common private' : Bytes) (hk : r.kind = 2) (hs : r.slots ≠ 0) (hp : r.passed = false)
    (hf : r.round + 1 = packedPassAt) (hw : ¬ ∃ t ∈ r.task s, r.party ∈ t.signers) :
    ∀ o : Option Bytes, St.after s h p f n r key common private' o = (.sent (leaving (o.getD [])), s.put h (p.dropOwner r.owner)) := by
  intro o
  cases o with
  | none => simp [St.after, leaving]
  | some m =>
    by_cases hm : m.length = 1
    · have hne : m ≠ [] := by intro e; rw [e] at hm; simp at hm
      simp only [St.after, hm, if_true, hk, true_or, Option.getD_some, leaving, if_neg hne]
    · rw [after_helper_pass s h p f n r key common private' m hk hs hp hf hw hm]; rfl
end Refine.MoulinMajorityFull
