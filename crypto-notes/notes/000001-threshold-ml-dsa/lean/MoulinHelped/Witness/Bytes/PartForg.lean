import MoulinHelped.Witness.Bytes.PartKind
noncomputable section
namespace MoulinHelped.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Witness (small small_ok mem_small_C)
open Common.Hop (fixed_bind fixed_pure fixed_map)

def pwDg : Transcript G₁ := ⟨.batch {j₁} key₁ ⟨0, 0, 0, {G₁.point j₁}⟩, []⟩
def pwWaves : List (ℕ × Transcript G₁ × Bytes × Bytes) := [(key₁.keyNo, pwDg, [], [])]
def pwTags : Bool → List (Tag G₁) | true => [] | false => [(j₁, pwDg, 0)]
def pwOpened : Bool → List (Party G₁ × Bytes) | true => [(j₁, [])] | false => []

theorem pw_keep : pwDg.task.signers \ G₁.corrupt = {j₁} := by
  have : pwDg.task.signers = {j₁} := by simp [pwDg, Task.signers, Finset.filter_singleton]
  rw [this]; exact sdiff_eq_self_of_disjoint (disjoint_singleton_left.2 j₁_honest)

theorem pw_verdict (b : Bool) : fixed (flat₀ tab₀) (adversaryWins false (.forged 0 [] σ₀) (stOf key₁ (pwTags b) pwWaves)) =
    PMF.pure b := by
  rw [verdict_eq (flat₀ tab₀) _ 0 [] σ₀ (j₁, key₁, 0) rfl]
  congr 1
  cases b
  · refine decide_eq_false fun ⟨_, h⟩ => h _ List.mem_cons_self rfl (fun j hj => ?_) rfl
    rw [pw_keep, mem_singleton] at hj
    exact .inl ⟨(j₁, pwDg, 0), by simp [stOf, pwTags], hj.symm, rfl⟩
  · refine decide_eq_true ⟨verifies₀ _ _ _, fun w hw _ hs => ?_⟩
    simp only [stOf, pwWaves, List.mem_singleton] at hw
    subst hw
    rcases hs j₁ (by rw [pw_keep]; exact mem_singleton_self _) with ⟨τ, hτ, -⟩ | hm
    · simp [stOf, pwTags] at hτ
    · simp [stOf] at hm

theorem pw_unapproved (b : Bool) : fixed (flat₀ tab₀) (unapproved ((0, [], σ₀), (true, .shareModQ 0 0), heldOf key₁ (pwOpened b))
    (stOf key₁ (pwTags b) pwWaves)) = PMF.pure (!b) := by
  rw [unapproved_eq (flat₀ tab₀) _ _ (j₁, key₁, 0) rfl]
  congr 1
  cases b
  · refine decide_eq_true ⟨verifies₀ _ _ _, fun w hw _ _ => ?_⟩
    simp only [stOf, pwWaves, List.mem_singleton] at hw
    subst hw
    exact ⟨j₁, by rw [pw_keep]; exact mem_singleton_self _, by simp [heldOf, pwOpened]⟩
  · refine decide_eq_false fun ⟨_, h⟩ => ?_
    obtain ⟨j, hj, hn⟩ := h (key₁.keyNo, pwDg, [], []) (by simp [stOf, pwWaves]) rfl rfl
    rw [pw_keep, mem_singleton] at hj
    subst hj
    exact hn (by simp [heldOf, pwOpened])

theorem forged : Forged := by
  intro b
  refine ⟨G₁, flat₀ tab₀, pwOut (.inl (.forged 0 [] σ₀)) key₁ (pwOpened b), stOf key₁ (pwTags b) pwWaves, 0, [], σ₀, ok₁, rfl,
    pw_verdict b, pw_unapproved b, pw_alone _ _ _ _ _ _ ?_⟩
  simp only [outputWins]
  rw [fixed_or _ _ _ (pw_verdict b) (pw_unapproved b)]
  cases b <;> rfl
end MoulinHelped.OnBytes.Witness
