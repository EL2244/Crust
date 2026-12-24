import Refine.MoulinMajorityFull.Proof.JoinPlanReads
import Refine.MoulinMajorityFull.Proof.JoinPlanStartPacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup}

theorem RunOf.listedAll_k {r : RunOf G} {l : List (ℕ × Bytes × Bytes)} {t : MoulinMajority.Task G} (h : r.ListedAll l t)
    (hk : r.kind = 2) (hp : r.passed = false) (hs : r.slots ≠ 0) : t.slots ≠ 0 := by
  obtain ⟨S, key, K, e, -, -, hK⟩ := h (Or.inl hk)
  subst e; subst hK
  simp [hp, hs, Task.slots]

theorem Task.after_k_zero (t : MoulinMajority.Task G) (hk : t.slots ≠ 0) : t.afterCommit.slots = 0 := by
  rcases t with ρ | ⟨S, key, ⟨K, _ | k, w⟩⟩ | ⟨S, key, ρ⟩ <;> simp_all [Task.afterCommit, Task.slots]

theorem after_pass_tie {β : Type} {X : Tables} {view : β → Ending} {d : Duty G} {t : MoulinMajority.Task G} {r r' : RunOf G}
    {k : Cont G β} {H : Here G} {rs : List (ℕ × Bytes × Bytes)}
    (hL : r.ListedAll rs t) (hk : r.kind = 2) (hp0 : r.passed = false) (hs : r.slots ≠ 0)
    (hP : RoundPlanAll X view d t r' k) (hAt : r'.At t.afterCommit H) (hp : r'.passed = true) (hw : r'.party ∈ t.signers)
    (hk' : r'.kind = 2) (parts : r'.parts = r.parts) (slots : r'.slots = r.slots) (w : r'.w = r.w) :
    RoundPlanAll X view d t.afterCommit r' k ∧ r'.At t.afterCommit H ∧ r'.ListedAll rs t.afterCommit :=
  ⟨RoundPlan.all (Task.after_k_zero t (RunOf.listedAll_k hL hk hp0 hs)) (RoundPlanAll.after hP hp hw hk'), hAt,
    hL.pass hp0 parts slots w hp (fun _ => Or.inl hk)⟩
end Refine.MoulinMajorityFull
