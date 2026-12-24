import RobustTools.Witness.LocksSteps
/-! Notes and locks alone: a test after the lock passes, and one string is no secret. -/
noncomputable section
namespace RobustTools.Witness.LocksAlone
open Finset Function Classical Common Locking Proof
variable {H : Type} [Fintype H] {S : Locking H} (x : S.Name) (j : H) (y : S.Seed)

/-- Holder `j` notes and locks, and its string is tested against its note. -/
def afterLock : Prog S.Act Act.Ans Prop := .ask (.note x j) fun h => .ask (.lock x j) fun s =>
  .ask (.test x {j} (fun _ => h.getD (Classical.arbitrary _)) fun _ => s.getD y) .ret
/-- Holder `j` notes, and the string `y` is tested against its note. -/
def beforeLock : Prog S.Act Act.Ans Prop := .ask (.note x j) fun h =>
  .ask (.test x {j} (fun _ => h.getD (Classical.arbitrary _)) fun _ => y) .ret
/-- The result of a caller. -/
def result (strict : Prop) (A : Prog S.Act Act.Ans Prop) : PMF Prop := (S.oracle.law (A.serve (steps strict) (.start S))).map Prod.fst

variable {x j y}
theorem mem_result {b : Prop} {A : Prog S.Act Act.Ans Prop} {r} (hr : r ∈ (result b A).support) :
    ∃ h s, (r, s) ∈ (lawWith (fun a s => fixed h (steps b a s)) A (.start S)).support := by
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨T, -, hT⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨z', hz', rfl⟩ := (PMF.mem_support_map_iff ..).1 hT
  have := (SeedEngine.Proof.Chain.support_fixed _ T z' hz').2 (fun a => (z'.2 a).getD (Classical.arbitrary _)) fun a v e => by simp [e]
  exact ⟨_, _, Ending.fixed_serve _ _ _ _ ▸ this⟩

theorem noted {b : Prop} {h : S.Hash → S.Dg} (hj : j ∉ S.corrupt) {r} (hr : r ∈ (fixed h (steps b (.note x j) (.start S))).support) :
    ∃ s, r = (some (h (x, j, s)), ⟨update (fun _ _ => none) x (update (fun _ => none) j (some (s, h (x, j, s)))), fun _ _ => False⟩) := by
  simp only [steps, State.start, hj, not_false_eq_true, and_self, if_true] at hr
  obtain ⟨s, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  exact ⟨s, (PMF.mem_support_pure_iff ..).1 hr⟩

theorem tested {b : Prop} {h : S.Hash → S.Dg} {g s t r} (ok : h (x, j, s) = g)
    (hr : r ∈ (fixed h (steps b (.test x {j} (fun _ => g) fun _ => s) t)).support) :
    r.1 ↔ (b → ∀ s', t.noted x j = some (s', g) → t.locked x j) := by
  simp only [steps, toList_singleton, opens, map_eq_pure_bind, Commit.fixed_seq] at hr
  obtain ⟨_, e, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨_, e', e⟩ := (PMF.mem_support_bind_iff ..).1 e
  obtain ⟨_, e'', e⟩ := (PMF.mem_support_bind_iff ..).1 e
  cases (PMF.mem_support_pure_iff ..).1 e'
  cases (PMF.mem_support_pure_iff ..).1 e''
  cases (PMF.mem_support_pure_iff ..).1 e
  cases (PMF.mem_support_pure_iff ..).1 hr
  simp [ok]

/-- **A test after the lock passes,** in the steps and in the strict steps. -/
theorem locksPlay (hj : j ∉ S.corrupt) (strict : Prop) : ∀ r ∈ (result strict (afterLock x j y)).support, r := fun r hr => by
  obtain ⟨h, s, hr⟩ := mem_result hr
  obtain ⟨_, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨t, rfl⟩ := noted hj h₁
  obtain ⟨_, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 h₁
  obtain ⟨a, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  cases (PMF.mem_support_pure_iff ..).1 hr
  exact (tested (by simp) h₁).2 fun _ _ _ => .inr ⟨rfl, rfl, by simp⟩

/-- **Control: one string.** A test before the lock passes in the steps and fails in the strict steps, for each size of digests. So the
bound needs its term for strings. -/
theorem knownString [Subsingleton S.Seed] (hj : j ∉ S.corrupt) :
    (∀ r ∈ (result False (beforeLock x j y)).support, r) ∧ ∀ r ∈ (result True (beforeLock x j y)).support, ¬ r := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩ <;>
  · obtain ⟨h, s, hr⟩ := mem_result hr
    obtain ⟨_, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨t, rfl⟩ := noted hj h₁
    obtain ⟨a, h₁, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    cases (PMF.mem_support_pure_iff ..).1 hr
    rw [tested (by rw [Subsingleton.elim y t]; rfl) h₁]
    simp

end RobustTools.Witness.LocksAlone
