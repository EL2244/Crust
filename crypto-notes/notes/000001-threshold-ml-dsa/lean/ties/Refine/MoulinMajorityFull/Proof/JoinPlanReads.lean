import Refine.MoulinMajorityFull.Proof.JoinPlanBase
open Common
noncomputable section
namespace Refine.MoulinMajorityFull.RunOf
open Classical Finset Shared.Games Moulin.Proof
variable {G : MoulinMajority.Setup} {r : RunOf G} {t : MoulinMajority.Task G} {l l' : List (ℕ × Bytes × Bytes)}

def Listed (r : RunOf G) (l : List (ℕ × Bytes × Bytes)) (t : MoulinMajority.Task G) : Prop := r.kind = 2 ∨ r.kind = 5 →
  ∃ S key K, t = .batch S key K ∧ (∃ x ∈ l, x.1 = key.committee ∧ x.2.2 = r.parts.getD 3 []) ∧
    S = (G.members key.committee).filter (fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))) ∧
    K = ((r.parts.getD 2 []).headD 0).val
def ListedAll (r : RunOf G) (l : List (ℕ × Bytes × Bytes)) (t : MoulinMajority.Task G) : Prop := r.kind = 2 ∨ r.kind = 5 →
  ∃ S key K, t = (if r.passed then (MoulinMajority.Task.batch S key K).afterCommit else .batch S key K) ∧
    (∃ x ∈ l, x.1 = key.committee ∧ x.2.2 = r.parts.getD 3 []) ∧
    S = (G.members key.committee).filter (fun i => (r.parts.getD 4 []).tail.contains (.ofNat 256 (G.point i))) ∧
    K = (if r.slots = 0 then (((r.parts.getD 2 []).headD 0).val : MoulinMajority.Size) else ⟨((r.parts.getD 2 []).headD 0).val, r.slots, r.w⟩)
theorem ListedAll.mono (h : r.ListedAll l t) (sub : ∀ x ∈ l, x ∈ l') : r.ListedAll l' t := fun a =>
  let ⟨S, key, K, e, ⟨x, hx, u⟩, v⟩ := h a; ⟨S, key, K, e, ⟨x, sub x hx, u⟩, v⟩
theorem ListedAll.congr (h : r.ListedAll l t) {r' : RunOf G} (parts : r'.parts = r.parts) (slots : r'.slots = r.slots)
    (w : r'.w = r.w) (passed : r'.passed = r.passed) (kind : r'.kind = 2 ∨ r'.kind = 5 → r.kind = 2 ∨ r.kind = 5) :
    r'.ListedAll l t := fun a => by
  rw [parts, slots, w, passed]; exact h (kind a)
theorem after_batch (S : Finset (MoulinMajority.Party G)) (key key' : MoulinMajority.KeyInfo) (K : MoulinMajority.Size) :
    ∃ S' K', (MoulinMajority.Task.batch S key K).afterCommit = .batch S' key K' ∧ (MoulinMajority.Task.batch S key' K).afterCommit = .batch S' key' K' := by
  obtain ⟨n, _ | k, w⟩ := K
  · exact ⟨S, _, rfl, rfl⟩
  · exact ⟨_, _, rfl, rfl⟩
theorem ListedAll.reads {s : St G} (h : r.ListedAll s.committees t)
    (inj : ∀ x ∈ s.committees, ∀ x' ∈ s.committees, x.2.2 = x'.2.2 → x = x') : r.Reads s t := fun a => by
  obtain ⟨S, key, K, e, ⟨x, hx, home, hash⟩, hS, hK⟩ := h a
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, decide_eq_true hash⟩ :
    (s.committees.find? (·.2.2 = r.parts.getD 3 [])).isSome)
  obtain rfl : y = x := inj y (List.mem_of_find?_eq_some hy) x hx (hash ▸ by simpa using List.find?_some hy)
  have ht : r.task s = some (if r.passed then (MoulinMajority.Task.batch S ⟨0, 0, key.committee, 0, 0⟩ K).afterCommit
      else .batch S ⟨0, 0, key.committee, 0, 0⟩ K) := by
    rw [hS, hK, task, St.committeeBy, hy, ← home]; rfl
  cases hp : r.passed
  · simp only [hp, Bool.false_eq_true, if_false] at e ht; exact ⟨S, key, K, e, ht⟩
  · obtain ⟨S', K', e1, e2⟩ := after_batch S key ⟨0, 0, key.committee, 0, 0⟩ K
    simp only [hp, if_true] at e ht; rw [e1] at e; rw [e2] at ht; exact ⟨S', key, K', e, ht⟩
theorem after_k0 {S : Finset (MoulinMajority.Party G)} {key : MoulinMajority.KeyInfo} {K : MoulinMajority.Size} (hk : K.slots = 0) : (MoulinMajority.Task.batch S key K).afterCommit = .batch S key K := by
  obtain ⟨n, k, w⟩ := K; simp only at hk; subst hk; rfl
theorem ListedAll.k0 (h : r.ListedAll l t) (hs : r.slots = 0) : r.Listed l t := fun a => by
  obtain ⟨S, key, K, e, hx, hS, hK⟩ := h a
  rw [hs, if_pos rfl] at hK
  have hk0 : K.slots = 0 := by rw [hK]
  refine ⟨S, key, K, ?_, hx, hS, hK⟩
  rw [e]; by_cases hp : r.passed = true
  · rw [if_pos hp, after_k0 hk0]
  · rw [if_neg hp]
theorem ListedAll.kept (h : r.ListedAll l t) (X : Tables) (c p m : Bytes)
    (hp : ((r.heard X c p).kept t m).passed = r.passed) : ((r.heard X c p).kept t m).ListedAll l t := by
  have e : (r.heard X c p).parts = r.parts ∧ (r.heard X c p).kind = r.kind ∧ (r.heard X c p).slots = r.slots ∧
      (r.heard X c p).w = r.w := by
    rw [Send.heard_eq]; exact ⟨rfl, rfl, rfl, rfl⟩
  refine h.congr ?_ ?_ ?_ hp ?_ <;> unfold RunOf.kept <;> split_ifs <;> simp only [e.1, e.2.1, e.2.2.1, e.2.2.2, imp_self]
theorem ListedAll.pass (h : r.ListedAll l t) (hp : r.passed = false) {r' : RunOf G} (parts : r'.parts = r.parts)
    (slots : r'.slots = r.slots) (w : r'.w = r.w) (hp' : r'.passed = true)
    (kind : r'.kind = 2 ∨ r'.kind = 5 → r.kind = 2 ∨ r.kind = 5) : r'.ListedAll l t.afterCommit := fun a => by
  obtain ⟨S, key, K, e, hx, hS, hK⟩ := h (kind a)
  simp only [hp, Bool.false_eq_true, if_false] at e
  refine ⟨S, key, K, by rw [hp', e]; rfl, ?_, ?_, ?_⟩
  · rw [parts]; exact hx
  · rw [parts]; exact hS
  · rw [parts, slots, w]; exact hK
end Refine.MoulinMajorityFull.RunOf
