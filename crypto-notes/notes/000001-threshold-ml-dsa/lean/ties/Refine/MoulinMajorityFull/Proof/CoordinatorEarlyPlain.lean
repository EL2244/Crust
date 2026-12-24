import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch)
variable {G : Setup} {t : MoulinMajority.Task G} {l : Link G}

structure Plain (t : MoulinMajority.Task G) : Prop where (batch : Batch t) (k : t.slots = 0)
theorem Indexed.kind2 {k : Kit G} {i} (h : Indexed k t i) : Plain t := ⟨h.batch, h.plain⟩
theorem Plain.form (h : Plain t) : ∃ S key K, t = .batch S key ⟨K, 0, 0⟩ := by
  obtain ⟨S, key, ⟨K, k, w⟩, rfl⟩ := h.batch.form
  obtain rfl : k = 0 := h.k
  obtain ⟨-, rfl⟩ | ⟨u, -⟩ := h.batch.1.2.2.2.2.2.2
  exacts [⟨S, key, K, rfl⟩, by omega]
theorem Plain.audits (h : Plain t) : t.audits = t.attempts := if_pos h.k
theorem Plain.cands (h : Plain t) : t.candidates = 2 * t.attempts := by rw [Task.candidates, h.audits]; omega
theorem Plain.signers (h : Plain t) : t.signers = t.parties := by obtain ⟨S, key, K, rfl⟩ := h.form; rfl
theorem Plain.after (h : Plain t) : t.afterCommit = t := by obtain ⟨S, key, K, rfl⟩ := h.form; rfl
theorem Plain.attempts (h : Plain t) : 4 ≤ t.attempts ∧ t.attempts ≤ 32 := by
  obtain ⟨S, key, K, rfl⟩ := h.form; exact ⟨h.batch.1.2.2.2.1, h.batch.1.2.2.2.2.1⟩
theorem Plain.fields (h : Plain l.task) : ∀ f ∈ l.fields, (∀ n, f ≠ .packed n) ∧ ∀ n, f ≠ .clear n := by
  obtain ⟨S, key, K, e⟩ := h.form
  intro f hf
  rw [Link.fields] at hf
  split_ifs at hf
  · rw [e] at hf
    generalize l.n = n at hf
    rcases lt_or_ge n 19 with lt | ge
    · interval_cases n <;> simp [Task.rounds, checkRounds] at hf <;> rcases hf with rfl | rfl | rfl | rfl <;> simp
    · rw [List.getD_eq_default _ _ (by simpa [Task.rounds, checkRounds] using ge)] at hf; cases hf
  · generalize l.n - l.start = n at hf
    rcases lt_or_ge n 6 with lt | ge
    · interval_cases n <;> simp [onlineRounds] at hf <;> subst hf <;> simp
    · rw [List.getD_eq_default _ _ (by simpa [onlineRounds] using ge)] at hf; cases hf
theorem Plain.formed (h : Plain l.task) (m word given) : ByteBlame.formReply l m word given = ByteBlame.formReply l m word := by
  unfold ByteBlame.formReply
  dsimp only
  congr 1
  funext j
  refine List.flatMap_congr fun ⟨f, n⟩ u => ?_
  have := (h.fields f (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 u))).1
  cases f <;> first | rfl | exact (this _ rfl).elim
theorem body_told (t : MoulinMajority.Task G) (i : Party G) {p : ByteBlame.Parts G} (h : ∀ x ∈ p, ∀ n, x.1 ≠ .packed n) : p.body t i = { toCoordinator := p.toCoordinator } := by
  unfold Parts.body
  rw [List.find?_eq_none.2 fun x m => by have := h x m; cases e : x.1 <;> simp_all]
theorem Plain.squared (h : Plain t) (y : MoulinMajority.RoundLog G) (b) : y.SquaresOk t b := fun _ _ _ u => absurd u (by rw [h.k]; omega)
theorem Plain.stage (h : Plain t) (n) : Coordinator.stage t n = t := by rw [Coordinator.stage, h.after, ite_self]
theorem Plain.readers (h : Plain t) (b : Board G) : b.readers t = t.partyList := by rw [Board.readers, h.after, ite_self]
theorem Plain.boardSquared (h : Plain t) (b : Board G) (m) : b.Squared t m := fun _ _ _ _ u => absurd u (by rw [h.k]; omega)
end Refine.MoulinMajorityFull.Coordinator
