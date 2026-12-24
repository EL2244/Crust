import LargeTables.Proof.Wire.Moves.StreamsHash
import LargeTables.Proof.Wire.ThinInv

/-! # The relation after a message is noted -/
noncomputable section
namespace LargeTables.Wire.Moves.Streams
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal)
open LargeTables.Wire.Rare (Held mem_who)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {B : Rec R} {U : Set (KeyAt p)} {M M' : Mem R} {T T' K : Cells R}
  {j : p.Party} {l : Label p} {J : Job R} {chals : List Chal}

theorem shut_self (m z) : (M.keep j l m z).shut l j = z := by simp [Mem.keep]
theorem shut_other {l' j'} (m z) (h : ¬ (l' = l ∧ j' = j)) : (M.keep j l m z).shut l' j' = M.shut l' j' := by
  by_cases e : l' = l
  · subst e; simp only [Mem.keep, update_self]; exact update_of_ne (fun x => h ⟨rfl, x⟩) ..
  · simp only [Mem.keep, update_of_ne e]
theorem jobs_self : (B.sent C j l J chals).jobs l = some (J, chals) := by rw [Thin.sent_jobs, update_self]
/-- A message of j under l, where K adds the new streams to T. -/
theorem Rel.noted (h : Rel C C' B U M M' T T') (a : B.Allows C (.send j l J chals)) (m z) (plain : ∀ c, Plain c → K c = T c)
    (wrap : ∀ v j', ¬ (Label.number v = l ∧ j' = j) → K (.spot (.wrap v j')) = T (.spot (.wrap v j')))
    (lock : ∀ v i j', ¬ (Label.release v = l ∧ j' = j) → K (.spot (.lock v i j')) = T (.spot (.lock v i j')))
    (newW : ∀ v, Label.number v = l → (⟨.wrap, v, 0, j⟩ : KeyAt p) ∉ U ∧ ∃ y t, Held T v y ∧ Macs C T v j (J.numbersOf C' chals v (J.masked chals y) j) t ∧
      K (.spot (.wrap v j)) = some ((M.keep j l m z).shut (.number v) j - (J.numbersOf C' chals v (J.masked chals y) j, t)))
    (newL : ∀ v (i : Fin 16), Label.release v = l → (⟨.lock, v, i, j⟩ : KeyAt p) ∉ U ∧ K (.spot (.lock v i j)) = if Released v i then
      some (((M.keep j l m z).shut (.release v) j : Fin 16 → Vec 5 Fq) i - J.responseAt C' chals v i j) else none) :
    Rel C C' (B.sent C j l J chals) U (M.keep j l m z) (M'.keep j l m z) K T' := by
  have cov (v : View p) (y) (x : Held T v y) : Held K v y := fun i => by rw [plain (.cover _) trivial]; exact x i
  have mac (v : View p) (j' y t) (x : Macs C T v j' y t) : Macs C K v j' y t := fun i => by rw [plain (.table _) trivial]; exact x i
  refine ⟨fun c x => (plain c x).trans (h.off c x), ⟨?_, ?_, h.mem.2.2⟩, fun v j' => ?_, fun v i j' => ?_, fun v j' u => ?_, fun v i j' u => ?_,
    fun v j' k => ?_, fun v i j' k => ?_, h.setB⟩
  · simp only [Mem.keep, h.mem.1]
  · simp only [Mem.keep, h.mem.2.1]
  · by_cases e : Label.number v = l ∧ j' = j
    · obtain ⟨e, rfl⟩ := e
      obtain ⟨-, y, t, x₁, x₂, x₃⟩ := newW v e
      rw [if_pos (mem_who.2 (.inr ⟨e, rfl⟩))]
      exact ⟨J, chals, y, t, by rw [e]; exact jobs_self, cov _ _ x₁, mac _ _ _ _ x₂, x₃⟩
    · have := h.wrap v j'
      rw [wrap v j' e, shut_other m z e, if_congr (mem_who.trans (or_iff_left e)) rfl rfl]
      split_ifs at this ⊢
      · obtain ⟨J', c', y, t, x₀, x₁, x₂, x₃⟩ := this
        exact ⟨J', c', y, t, Thin.jobs_stay a x₀, cov _ _ x₁, mac _ _ _ _ x₂, x₃⟩
      · exact this
  · by_cases e : Label.release v = l ∧ j' = j
    · obtain ⟨e, rfl⟩ := e
      rw [(newL v i e).2]
      by_cases r : Released v i
      · rw [if_pos ⟨mem_who.2 (.inr ⟨e, rfl⟩), r⟩, if_pos r]
        exact ⟨J, chals, by rw [e]; exact jobs_self, rfl⟩
      · rw [if_neg fun x => r x.2, if_neg r]
    · have := h.lock v i j'
      rw [lock v i j' e, shut_other m z e, if_congr (and_congr_left' (mem_who.trans (or_iff_left e))) rfl rfl]
      split_ifs at this ⊢
      · obtain ⟨J', c', x₀, x₁⟩ := this
        exact ⟨J', c', Thin.jobs_stay a x₀, x₁⟩
      · exact this
  · rw [plain (.table _) trivial]; exact h.drawnW v j' u
  · rw [plain (.table _) trivial]; exact h.drawnL v i j' u
  · refine (h.setW v j' k).trans ?_
    rw [plain (.table (.key .wrap v 0 j')) trivial]
    by_cases e : Label.number v = l ∧ j' = j
    · obtain ⟨e, rfl⟩ := e
      rw [if_neg fun x => (newW v e).1 x.1, if_neg fun x => (newW v e).1 x.1]
    · rw [wrap v j' e]
  · refine (h.setL v i j' k).trans ?_
    rw [plain (.table (.key .lock v i j')) trivial]
    by_cases e : Label.release v = l ∧ j' = j
    · obtain ⟨e, rfl⟩ := e
      rw [if_neg fun x => (newL v i e).1 x.1, if_neg fun x => (newL v i e).1 x.1]
    · rw [lock v i j' e]
/-- More open keys, where N sets the streams of the new keys of wraps and locks. -/
theorem Rel.opens {U' : Set (KeyAt p)} {N : Mem R} (h : Rel C C' B U M M' T T') (mem : N.sent = M'.sent ∧ N.shut = M'.shut)
    (dW : ∀ v j, (⟨.wrap, v, 0, j⟩ : KeyAt p) ∈ U' → T (.table (.key .wrap v 0 j)) ≠ none)
    (dL : ∀ v (i : Fin 16) j, (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U' → T (.table (.key .lock v i j)) ≠ none)
    (sW : ∀ v j k, N.set (.wrap v j k) = if (⟨.wrap, v, 0, j⟩ : KeyAt p) ∈ U' ∧ T (.table (.key .wrap v 0 j)) = some k then T (.spot (.wrap v j))
      else M'.set (.wrap v j k))
    (sL : ∀ v (i : Fin 16) j k, N.set (.lock v i j k) = if (⟨.lock, v, i, j⟩ : KeyAt p) ∈ U' ∧ T (.table (.key .lock v i j)) = some k then
      T (.spot (.lock v i j)) else M'.set (.lock v i j k))
    (sB : ∀ v i j k, N.set (.body v i j k) = M'.set (.body v i j k)) : Rel C C' B (U ∪ U') M N T T' := by
  refine ⟨h.off, ⟨h.mem.1.trans mem.1.symm, h.mem.2.1.trans mem.2.symm, h.mem.2.2⟩, h.wrap, h.lock, fun v j u => u.elim (h.drawnW v j) (dW v j),
    fun v i j u => u.elim (h.drawnL v i j) (dL v i j), fun v j k => ?_, fun v i j k => ?_, fun v i j k => (sB v i j k).trans (h.setB v i j k)⟩
  · rw [sW, h.setW]; simp only [Set.mem_union]; split_ifs <;> first | rfl | tauto
  · rw [sL, h.setL]; simp only [Set.mem_union]; split_ifs <;> first | rfl | tauto

end LargeTables.Wire.Moves.Streams
