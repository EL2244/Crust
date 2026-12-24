import Rime.Estimates.Repair.Proof.ToolLastRel
import Rime.Estimates.Repair.Proof.ToolLastSolve
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem smem {v j : ℕ} {o : K.CT → Option Key} {x : Lasting K L D} {t : Sv K L D} {r}
    (hr : r ∈ (solving K a b v j o x t).support) : r.2.2.2.1 = t.2.2.1 ∧ (t.2.2.2.2 = true → r.2.2.2.2.2 = true) ∧
    Grows t.1 r.2.1 ∧ (r.2.2.2.2.1 = t.2.2.2.1 ∨
      ∃ l ∈ t.1.keys, t.1.keys.idxOf l = v ∧ r.2.2.2.2.2 = (t.2.2.2.2 || decide (t.2.2.1.2.1 ∈ t.1.met l))) := by
  obtain ⟨s, T, y, c, f⟩ := t
  have flag (f' : Bool) : f = true → (f || f') = true := fun h => by simp [h]
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩ <;> simp only [solving] at hr
  · by_cases g : l ∈ s.keys ∨ s.keys.length < a
    · rw [if_pos g] at hr
      split_ifs at hr
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨rfl, id, grows_add _ _, .inl rfl⟩
      · simp only [PMF.support_map, Set.mem_image] at hr; obtain ⟨q, -, rfl⟩ := hr
        exact ⟨rfl, id, grows_add _ _, .inl rfl⟩
    · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨rfl, id, grows_refl _, .inl rfl⟩
  · rcases h : s.again l d with _ | q <;> simp only [h] at hr
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · rw [if_pos g] at hr
        by_cases h1 : s.keys.idxOf l = v ∧ s.count l = j
        · rw [if_pos h1] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨rfl, flag _, grows_made _ _, .inr ⟨l, g.1, h1.1, rfl⟩⟩
        · rw [if_neg h1] at hr
          simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
          obtain ⟨q, -, m, -, rfl⟩ := hr
          exact ⟨rfl, flag _, grows_made _ _, .inl rfl⟩
      · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨rfl, id, grows_refl _, .inl rfl⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨rfl, id, grows_refl _, .inl rfl⟩
  · by_cases g : l ∈ s.keys
    · rw [if_pos g] at hr
      rcases h : s.given l ct with _ | q <;> simp only [h] at hr
      · split_ifs at hr
        · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
          exact ⟨rfl, flag _, grows_seen _ _, .inl rfl⟩
        · simp only [PMF.support_map, Set.mem_image] at hr; obtain ⟨q, -, rfl⟩ := hr
          exact ⟨rfl, id, grows_seen _ _, .inl rfl⟩
      · simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
        exact ⟨rfl, id, grows_seen _ _, .inl rfl⟩
    · rw [if_neg g] at hr; simp only [PMF.support_pure, Set.mem_singleton_iff] at hr; subst hr
      exact ⟨rfl, id, grows_refl _, .inl rfl⟩
theorem solving_dead {v j : ℕ} {o : K.CT → Option Key} (p : Prog (Lasting K L D) Lasting.Reply Bool) {t : Sv K L D}
    (ht : t.2.2.2.2 = true ∨ t.2.2.2.1 = false ∧ ∃ l ∈ t.1.keys, t.1.keys.idxOf l = v ∧ t.2.2.1.2.1 ∈ t.1.met l) :
    val (solving K a b v j o) (fun r t => indB (r && t.2.2.2.1 && !t.2.2.2.2)) p t = 0 := by
  refine val_const 0 (fun t : Sv K L D => t.2.2.2.2 = true ∨
    t.2.2.2.1 = false ∧ ∃ l ∈ t.1.keys, t.1.keys.idxOf l = v ∧ t.2.2.1.2.1 ∈ t.1.met l) (fun x t ht r hr => ?_) (fun r t ht => ?_) p ht
  · obtain ⟨h1, h2, h3, h4⟩ := smem hr
    rcases ht with hf | ⟨hc, l, hl, hi, hm⟩
    · exact .inl (h2 hf)
    · rcases h4 with h4 | ⟨l', hl', hi', hf⟩
      · exact .inr ⟨h4.trans hc, l, (h3.1 l hl).1, (h3.1 l hl).2.trans hi, by rw [h1]; exact h3.2.1 l _ hm⟩
      · have := (idx_iff hl hi hl').mp hi'; subst this
        exact .inl (by rw [hf]; simp [hm])
  · rcases ht with hf | ⟨hc, -⟩
    · simp [hf, indB]
    · simp [hc, indB]
end Rime.Estimates.Repair.Last
