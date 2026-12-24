import Rime.Estimates.Repair.Proof.ToolLastEnds
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

def Done (v j : ℕ) (s : Book K L D) : Prop := ∃ l ∈ s.keys, s.keys.idxOf l = v ∧ j < s.count l
def Grows (s s' : Book K L D) : Prop := (∀ l ∈ s.keys, l ∈ s'.keys ∧ s'.keys.idxOf l = s.keys.idxOf l) ∧
  (∀ l ct, ct ∈ s.met l → ct ∈ s'.met l) ∧ ∀ l, s.count l ≤ s'.count l
theorem idxOf_add {s : Book K L D} {l l' : L} (h : l' ∈ s.keys) : (s.add l).keys.idxOf l' = s.keys.idxOf l' := by
  unfold Book.add; split_ifs
  · rfl
  · exact List.idxOf_append_of_mem h
theorem grows_refl (s : Book K L D) : Grows s s := ⟨fun l h => ⟨h, rfl⟩, fun _ _ h => h, fun _ => le_rfl⟩
theorem grows_add (s : Book K L D) (l : L) : Grows s (s.add l) :=
  ⟨fun l' h => ⟨mem_add.mpr (.inl h), idxOf_add h⟩, fun _ _ h => h, fun _ => le_rfl⟩
theorem grows_made (s : Book K L D) (q : L × D × K.CT × Key) : Grows s { s with made := s.made ++ [q] } := by
  refine ⟨fun l h => ⟨h, rfl⟩, fun l ct h => ?_, fun l => ?_⟩
  · simp only [Book.met, List.filter_append, List.map_append, List.mem_append] at h ⊢; tauto
  · simp [Book.count, List.countP_append]
theorem grows_seen (s : Book K L D) (q : L × K.CT) : Grows s { s with seen := q :: s.seen } := by
  refine ⟨fun l h => ⟨h, rfl⟩, fun l ct h => ?_, fun _ => le_rfl⟩
  simp only [Book.met, List.mem_append, List.mem_map, List.mem_filter] at h ⊢
  rcases h with h | ⟨p, hp, rfl⟩
  · exact .inl h
  · exact .inr ⟨p, ⟨List.mem_cons_of_mem _ hp.1, hp.2⟩, rfl⟩
theorem Grows.done {s s' : Book K L D} (g : Grows s s') {v j : ℕ} (h : Done v j s) : Done v j s' := by
  obtain ⟨l, hl, hi, hc⟩ := h
  obtain ⟨hl', hi'⟩ := g.1 l hl
  exact ⟨l, hl', hi'.trans hi, lt_of_lt_of_le hc (g.2.2 l)⟩
theorem world_grows {uf : ℕ → ℕ → Bool} {st : Bool} {x : Lasting K L D} {t : St K L D} {r}
    (hr : r ∈ (world K a b uf st x t).support) : Grows t.1 r.2.1 := by
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d⟩ | ⟨l, ct⟩
  · obtain ⟨-, ⟨h2, -⟩ | ⟨-, h2, -⟩⟩ := mem_key hr <;> rw [h2]
    · exact grows_refl _
    · exact grows_add _ _
  · rcases mem_enc hr with h | ⟨-, -, -, x, m, T₁, -, -, -, hbook, -, -⟩
    · rw [h]; exact grows_refl _
    · rw [hbook]; exact grows_made _ _
  · obtain ⟨-, ⟨h2, -⟩ | ⟨-, h2, -⟩⟩ := mem_dec hr <;> rw [h2]
    · exact grows_refl _
    · exact grows_seen _ _
theorem unused (v j : ℕ) (p : Prog (Lasting K L D) Lasting.Reply Bool) :
    val (world K a b (unifAt v j true) true) (fun r t => indB (r && !t.2.2.1 && !decide (Done v j t.1))) p (init K) =
      val (world K a b (unifAt v j false) true) (fun r t => indB (r && !t.2.2.1 && !decide (Done v j t.1))) p (init K) := by
  refine val_congr_dead (h := world K a b (unifAt v j true) true) (h' := world K a b (unifAt v j false) true)
    (fun _ => True) (fun t : St K L D => Done v j t.1) (fun x t d r hr => (world_grows hr).done d)
    (fun x t d r hr => (world_grows hr).done d) (fun a t d => by simp [d, indB]) (fun _ _ _ _ _ _ => trivial)
    (fun x t _ d F hF => ?_) p trivial
  obtain ⟨s, T, f, e⟩ := t
  rcases x with l | ⟨l, d'⟩ | ⟨l, ct⟩
  · rfl
  · rcases h : s.again l d' with _ | y
    · by_cases g : l ∈ s.keys ∧ s.count l < b
      · by_cases e' : s.keys.idxOf l = v ∧ s.count l = j
        · have hz (rep : (Lasting.enc (K := K) l d').Reply) (q : K.CT × Key) T' f' e'' :
              F (rep, { s with made := s.made ++ [(l, d', q)] }, T', f', e'') = 0 :=
            hF _ ⟨l, g.1, e'.1, by have h2 := e'.2; unfold Book.count at h2 ⊢; simp [List.countP_append]; omega⟩
          have z (uf : ℕ → ℕ → Bool) : avg (world K a b uf true (.enc l d') (s, T, f, e)) F = 0 := by
            simp only [world, h, if_pos g, avg_bind', avg_map, hz, avg_const]
          rw [z, z]
        · have u : unifAt v j true (s.keys.idxOf l) (s.count l) = unifAt v j false (s.keys.idxOf l) (s.count l) := by
            simp only [unifAt, decide_eq_decide, Bool.true_eq_false, and_false, or_false, and_true]; omega
          simp only [world, h, if_pos g, u]
      · simp only [world, h, if_neg g]
    · simp only [world, h]
  · rfl
end Rime.Estimates.Repair.Last
