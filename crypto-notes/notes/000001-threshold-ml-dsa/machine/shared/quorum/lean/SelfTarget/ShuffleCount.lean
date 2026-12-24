import SelfTarget.Numbers
/-! The exact number of challenges. -/
namespace Threshold.Target.Ct
open MM (FinT univ card)

theorem words_spec {n w : Nat} {l : List (Fin 3)} (h : l ∈ words n w) : l.length = n ∧ l.countP (· ≠ 0) = w := by
  induction n generalizing w l with
  | zero => cases w <;> simp_all [words]
  | succ n ih =>
    cases w with
    | zero =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      exact ⟨congrArg (· + 1) (ih ht).1, (List.countP_cons_of_neg (by decide)).trans (ih ht).2⟩
    | succ w =>
      rcases List.mem_append.1 h with h | h
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
        have := ih ht
        simp_all
      · rcases List.mem_append.1 h with h | h <;> obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h <;> have := ih ht <;> simp_all
theorem cons_nodup (a : Fin 3) {u : List (List (Fin 3))} (h : u.Nodup) : (u.map (a :: ·)).Nodup :=
  MM.nodup_map_of_injOn _ h fun _ _ _ _ e => (List.cons.inj e).2
theorem words_nodup (n w : Nat) : (words n w).Nodup := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    cases w with
    | zero => exact cons_nodup _ (ih _)
    | succ w =>
      refine List.nodup_append.2 ⟨cons_nodup _ (ih _), List.nodup_append.2 ⟨cons_nodup _ (ih _), cons_nodup _ (ih _), ?_⟩, ?_⟩
      · intro a ha b hb e
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
        exact absurd (List.cons.inj e).1 (by decide)
      · intro a ha b hb e
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
        rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb <;>
          exact absurd (List.cons.inj e).1 (by decide)
theorem map_getD {n : Nat} {l : List (Fin 3)} (h : l.length = n) : (List.finRange n).map (fun j : Fin n => l.getD j 0) = l := by
  subst h
  exact List.ext_getElem (by simp) fun i h1 h2 => by simp [h2]
theorem card_ge (n w : Nat) [FinT {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w}]
    (c₀ : {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w}) :
    Sm.choose n w * 2 ^ w ≤ card {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w} := by
  have ok : ∀ l ∈ words n w, (List.finRange n).countP (fun j : Fin n => l.getD j 0 ≠ 0) = w := fun l hl => by
    have := words_spec hl
    rw [← this.2]
    conv => rhs; rw [← map_getD this.1, List.countP_map]
    rfl
  let f : List (Fin 3) → {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w} := fun l =>
    if h : (List.finRange n).countP (fun j : Fin n => l.getD j 0 ≠ 0) = w then ⟨fun j => l.getD j 0, h⟩ else c₀
  rw [← MM.cnt_true, ← length_words, ← List.length_map f]
  refine MM.le_cnt_of_list (MM.nodup_map_of_injOn f (words_nodup n w) fun a ha b hb e => ?_) fun _ _ => trivial
  simp only [f, dif_pos (ok a ha), dif_pos (ok b hb)] at e
  rw [← map_getD (words_spec ha).1, ← map_getD (words_spec hb).1]
  exact congrArg (List.map · _) (congrArg Subtype.val e)
theorem card_eq (n w : Nat) [FinT {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w}]
    (c₀ : {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w}) :
    card {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w} = Sm.choose n w * 2 ^ w := Nat.le_antisymm (card_le n w) (card_ge n w c₀)
end Threshold.Target.Ct
