import LargeTables.Proof.Join.Keeps.Defs

/-! # Small facts on updates -/
noncomputable section
namespace LargeTables.Run.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open LargeTables.Wire (keyPoints still)
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {M : Mode F} {k₀ : Option Public}
theorem put_apply₀ {β : Type} (t : p.Party → ℕ → β) (i : p.Party) (n : ℕ) (b : β) (i' : p.Party) (n' : ℕ) :
    put (G := F.setting) t i n b i' n' = if i' = i ∧ n' = n then b else t i' n' := by
  unfold Setting.put
  by_cases e : i' = i
  · subst e; by_cases e' : n' = n <;> simp [e']
  · simp [e]
theorem put_some₀ {β : Type} {t : p.Party → ℕ → Option β} {i n b i' n' a} (h : t i n = none) (e : t i' n' = some a) :
    put (G := F.setting) t i n b i' n' = some a := by
  rw [put_apply₀, if_neg, e]; rintro ⟨rfl, rfl⟩; simp [h] at e
theorem still_key₀ (B : Book p) (j : p.Party) (y) : (still C N B (.hold j y)).key = B.key := by
  unfold still Book.step
  rcases h : B.key with _ | k
  · simp [pure, h]
  · simp only [Book.act, pure]; split_ifs <;> simp [Book.setMarks, h]
theorem held_key₀ (l : List MoulinTables.Item) (B : Book p) (j : p.Party) : (l.foldl (fun B y => still C N B (.hold j y)) B).key = B.key := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, still_key₀]
theorem learn_key₀ (m : Wire.Mine F.rings) (g o) (x : F.Order) : (learn m g o x).key = m.key := by cases x <;> rfl
theorem store_put₀ {t : F.setting.Store} {ρ l y} (h : t ρ l = some y) (ρ' l' y') : t.put ρ' l' y' ρ l = some y := by
  unfold Store.put
  split_ifs with c
  · by_cases e : ρ = ρ'
    · subst e
      rw [update_self, update_of_ne, h]; rintro rfl; simp [c.1] at h
    · rw [update_of_ne e, h]
  · exact h
theorem store_fold₀ {ι : Type} (L : List ι) (a : ι → F.setting.Stored .short) (b : ι → p.Party → F.short.P) {t : F.setting.Store} {ρ l y} (h : t ρ l = some y) :
    L.foldl (fun t e => t.put .short (a e) (b e)) t ρ l = some y := by
  induction L generalizing t with
  | nil => exact h
  | cons e L ih => exact ih (store_put₀ h ..)
theorem next_stored₀ {kid} {o : F.Order} {next} (h : (Stage.stored kid).next o = some next) : next = .stored kid := by
  cases o <;> simp [Stage.next] at h <;> exact h.2.symm
/-- After a first pass only the outputs under its digest depend on the change. -/
theorem pass_eq₀ (hw : Rewrites C' M.change) (f : F.setting.Func) (i n rid g B o) (c : Prop) [Decidable c] : ∃ o',
    (if c then M.change (firstAt f i n rid g B o) g else firstAt f i n rid g B o) = firstAt f i n rid g B o' := by
  split_ifs
  · obtain ⟨new, e | e⟩ := hw (firstAt f i n rid g B o) g
    · exact ⟨refill C' (firstAt f i n rid g B o) g new, by rw [e]; simp only [firstAt, update_idem]⟩
    · exact ⟨_, e⟩
  · exact ⟨_, rfl⟩
theorem stage_at₀ {s : F.Home} {j j' : p.Party} {x y : F.Stage} (h : s.stage j' = y) (ne : s.stage j ≠ y) : (s.at j x).stage j' = y := by
  have : j' ≠ j := by rintro rfl; exact ne h
  simp [Home.at, update_of_ne this, h]
/-- Only the memory moves, by a new stage at a holder that has not stored. -/
theorem Grows.at₀ {s s' : F.Home} {f : F.setting.Func} {j x} (hj : ∀ kid, s.stage j ≠ .stored kid) (e₁ : s'.stage = (s.at j x).stage)
    (e₂ : ∀ i, i ≠ j → s'.desk.mine i = s.desk.mine i) (e₃ : s.seeded → s'.seeded) (e₄ : s.split → s'.split)
    (e₅ : ∀ k, s.desk.book.key = some k → s'.desk.book.key = some k) : Grows M (s, f) (s', f) :=
  ⟨fun _ B h => ⟨B, h, rfl, rfl, fun _ _ h => h, fun _ _ => rfl⟩, fun _ _ _ h => h, fun _ _ _ h => h, fun _ _ h => h, fun _ _ _ h => h,
    fun i kid h => ⟨e₁ ▸ stage_at₀ h (hj kid), by rw [e₂ i (by rintro rfl; exact hj kid h)]⟩, ⟨e₃, e₄⟩, fun _ => e₅⟩

end LargeTables.Run.Over
