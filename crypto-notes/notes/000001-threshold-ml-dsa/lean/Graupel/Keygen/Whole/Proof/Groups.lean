import Graupel.Keygen.Whole.Statement.Rows
/-! # Key generation: the numbers of the 54 groups -/
namespace Graupel.Keygen.Whole.Groups
open Function

theorem length_sk : rowsUnderSk.length = 42 := by decide +kernel
theorem length_ok : rowsUnderOk.length = 6 := by decide +kernel
theorem kind_seed : ∀ (i : Fin rowsUnderSk.length) (b : Fin 3), rowsUnderSk[i].kind = .seed b ↔ i.val = 33 + b := by
  decide +kernel

attribute [local irreducible] rowsUnderSk rowsUnderOk

theorem sk_lt (i : Fin rowsUnderSk.length) : i.val < 42 := length_sk ▸ i.isLt
theorem ok_lt (i : Fin rowsUnderOk.length) : i.val < 6 := length_ok ▸ i.isLt

theorem number_lt (g : Group) : g.number < 54 := by
  rcases g with i | i | _ | j
  · have := sk_lt i; simp only [Group.number]; split_ifs <;> omega
  · have := ok_lt i; simp only [Group.number]; omega
  · simp only [Group.number]; omega
  · simp only [Group.number]; omega

theorem number_injective : Injective Group.number := by
  intro g g' h
  rcases g with i | i | _ | j <;> rcases g' with i' | i' | _ | j' <;> simp only [Group.number] at h
  all_goals
    (try have := sk_lt i); (try have := sk_lt i'); (try have := ok_lt i); (try have := ok_lt i')
    first
      | rfl
      | (congr 1; apply Fin.ext; (try split_ifs at h) <;> omega)
      | (exfalso; (try split_ifs at h) <;> omega)

theorem number_surjective {b : ℕ} (h : b < 54) : ∃ g : Group, g.number = b := by
  by_cases h0 : b = 0
  · exact ⟨.small, h0.symm⟩
  by_cases h1 : b < 6
  · exact ⟨.lock ⟨b - 1, by omega⟩, by simp only [Group.number]; omega⟩
  by_cases h2 : 12 ≤ b ∧ b < 18
  · exact ⟨.ok ⟨b - 12, by rw [length_ok]; omega⟩, by simp only [Group.number]; omega⟩
  refine ⟨.sk ⟨if b < 12 then b - 6 else if b < 45 then b - 12 else if b < 51 then b - 9 else b - 18, ?_⟩, ?_⟩
  · rw [length_sk]; split_ifs <;> omega
  · simp only [Group.number]; split_ifs <;> omega

theorem group_number (g : Group) : group g.number = some g := by
  have h : ∃ g' : Group, g'.number = g.number := ⟨g, rfl⟩
  rw [group, dif_pos h, number_injective h.choose_spec]

theorem group_eq_some {b : ℕ} {g : Group} : group b = some g ↔ g.number = b := by
  refine ⟨fun h => ?_, fun h => h ▸ group_number g⟩
  unfold group at h
  split_ifs at h with e
  exact Option.some.inj h ▸ e.choose_spec

theorem group_eq_none {b : ℕ} : group b = none ↔ 54 ≤ b := by
  refine ⟨fun h => le_of_not_gt fun l => ?_, fun h => dif_neg fun ⟨g, e⟩ => ?_⟩
  · obtain ⟨g, e⟩ := number_surjective l
    rw [group_eq_some.2 e] at h; cases h
  · have := number_lt g; omega

/-- Among the 55 places of the layout, the last alone has no group. -/
theorem group_fin_eq_none {b : Fin 55} : group b = none ↔ b = 54 := by
  rw [group_eq_none, Fin.ext_iff]
  show _ ↔ b.val = 54
  omega

/-- A number below 54 has a group. -/
theorem exists_group {b : ℕ} (h : b < 54) : ∃ g : Group, group b = some g ∧ g.number = b :=
  (number_surjective h).imp fun _ e => ⟨group_eq_some.2 e, e⟩

theorem kind_seed_iff (i : Fin rowsUnderSk.length) (b : Fin 3) :
    rowsUnderSk[i].kind = .seed b ↔ (Group.sk i).number = 51 + b := by
  have := sk_lt i
  rw [kind_seed]; simp only [Group.number]; split_ifs <;> omega

theorem seed_sk (i : Fin rowsUnderSk.length) : (Group.sk i).Seed ↔ ∃ b, rowsUnderSk[i].kind = .seed b := by
  have := number_lt (.sk i)
  simp only [kind_seed_iff, Group.Seed]
  exact ⟨fun h => ⟨⟨(Group.sk i).number - 51, by omega⟩, by simp only; omega⟩, fun ⟨b, e⟩ => by omega⟩

/-- The seed groups are the three seed rows under sk. -/
theorem seed_iff (g : Group) : g.Seed ↔ ∃ i b, g = .sk i ∧ rowsUnderSk[i].kind = .seed b := by
  rcases g with i | i | _ | j
  · rw [seed_sk]
    exact ⟨fun ⟨b, e⟩ => ⟨i, b, rfl, e⟩, fun ⟨_, b, h, e⟩ => ⟨b, by cases h; exact e⟩⟩
  · have := ok_lt i; simp only [Group.Seed, Group.number]; exact ⟨fun _ => by omega, fun ⟨_, _, h, _⟩ => by cases h⟩
  · simp only [Group.Seed, Group.number]; exact ⟨fun _ => by omega, fun ⟨_, _, h, _⟩ => by cases h⟩
  · simp only [Group.Seed, Group.number]; exact ⟨fun _ => by omega, fun ⟨_, _, h, _⟩ => by cases h⟩

theorem seed_iff_number (g : Group) : g.Seed ↔ ∃ b : Fin 3, g.number = 51 + b := by
  have := number_lt g
  exact ⟨fun h : 51 ≤ g.number => ⟨⟨g.number - 51, by omega⟩, by simp only; omega⟩,
    fun ⟨b, e⟩ => show 51 ≤ g.number by omega⟩

/-- Each seed value has its row. -/
theorem exists_seed (b : Fin 3) :
    ∃ i, group (51 + b) = some (.sk i) ∧ rowsUnderSk[i].kind = .seed b ∧ (Group.sk i).number = 51 + b := by
  have e := (kind_seed ⟨33 + b, by rw [length_sk]; omega⟩ b).2 rfl
  exact ⟨_, group_eq_some.2 ((kind_seed_iff _ b).1 e), e, (kind_seed_iff _ b).1 e⟩

theorem card_group : Fintype.card Group = 54 := by
  rw [← Fintype.card_fin 54]
  exact Fintype.card_congr (Equiv.ofBijective (fun g => (⟨g.number, number_lt g⟩ : Fin 54))
    ⟨fun _ _ h => number_injective (congrArg Fin.val h),
      fun b => (number_surjective b.isLt).imp fun _ e => Fin.ext e⟩)
end Graupel.Keygen.Whole.Groups
