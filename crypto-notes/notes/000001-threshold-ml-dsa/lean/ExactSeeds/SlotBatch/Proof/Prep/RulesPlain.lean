import ExactSeeds.SlotBatch.Proof.Prep.RulesBuilt
/-! # The program of a batch is plain -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof.Rules
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Program)

variable {N : ℕ} {D : Design N} (y : D.Order)

theorem stream_laid : (flat y).Laid (layout y) := by
  refine ⟨fun a b h h' => Prod.ext (Prod.ext_iff.1 h).1 (funext fun p => ?_), fun a m =>
    ⟨(a.1, fun p => if (flat y).Masked p then m p else a.2 p), Prod.ext rfl (funext fun p => ?_), fun p hp => if_pos hp⟩⟩
  · by_cases hp : (flat y).Masked p
    · exact h' p hp
    · exact (if_neg hp).symm.trans ((congrFun (Prod.ext_iff.1 h).2 p).trans (if_neg hp))
  · by_cases hp : (flat y).Masked p
    · exact (if_pos hp).trans (if_pos hp).symm
    · exact (if_neg hp).trans ((if_neg hp).trans (if_neg hp).symm)

/-- A value that a party knows reads the sources only. -/
theorem own_congr {α : Type} [AddCommMonoid α] (g : D.Src → α) {t t' : D.setting.Sets → Option D.setting.Stream}
    (h : ∀ U, (t U).map (layout y).src = (t' U).map (layout y).src) (x z) : own ⟨t, x, z⟩ g = own ⟨t', x, z⟩ g := by
  refine sum_congr rfl fun U _ => ?_
  have e := congrArg (Option.map fun a : D.Src × D.Masks => g a.1) (h U)
  exact congrArg (·.getD 0) (((Option.map_map ..).symm.trans e).trans (Option.map_map ..))

theorem wiredAt (p : Place D.n D.ι D.Node) : (flat y).WiredAt (layout y) p := by
  unfold Program.WiredAt
  cases p with
  | enter x =>
    by_cases h : D.since y.r (.inl x) = none
    · simp only [role_unused y h]
    · simp only [role_enter y h]
      exact fun a b t t' ht => by dsimp only; rw [own_congr y _ ht]
  | node x =>
    by_cases h : D.keeps y.r x
    swap
    · simp only [show (flat y).role (.node x) = .idle from if_neg h]
    simp only [role_node y h, show (flat y).round (.node x) = D.round x from if_pos h]
    refine ⟨fun t ht => ?_, fun w hw => ?_⟩
    · obtain ⟨a, _, rfl⟩ := List.mem_map.1 ht
      have m (z) : Made y ((flat y).round · < D.round x) (fun _ => False) (bitWire y (D.round x) z) := .bitWire (fun _ h => h) z
      exact ⟨(m _).1, (m _).1, (m _).2.trans (m _).2.symm⟩
    · cases List.mem_singleton.1 hw
      exact (Made.bitWire (fun _ h => h) _).1
  | opens x =>
    by_cases h : D.InUse y.r x
    swap
    · simp only [show (flat y).role (.opens x) = .idle from if_neg h]
    simp only [role_opens y h, show (flat y).round (.opens x) = D.times.opens x from if_pos h]
    refine ⟨nofun, fun w hw => ?_⟩
    cases List.mem_singleton.1 hw
    exact (Made.bitWire (fun _ h => h) _).1
  | diff l =>
    by_cases h : l < D.count y.r .round
    · simp only [role_diff y h]
      refine ⟨nofun, fun w hw => ?_⟩
      cases List.mem_singleton.1 hw
      exact (Made.diffWire _).1
    · have : (flat y).role (.diff l) = .idle := if_neg h
      simp only [this]
  | power u l e =>
    by_cases h : l.val < D.count y.r (.mask u.1) ∧ 2 ≤ e.val ∧ e.val < 2 ^ u.bits
    · simp only [role_power y h]
      refine ⟨fun t ht => ?_, nofun⟩
      cases List.mem_singleton.1 ht
      have m (d : Fin 64) (hd : d < e) : Made y ((flat y).round · < (flat y).round (.power u l e)) (fun _ => False)
          (powerWire y u l d) := .powerWire h.1 ((show d.val < e.val from hd).trans h.2.2) fun h₂ => by
        change (if _ then _ else _) < if _ then _ else _
        rw [if_pos ⟨h.1, h₂, (show d.val < e.val from hd).trans h.2.2⟩, if_pos h]
        exact Nat.add_lt_add_left hd _
      have h₁ : (1 : Fin 64) < e := h.2.1
      have h₂ : e - 1 < e := by omega
      exact ⟨(m _ h₁).1, (m _ h₂).1, (m _ h₁).2.trans (m _ h₂).2.symm⟩
    · have : (flat y).role (.power u l e) = .idle := if_neg h
      simp only [this]
  | sum l =>
    by_cases h : l < 1536 * y.r.gates
    · simp only [role_sum y h]
      refine ⟨fun j a b t t' ht => ?_, fun w hw => ?_⟩
      · simp only [own_congr y _ ht]
      · cases List.mem_singleton.1 hw
        exact ((Made.drawn _).times (residue_exact _ _) _ fun _ => rfl).1
    · have : (flat y).role (.sum l) = .idle := if_neg h
      simp only [this]

theorem owner_column {c : Col D.n D.ι} {j} : owner y (.inl c) = some j ↔ D.Used y.r c ∧ y.dealer c.2.2 = j := by
  simp [owner]
theorem owner_gate {x : Fin D.n × Fin D.base.f} {j} : owner y (.inr x) = some j ↔ x.1 < 1536 * y.r.gates ∧ y.leader x.1 x.2 = j := by
  simp [owner]
theorem since_column {c : Col D.n D.ι} (h : D.Used y.r c) {i : Fin 23} (hi : i.val < c.1.width) :
    D.since y.r (.inl (c, i)) = some (D.times.enter c.1.family) := if_pos ⟨h, hi⟩
theorem round_column {c : Col D.n D.ι} (h : D.Used y.r c) {i : Fin 23} (hi : i.val < c.1.width) :
    (flat y).round (.enter (c, i)) = D.times.enter c.1.family := congrArg (·.getD 0) (since_column y h hi)
theorem bit_column (j) (c : Col D.n D.ι) {i : Fin 23} (hi : i.val < c.1.width) :
    (flat y).bit j (.inl c) i = Design.kept (.enter (c, i)) (some j) := if_pos hi

/-- The program in the first slot is plain. -/
theorem plain_flat (hT : D.times.Ok) : (flat y).Plain (layout y) := by
  refine ⟨⟨stream_laid y, wiredAt y, fun c => c.elim, fun j _ l hl i => ?_, fun ι => (Made.side ι).1, fun s o u h => ?_,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => ?_⟩
  · replace hl : owner y l = some j := (mem_filter.1 hl).2
    rcases l with c | x
    · obtain ⟨h, rfl⟩ := (owner_column y).1 hl
      by_cases hi : i.val < c.1.width
      · rw [bit_column y _ c hi]
        refine (Made.enter (x := (c, i)) (by simp [since_column y h hi]) ?_).1
        rw [round_column y h hi]
        exact Nat.lt_succ_of_le (hT.1 _).2
      · have : (flat y).bit (y.dealer c.2.2) (.inl c) i = .public' D.base.base 0 := if_neg hi
        exact this ▸ (Made.public _ fun _ => rfl).1
    · exact (Made.known _ fun t => one (if h : i.val < 10 then t.2.2.1 x.1 x.2 ⟨i, h⟩ else 0)).1
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 h).2
    exact ⟨(Made.outWire hw).1, kind_exact s⟩
  · change role y p = _ at h
    cases p <;> simp only [role] at h <;> (try split_ifs at h) <;> cases h
theorem no_loose (p) : ¬ (flat y).Loose p := fun ⟨S, φ, w, h⟩ => by
  change role y p = _ at h
  cases p <;> simp only [role] at h <;> (try split_ifs at h) <;> cases h

end ExactSeeds.SlotBatch.Prep.Proof.Rules
