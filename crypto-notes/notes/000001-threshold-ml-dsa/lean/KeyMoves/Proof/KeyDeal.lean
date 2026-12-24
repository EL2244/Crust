import KeyMoves.Proof.KeyFacts

/-! # The move of the keys: what dealers and pads move by -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {D : Design T} {C : Picks T} {κ k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {t : Pos T → Val T} {st s : State T} {tr pre : List (State T)}
  {p q n m j u : ℕ} {r r' : Run T} {K old new : Com T}

theorem dealer_ne {rid i} (h : (signOf tr).dealer D C κ rid i ≠ 0) : Passed tr rid ∧ i ∉ C.plus (D.sideOf rid false) := by
  unfold Sign.dealer at h
  split_ifs at h with e
  · exact ⟨passed_of_cell e.1, fun c => h (e.2.choose_spec.1 i fun m => (mem_sdiff.1 m).2 c)⟩
  · exact absurd rfl h
theorem Trace.cast_line (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) {l} (hl : l ∈ r.cast) :
    l ∈ r.invite.invited ∧ l.index ∈ (r.invite.side l.new).all := by
  obtain ⟨x, -, -, -, c, -⟩ := (h.fine a).task h2
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (c l hl).1
  have i := ((h.fine a).list (by omega)).2.1 y hy
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((h.fine a).lines _ i)
  exact ⟨i, Com.mem_all_of_line hz⟩
theorem Trace.rows_task (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) :
    ∃ g P, r.task = some (.rows r.sets.1 r.sets.2 g P) ∧ old.threshold ≤ #r.sets.1 := by
  obtain ⟨x, e', -, -, -, c⟩ := (h.fine a).task h2
  obtain ⟨_, _, _, _, e⟩ := e
  rw [e] at c
  cases x with
  | setup => exact c.elim
  | rows S S' g P => exact ⟨g, P, by simp [Run.sets, e', Task.sets], by simpa [Run.sets, e', Task.sets] using c.2.1⟩
theorem Trace.rings_passed (hH : Injective D.H) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) (hp : Passed tr r.rid) :
    D.at p = D.ring old ∧ D.at p = D.ring new := by
  obtain ⟨q, m, r', old', new', b, e', ri, h8⟩ := hp
  obtain ⟨ro, -, pr, -⟩ := h.twin hH a h2 b e' h8 ri.symm
  obtain ⟨rfl, rfl⟩ := e.unique ro
  have : D.ring old = D.ring new := by rw [Design.ring, pr]; rfl
  rw [(h.fine a).ring]; cases r.me.new
  · rw [e.side.1]; exact ⟨rfl, this⟩
  · rw [e.side.2]; exact ⟨this.symm, rfl⟩
/-- The moves of the dealers join to the move of the cell. -/
theorem dealer_joins (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k tr) (a : Was tr p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) :
    (D.at p).joinCell (#r.sets.1 - old.f) ((D.at p).outputs r.sets.1 (#r.sets.1 - old.f) ((signOf tr).dealer D C κ r.rid)) = (signOf tr).cell D κ r.rid := by
  by_cases z : (signOf tr).cell D κ r.rid = 0
  · rw [Sign.dealer, dif_neg fun c => c.1 z, z]
    exact (congrArg _ (map_zero ((D.at p).outputsL _ _))).trans (map_zero _)
  obtain ⟨ta, si⟩ := names_eq hD.names h a h2
  have so : D.sideOf r.rid false = old := by rw [si, e.side.1]
  have se : (D.taskOf r.rid).sets.1 = r.sets.1 := by rw [Run.sets, ta]; rfl
  have split (c) : (signOf tr).Splits D C κ r.rid c ↔ (∀ i, i ∉ r.sets.1 \ C.plus old → c i = 0) ∧
      (D.ring old).joinCell (#r.sets.1 - old.f) ((D.ring old).outputs r.sets.1 (#r.sets.1 - old.f) c) = (signOf tr).cell D κ r.rid := by
    unfold Sign.Splits; dsimp only; rw [so, se]
  have ex : ∃ c, (signOf tr).Splits D C κ r.rid c := by
    have ad : old.Admissible D := e.side.1 ▸ (h.fine a).sides false
    obtain ⟨-, -, -, th⟩ := h.rows_task a h2 e
    have two := old.two_f (by have := ad.1.1; omega)
    have sub : r.sets.1 ⊆ old.all := fun i hi => e.side.1 ▸ (h.cast_line a h2 (l := ⟨false, i⟩) (mem_roles.2 hi)).2
    obtain ⟨Z, hZ, cZ⟩ := exists_subset_card_eq (s := r.sets.1 \ C.plus old) (n := #r.sets.1 - old.f)
      ((hC.plus old ad).2.2 ▸ le_card_sdiff _ _)
    obtain ⟨c, c₀, hc⟩ := (hD.rings old.setting.profile).solve (M := Cell T) (ad.1.lines (hZ.trans (sdiff_subset.trans sub))).points cZ
    obtain ⟨y, hy⟩ := (hD.rings old.setting.profile).cells (#r.sets.1 - old.f) (by omega) ((signOf tr).cell D κ r.rid)
    exact ⟨c y, (split _).2 ⟨fun i hi => c₀ y i fun m => hi (hZ m), by rw [Design.ring, hc y _ (hZ.trans sdiff_subset), hy]⟩⟩
  rw [Sign.dealer, dif_pos ⟨z, ex⟩, (h.rings_passed hD.names a h2 e (passed_of_cell z)).1]
  exact ((split _).1 ex.choose_spec).2

theorem pads_move (hH : Injective D.H) {l i j : Role} (c : ℕ)
    (z : st.Knows D (r.key D l) → ∀ h, scale D C r.rid j h • (signOf (st :: tr)).dealer D C κ r.rid i.index = 0) :
    r.padsV D ((signOf (st :: tr)).delta D C κ t) l i j c =
      ((List.range c).map fun h => - (scale D C r.rid j h • (signOf (st :: tr)).dealer D C κ r.rid i.index), 0) := by
  unfold Run.padsV
  rw [delta_eq hH fun _ => rfl]
  refine Prod.ext (List.map_congr_left fun h _ => ?_) rfl
  rw [delta_eq hH fun c => by simp only [Sign.amount, z c h, neg_zero]; rfl]; rfl
theorem dealt_move (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h : Trace D C k (st :: tr)) (a : Was (st :: tr) p n r) (h2 : 2 ≤ r.step) (e : r.Rows old new) (l : Role) :
    dealtV D ((signOf (st :: tr)).delta D C κ t) (D.at p) (.seed p n) old.f new.f l =
      ((List.range (if l.new then new.f + 1 else 1)).map fun h => scale D C r.rid l h • (signOf (st :: tr)).dealer D C κ r.rid r.me.index, 0) := by
  have hH := hD.names
  obtain ⟨-, si⟩ := names_eq hH h a h2
  have hide (c : st.Knows D (.seed p n)) : (signOf (st :: tr)).dealer D C κ r.rid r.me.index = 0 :=
    by_contra fun z => h.seed_hidden hH a h2 (h.shut hH a h2 (dealer_ne z).1) c
  have ro := role_eq h a h2
  have coef (a b) : ((signOf (st :: tr)).delta D C κ t (some (.seed p n), D.H (.coef (min a b) (max a b)))).1 =
      (hidCoef D C new a * hidCoef D C new b) • (signOf (st :: tr)).dealer D C κ r.rid r.me.index := by
    rw [delta_eq hH fun c => by simp only [Sign.amount, ro, hide c, smul_zero]; rfl]
    simp only [Sign.amount, ro, si, e.side.2, ofCell]
    rcases le_total a b with c | c <;> simp [c, mul_comm]
  have low (a) : ((signOf (st :: tr)).delta D C κ t (some (.seed p n), D.H (.low a))).1 =
      hidCoef D C old (a + 1) • (signOf (st :: tr)).dealer D C κ r.rid r.me.index := by
    rw [delta_eq hH fun c => by simp only [Sign.amount, ro, hide c, smul_zero]; rfl]
    simp only [Sign.amount, ro, si, e.side.1, ofCell]
  have coin (a) : ((signOf (st :: tr)).delta D C κ t (some (.seed p n), D.H (.coin a))).1.2 = 0 := by rw [delta_eq hH fun _ => rfl]; rfl
  have ao : old.Admissible D := e.side.1 ▸ (h.fine a).sides false
  have an : new.Admissible D := e.side.2 ▸ (h.fine a).sides true
  simp only [dealtV, coef, low, coin, scale, si, e.side.1, e.side.2, poly_cons, poly_range, smul_zero, sum_const_zero]
  by_cases z : (signOf (st :: tr)).dealer D C κ r.rid r.me.index = 0
  · simp only [z, smul_zero, sum_const_zero, add_zero]; split_ifs <;> rfl
  obtain ⟨r₁, r₂⟩ := h.rings_passed hH a h2 e (dealer_ne z).1
  split_ifs
  · refine Prod.ext (List.map_congr_left fun b _ => ?_) rfl
    simp only [smul_smul, ← sum_smul, ← mul_assoc, ← sum_mul, r₂, hid_sum hC an]
  · simp only [List.range_one, List.map_singleton, ← hid_sum hC ao, r₁, sum_range_succ', hidCoef_zero hD hC ao, hidCoef_zero hD hC an, smul_smul, ← sum_smul,
      ← add_smul, mul_sum, pow_succ', mul_assoc, pow_zero]
    rw [add_comm]

end KeyMoves
