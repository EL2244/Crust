import SeedEngine.Witness.ProgramExact

/-! # The program with an exact sum meets the rules -/
noncomputable section
namespace SeedEngine.Witness.Exact
open Finset Function Classical Setting Sizes Proof.Plain

variable (Z : Sizes)

theorem placed_side : (program Z).Placed False (side Z) :=
  placed_add _ (placed_public _ _ _) (placed_map _ (placed_drawn _ _ _) _) rfl

theorem fitted (p : Place) : (program Z).Fitted p ∧ (program Z).round p ≤ (program Z).depth := by
  have root {b} : (program Z).Placed b (root Z) := placed_drawn _ _ _
  have square {b} : (program Z).Placed b (square Z) := placed_held _ _ _ _ _
  cases p
  · refine ⟨⟨le_rfl, (framed Z).panel _, ⟨fun t ht => ?_, fun _ h => nomatch h⟩, (framed Z).checks _⟩, (by decide : 1 ≤ 7)⟩
    cases List.mem_singleton.1 ht
    exact ⟨root, root, rfl⟩
  · refine ⟨⟨(by decide : 1 ≤ 2), (framed Z).panel _, ⟨fun t ht => ?_, fun _ h => nomatch h⟩, (framed Z).checks _⟩,
      (by decide : 2 ≤ 7)⟩
    cases List.mem_singleton.1 ht
    exact ⟨root, square, rfl⟩
  · refine ⟨⟨(by decide : 1 ≤ 3), subset_rfl, fun w hw => ?_, fun _ => many'⟩, (by decide : 3 ≤ 7)⟩
    cases List.mem_singleton.1 hw
    exact placed_map _ (placed_drawn _ _ _) _

theorem card_place : Fintype.card Place ≤ 3 :=
  Fintype.card_le_of_injective (fun p => (⟨round p - 1, by cases p <;> decide⟩ : Fin 3)) (fun p p' h => by
    cases p <;> cases p' <;> first | rfl | exact absurd (congrArg Fin.val h) (by decide)) |>.trans_eq (Fintype.card_fin 3)

theorem shape (width : ℕ) : (program Z).Shape (profile (parse Z) width) := by
  refine (framed Z).shape _ _ ?_ ⟨fun p S φ _ h => ?_, fun c => c.elim⟩ (fun _ => .inl rfl) (fitted Z) (by decide : 1 ≤ 7)
    (fun c => c.elim) (fun s o u h => ?_) (fun _ => ⟨(by decide : 1 ≤ 3), (by decide : 3 + 4 ≤ 7), by simp, by simp⟩)
    (fun j _ l _ => ⟨(by decide : ∑ i : Fin 3, 2 ^ i.val < 2 ^ 23), fun i => ⟨placed_known _ _ _ _, known_known _ _ _⟩⟩)
    fun _ => placed_side Z
  · have := card_place
    have e : Fintype.card (names Z.N).Claim = 0 := Fintype.card_eq_zero
    change Fintype.card Place + _ ≤ _
    omega
  · cases p <;> rcases h with h | ⟨_, h⟩ <;> cases h <;> simp
  · cases s <;> cases h
    exact ⟨placed_held _ _ _ _ _, fun _ h => nomatch h⟩

theorem times_respects (c : Z.res.W) : (Kind.Map.times Z.res c).Respects := map_respects_of_exact Z.res_exact _

theorem plain : (program Z).Plain (layout Z) := by
  have root {v A B} : (program Z).Built (layout Z) v A B (root Z) :=
    .family (G := G Z) (L := layout Z) (k := Z.res) 0 _ fun a : Src Z.N => ⟨a.1, trivial⟩
  have base {v A B} : (program Z).Built (layout Z) v A B (base Z) :=
    .family (G := G Z) (L := layout Z) (k := Z.res) 0 _ fun a : Src Z.N => ⟨a.2.1, trivial⟩
  have square {v B} {A : Place → Prop} (h : A .square) : (program Z).Built (layout Z) v A B (square Z) :=
    .kept (G := G Z) (p := Place.square) h rfl
  refine ⟨⟨⟨fun a b h h' => ?_, fun a m => ⟨(a.1, m .square), rfl, fun p hp => ?_⟩⟩, fun p => ?_, fun c => c.elim, fun j _ l _ i => ?_,
    fun _ => ?_, fun s o u h => ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, fun p ⟨S, φ, h⟩ => ?_⟩
  · exact Prod.ext h (h' .square trivial)
  · cases p
    exacts [rfl, hp.elim, hp.elim]
  · cases p
    · refine ⟨fun t ht => ?_, fun _ h => nomatch h⟩
      cases List.mem_singleton.1 ht
      exact ⟨root, root, rfl⟩
    · refine ⟨fun t ht => ?_, fun _ h => nomatch h⟩
      cases List.mem_singleton.1 ht
      exact ⟨root, square (by decide : 1 < 2), rfl⟩
    · refine ⟨fun j x y t t' h => ?_, fun w hw => ?_⟩
      · have e (i) (U) : (t U).map (fun a => a.1.2.2 j i) = (t' U).map fun a => a.1.2.2 j i := by
          simpa [Option.map_map, layout, comp_def] using congrArg (Option.map fun a : Src Z.N => a.2.2 j i) (h U)
        simp only [count, e]
      · cases List.mem_singleton.1 hw
        exact .map (G := G Z) (k := Z.res) (k' := Z.res) (fun e => .times Z.res ⟨e .cube, trivial⟩) (fun _ => times_respects Z _) base
  · exact .family (G := G Z) (L := layout Z) (k := (G Z).bits) 0 _ fun a : Src Z.N => ⟨Z.bit.up (a.2.2 j i), Z.bit.up_mem _⟩
  · exact .add (.public' (G := G Z) (k := Z.res) 0 fun e => ⟨e .total, trivial⟩)
      (.map (G := G Z) (k := Z.res) (k' := Z.res) (fun e => .times Z.res ⟨-e .cube, trivial⟩) (fun _ => times_respects Z _) base) rfl
  · cases s <;> cases h
    exact ⟨square trivial, Z.res_exact⟩
  · cases p <;> cases h

variable (h : (G Z).Hand) (e : (G Z).Replies)

/-- The number of a holder in the tie is its private term. -/
theorem num_eq (j : Fin Z.N) : (program Z).num h e j () = count Z j (Program.held j h.t) := by
  refine congrArg (number _) (funext fun i => decide_eq_decide.2 (not_congr ?_))
  have e₁ : (program Z).wire (digit Z j i) none h ((program Z).before 4 e) =
      Z.bit.up (∑ U, ((Program.held j h.t U).map fun a => a.1.2.2 j i).getD 0) := by
    refine (wire_known_none (program Z) h _ _ _ _).trans ?_
    refine Eq.trans (sum_congr rfl fun U _ => ?_) (map_sum (ZMod.castHom (dvd_refl 2) FieldE) _ _).symm
    by_cases hU : j ∈ U.1 <;> simp [Program.held, hU]
  exact (congrArg (· = 0) e₁).to_iff.trans (map_eq_zero_iff _ (ZMod.castHom (dvd_refl 2) FieldE).injective)

/-- The side of the tie is the reply less the wire of the sum. -/
theorem side_eq : (program Z).wire (side Z) none h ((program Z).before 4 e) = e .total - (program Z).summed h e .total := by
  have e₁ : (program Z).summed h e .total = e .cube * ∑ U, (h.t U).1.2.1 := by
    change (program Z).linear [scaled Z] 1 none h _ = _
    rw [linear_one, List.map_singleton, List.sum_singleton, scaled, wire_map, base, wire_drawn_none]
    rfl
  rw [e₁, side, wire_add_none, wire_public, wire_map, base, wire_drawn_none, sub_eq_add_neg, ← neg_mul]
  rfl

theorem gaps : (program Z).Gaps (matching Z (program Z)) := fun _ h x y e _ _ _ => funext fun _ => by
  have known' (j) (hj : j ∈ Z.corrupt) :
      (fun U : (G Z).Sets => if j ∈ U.1 then none else known h.t U) = Program.held j h.t := funext fun U => by
    by_cases hU : j ∈ U.1
    · simp [Program.held, hU]
    · have : U ≠ (G Z).plus := fun e => hU (e ▸ Z.within hj)
      simp [Program.held, known, hU, this]
  have shown : (program Z).showsOn h x y e .total =
      ∑ j ∈ univ \ Z.corrupt, (count Z j (Program.held j h.t) : ZMod q) + (program Z).summed h e .total := by
    have hr : (program Z).role .total = role Z .total := rfl
    simp only [Program.showsOn, Program.privately, hr, role, if_true]
    rfl
  have left : (program Z).gap h e ⟨(), ()⟩ = ∑ j, (count Z j (Program.held j h.t) : ZMod q) -
      (program Z).wire (side Z) none h ((program Z).before 4 e) := by
    refine congrArg (· - _) (sum_congr rfl fun j _ => ?_)
    exact (Fintype.sum_unique _).trans ((one_mul _).trans (congrArg _ (num_eq Z h e j)))
  refine left.trans ?_
  change _ = gap Z _ ((program Z).open' h.vals) e _ ⟨(), ()⟩
  rw [gap, shown, side_eq, sum_congr (s₁ := Z.corrupt) rfl fun j hj => congrArg (fun t => (count Z j t : ZMod q)) (known' j hj),
    ← sum_sdiff (subset_univ Z.corrupt)]
  ring

theorem fields_le {G : Setting} (y : G.Request) (h : ∀ s c, y.prog.reads s c = none) : #y.fields ≤ Fintype.card G.H := by
  rw [Request.fields, filter_false_of_mem (fun _ _ ⟨s, c, hc, _⟩ => by simp [h s c] at hc), union_empty]
  exact card_image_le.trans (card_le_univ _)

/-- **A sum place that a tie makes exact meets all rules,** for each corrupt set and each `C⁺`. -/
theorem exact_ok : (G Z).Ok ∧ ∃ M, (profile (n := names Z.N) (parse Z) Z.N).Ok M := by
  refine ⟨Z.setting_ok _, matching Z, profile_ok _ _ _ (by have := Z.one; have := Z.many; omega) fun x y hy => ?_⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := plainRules _ _ _ _ (gap Z) (shape Z Z.N) (plain Z)
  refine ⟨⟨shape Z _, (framed Z).separates, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅, gaps Z⟩, ?_⟩
  exact (fields_le (G := G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)

end SeedEngine.Witness.Exact
