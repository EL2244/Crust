import SeedEngine.Witness.ProgramCovered
import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.PlainRules
import SeedEngine.Proof.PlainCovered

/-! # The sealed program with a covered place meets the rules -/
noncomputable section
namespace SeedEngine.Witness.Covered
open Finset Function Classical Setting Setting.Program Proof.Plain

variable (Z : Sizes)

theorem star_spec : star Z ∉ Z.plus.1 := (exists_outside Z).choose_spec

theorem role_input (p) : (program Z).role (.input p) = .input p fun o _ => own Z p o.t := rfl
theorem role_total : (program Z).role .total = .opened univ ⟨[], univ.toList.map (given Z)⟩ .covered := rfl
theorem role_product : (program Z).role .product = .kept univ ⟨[(given Z 0, given Z 1)], []⟩ := rfl

/-- No place is bare. -/
theorem sealed : (program Z).Sealed := by rintro (p | _ | _) <;> trivial

/-- The sum is a covered place. -/
theorem covered : (program Z).Opens .total .covered := ⟨_, _, rfl⟩

theorem unlinked : ¬ (program Z).Linked := not_nonempty_empty

theorem framed : Sizes.Framed (program Z) := ⟨rfl, rfl, rfl, fun h => (unlinked Z h).elim, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem placed_given (p) {b : Prop} : (program Z).Placed b (given Z p) := placed_held _ _ _ _ _
theorem known_given (p) : (program Z).Known p (given Z p) := known_held _ _ _ _

theorem card_seat (N : ℕ) : Fintype.card (Seat N) ≤ N + 2 := by
  have := Fintype.card_le_of_injective (β := Option (Option (Fin N)))
    (fun | Seat.input p => some (some p) | .total => some none | .product => none)
    (by rintro (p | _ | _) (p' | _ | _) h <;> simp_all)
  simpa using this

theorem shape : (program Z).Shape (Sizes.profile (parse Z) 255) := by
  refine (framed Z).shape _ _ ?_ ⟨?_, ?_⟩ (fun _ => .inl rfl) ?_ one_le_two ?_ ?_ (fun h => (unlinked Z h).elim)
    (fun j h => (notMem_empty j h).elim) fun ι => ι.2.elim
  · have := card_seat Z.N
    have := Z.few
    change Fintype.card (Seat Z.N) + Fintype.card (Fin Z.N) ≤ _
    rw [Fintype.card_fin]
    omega
  · rintro (p | _ | _) S φ - (h | ⟨how, h⟩) <;> cases h <;> simp
  · rintro c j φ - h
    cases h
    simp
  · rintro (p | _ | _)
    · exact ⟨⟨le_rfl, mem_univ _⟩, one_le_two⟩
    · refine ⟨⟨one_le_two, (framed Z).panel _, ⟨by simp, fun w hw => ?_⟩, (framed Z).checks _⟩, le_rfl⟩
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hw
      exact placed_given Z p
    · refine ⟨⟨one_le_two, (framed Z).panel _, ⟨fun t ht => ?_, by simp⟩, (framed Z).checks _⟩, le_rfl⟩
      cases List.mem_singleton.1 ht
      exact ⟨placed_given Z _, placed_given Z _, rfl⟩
  · rintro c j φ h
    cases h
    refine ⟨by simp, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    exacts [⟨placed_given Z _, known_given Z _⟩, ⟨placed_known _ _ _ _, known_known _ _ _⟩]
  · rintro (_ | _ | _ | _) (_ | p) u h <;> cases h
    · exact ⟨placed_held _ _ _ _ _, by simp⟩
    · exact ⟨placed_given Z p, fun j hj => mem_singleton.1 hj ▸ known_given Z p⟩

theorem laid : (program Z).Laid (layout Z) := by
  refine ⟨fun a b hs hm => Prod.ext hs (Prod.ext (funext fun p => hm (.input p) trivial) (hm .product trivial)),
    fun a m => ⟨(a.1, fun p => m (.input p), m .product), rfl, ?_⟩⟩
  rintro (p | _ | _) h
  exacts [rfl, h.elim, rfl]

theorem own_streams (p) : (layout Z).Streams (own Z p) := fun t t' h => sum_congr rfl fun U _ => by
  have := congrArg (Option.map fun a : Fin Z.N → ZMod 2 => a p) (h U)
  exact congrArg (Option.getD · 0) ((Option.map_map ..).symm.trans (this.trans (Option.map_map ..)))

theorem built_given {view A B} {p} (h : A (.input p)) : (program Z).Built (layout Z) view A B (given Z p) :=
  Built.input (P := program Z) h (role_input Z p)

/-- All wires are built from the constructors. -/
theorem wired : (program Z).Wired (layout Z) := by
  refine ⟨laid Z, ?_, ?_, fun j h => (notMem_empty j h).elim, fun ι => ι.2.elim, ?_, fun _ _ _ _ => rfl, own_streams Z⟩
  · rintro (p | _ | _)
    · exact fun _ _ t t' h => funext fun _ => own_streams Z p t t' h
    · refine ⟨by simp, fun w hw => ?_⟩
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hw
      exact built_given Z (show 1 < 2 by decide)
    · refine ⟨fun t ht => ?_, by simp⟩
      cases List.mem_singleton.1 ht
      exact ⟨built_given Z (show 1 < 2 by decide), built_given Z (show 1 < 2 by decide), rfl⟩
  · rintro c j φ h
    cases h
    refine ⟨by simp, fun w hw => ?_⟩
    rcases List.mem_pair.1 hw with rfl | rfl
    · exact built_given Z (show 1 < 3 by decide)
    · exact Built.family (P := program Z) (L := layout Z) 0 _ fun a => ⟨Z.bit.up (a c), Z.bit.up_mem _⟩
  · rintro (_ | _ | _ | _) (_ | p) u h <;> cases h
    · exact ⟨Built.kept (P := program Z) trivial (role_product Z), Z.bit_exact⟩
    · exact ⟨built_given Z trivial, Z.bit_exact⟩

/-! ## True replies -/

/-- The sum of the pieces `g` over the sets without `p`. -/
def part (p : Fin Z.N) (g : Strand Z.N → ZMod 2) (t : (setting Z).Sets → Strand Z.N) : ZMod 2 :=
  ∑ U : (setting Z).Sets, if p ∈ U.1 then 0 else g (t U)

variable {Z}

theorem part_congr {p g} {t t' : (setting Z).Sets → Strand Z.N} (hk : known (G := setting Z) t = known t')
    (h : p ∉ Z.plus.1 → g (t Z.plus) = g (t' Z.plus)) : part Z p g t = part Z p g t' := sum_congr rfl fun U _ => by
  by_cases hU : U = Z.plus
  · subst hU
    split_ifs with c
    exacts [rfl, h c]
  · rw [known_eq (G := setting Z) hk hU]

theorem part_iff {p g} {t t' : (setting Z).Sets → Strand Z.N} (hk : known (G := setting Z) t = known t') (hp : p ∉ Z.plus.1) :
    part Z p g t = part Z p g t' ↔ g (t Z.plus) = g (t' Z.plus) := by
  refine ⟨fun e => ?_, fun e => part_congr hk fun _ => e⟩
  unfold part at e
  rw [← add_sum_erase _ _ (mem_univ Z.plus), ← add_sum_erase _ _ (mem_univ Z.plus), if_neg hp, if_neg hp,
    sum_congr rfl fun U hU => by rw [known_eq (G := setting Z) hk (ne_of_mem_erase hU)]] at e
  exact add_right_cancel e

theorem own_held (p) (t : (setting Z).Sets → Strand Z.N) : own Z p (held (G := setting Z) p t) = part Z p (·.1 p) t :=
  sum_congr rfl fun U _ => by
    unfold held
    split_ifs <;> rfl

variable (h : (setting Z).Hand) (x : Fin Z.N → Unit) (e : (setting Z).Replies)

theorem pr_mask (p) : Z.bit.pr ((program Z).masked (.input p) none h) = part Z p (·.2.1 p) h.t :=
  pr_masked_input (program Z) h (role_input Z p)

theorem pr_given (p) : Z.bit.pr ((program Z).wire (given Z p) none h e) = part Z p (·.2.1 p) h.t + e (.input p) := by
  rw [← pr_mask, ← Z.bit.pr_up (e (.input p)), ← map_add]
  exact congrArg _ (wire_input (program Z) none h e (role_input Z p))

theorem pr_source (p) : Z.bit.pr ((program Z).wire (source Z p) none h e) = part Z p (·.1 p) h.t := by
  rw [source, wire_known_none, map_sum]
  refine sum_congr rfl fun U _ => ?_
  split_ifs
  exacts [map_zero _, Z.bit.pr_up _]

theorem truth_input (p) : (program Z).truth h x e (.input p) = part Z p (·.1 p) h.t - part Z p (·.2.1 p) h.t := by
  rw [← own_held, ← pr_mask]
  rfl

theorem truth_total : (program Z).truth h x e .total =
    ∑ p, (part Z p (·.2.1 p) h.t + (program Z).before 2 e (.input p)) := by
  change Z.bit.pr ((program Z).form ⟨[], univ.toList.map (given Z)⟩ 1 none h ((program Z).before 2 e) - 0) = _
  rw [form_one, sub_zero, List.map_nil, List.sum_nil, zero_add, List.map_map, sum_map_toList, map_sum]
  exact sum_congr rfl fun p _ => pr_given h _ p

theorem truth_product : (program Z).truth h x e .product =
    Z.bit.pr ((program Z).wire (given Z 0) none h ((program Z).before 2 e) *
      (program Z).wire (given Z 1) none h ((program Z).before 2 e)) - ∑ U, (h.t U).2.2 := by
  change Z.bit.pr ((program Z).form ⟨[(given Z 0, given Z 1)], []⟩ 1 none h ((program Z).before 2 e) -
    (program Z).masked .product none h) = _
  rw [map_sub, form_one]
  exact congrArg₂ (· - ·) (by simp) (pr_masked_kept (program Z) h (role_product Z))

/-! ## The rules -/

theorem rest_iff {t t' : (setting Z).Sets → Strand Z.N} : (matching Z).rest t = (matching Z).rest t' ↔
    (∀ p, p ≠ star Z → (t Z.plus).1 p = (t' Z.plus).1 p) ∧ ∀ p ∈ Z.plus.1, (t Z.plus).2.1 p = (t' Z.plus).2.1 p := by
  refine Prod.ext_iff.trans (and_congr ⟨fun c p hp => ?_, fun c => funext fun p => ?_⟩ ⟨fun c p hp => ?_, fun c => funext ?_⟩)
  · simpa [matching, update_of_ne hp] using congrFun c p
  · by_cases hp : p = star Z
    · simp [matching, hp]
    · simpa [matching, update_of_ne hp] using c p hp
  · simpa [matching, hp] using congrFun c (.input p)
  · rintro (p | _ | _)
    · by_cases hp : p ∈ Z.plus.1
      · simpa [matching, hp] using c p hp
      · simp [matching, hp]
    all_goals rfl

theorem piece_other {p} (hp : p ≠ star Z) (t) : (matching Z).piece t (.input p) = (t Z.plus).2.1 p := if_neg hp
theorem piece_star (t) : (matching Z).piece t (.input (star Z)) = (t Z.plus).1 (star Z) := if_pos rfl
theorem rank_other {p} (hp : p ≠ star Z) : (matching Z).rank (.input p) = 0 := if_neg hp
theorem rank_star : (matching Z).rank (.input (star Z)) = 2 := if_pos rfl

variable (Z)

theorem splits : (program Z).Splits (matching Z) := by
  have pp (a : Strand Z.N) (t : (setting Z).Sets → Strand Z.N) : pick (G := setting Z) a t Z.plus = a := pick_plus ..
  refine fun t => ⟨fun a hr hp => ?_, fun m => ⟨(update (t Z.plus).1 (star Z) (m (.input (star Z))),
    fun p => if p ∈ Z.plus.1 then (t Z.plus).2.1 p else if p = star Z then m .total else m (.input p), m .product), ?_, ?_⟩⟩
  · have hr := rest_iff.1 hr
    rw [pp] at hr
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun p => ?_) ?_)
    · by_cases c : p = star Z
      · have := hp (.input (star Z)) (star_spec Z)
        rwa [piece_star, piece_star, pp, ← c] at this
      · exact hr.1 p c
    · by_cases c : p ∈ Z.plus.1
      · exact hr.2 p c
      by_cases d : p = star Z
      · have : (pick (G := setting Z) a t Z.plus).2.1 (star Z) = (t Z.plus).2.1 (star Z) := hp .total trivial
        rwa [pp, ← d] at this
      · have := hp (.input p) c
        rwa [piece_other d, piece_other d, pp] at this
    · have : (pick (G := setting Z) a t Z.plus).2.2 = _ := hp .product trivial
      rwa [pp] at this
  · refine rest_iff.2 ⟨fun p c => ?_, fun p c => ?_⟩ <;> rw [pp]
    exacts [update_of_ne c _ _, if_pos c]
  · rintro (p | _ | _) c
    · by_cases d : p = star Z
      · rw [d, piece_star, pp]
        exact update_self ..
      · rw [piece_other d, pp]
        exact (if_neg c).trans (if_neg d)
    · change (pick (G := setting Z) _ t Z.plus).2.1 (star Z) = _
      rw [pp]
      exact (if_neg (star_spec Z)).trans (if_pos rfl)
    · change (pick (G := setting Z) _ t Z.plus).2.2 = _
      rw [pp]

theorem ordered : (program Z).Ordered (matching Z) := by
  intro h h' x e p _ ha _ hm lower
  have hr := rest_iff.1 ha.2.1
  have others : (∀ p, p ∉ Z.plus.1 → p ≠ star Z → (matching Z).piece h.t (.input p) = (matching Z).piece h'.t (.input p)) →
      ∀ p, p ≠ star Z → (h.t Z.plus).2.1 p = (h'.t Z.plus).2.1 p := fun c p d => by
    by_cases b : p ∈ Z.plus.1
    · exact hr.2 p b
    · simpa only [piece_other d] using c p b d
  rcases p with p | _ | _
  · rw [truth_input, truth_input]
    by_cases d : p = star Z
    · subst d
      rw [piece_star, piece_star, part_congr (g := (·.2.1 (star Z))) ha.1 fun _ => lower .total trivial (by
        rw [rank_star]; exact one_lt_two), sub_left_inj]
      exact part_iff ha.1 hm
    · rw [piece_other d, piece_other d, part_congr (g := (·.1 p)) ha.1 fun _ => hr.1 p d, sub_right_inj]
      exact part_iff ha.1 hm
  · have o := others fun p b d => lower (.input p) b (by rw [rank_other d]; exact one_pos)
    rw [truth_total, truth_total, ← add_sum_erase _ _ (mem_univ (star Z)), ← add_sum_erase _ _ (mem_univ (star Z)),
      sum_congr rfl fun p hp => by rw [part_congr (g := (·.2.1 p)) ha.1 fun _ => o p (ne_of_mem_erase hp)],
      add_left_inj, add_left_inj]
    exact part_iff ha.1 (star_spec Z)
  · have o := others fun p b d => lower (.input p) b (by rw [rank_other d]; exact three_pos)
    have all (p : Fin Z.N) : (program Z).wire (given Z p) none h ((program Z).before 2 e) =
        (program Z).wire (given Z p) none h' ((program Z).before 2 e) := by
      refine (wire_input (program Z) none h _ (role_input Z p)).trans
        (.trans ?_ (wire_input (program Z) none h' _ (role_input Z p)).symm)
      rw [masked_congr (h := h) (h' := h') fun U => ?_]
      by_cases hU : U = Z.plus
      · subst hU
        by_cases d : p = star Z
        · subst d
          exact lower .total trivial (show 1 < 3 by decide)
        · exact o p d
      · rw [known_eq ha.1 hU]
    rw [truth_product, truth_product, all, all, sub_right_inj, ← add_sum_erase _ _ (mem_univ Z.plus),
      ← add_sum_erase _ _ (mem_univ Z.plus), sum_congr rfl fun U hU => by rw [known_eq ha.1 (ne_of_mem_erase hU)], add_left_inj]
    rfl

theorem unread : (program Z).Unread (matching Z) := by
  refine ⟨fun h h' _ _ => ⟨?_, ?_, ?_, ?_, fun _ => rfl⟩, fun _ _ => sealed Z⟩
  · rintro x x' e e' (p | _ | _) ⟨S, φ, c⟩ <;> cases c
  · rintro e e' (p | _ | _) S term ws cut c <;> cases c
  · rintro j x e y (p | _ | _) <;> rfl
  · rintro (p | _ | _) j value x e d c <;> cases c

theorem meets : (program Z).Meets := by
  rintro h x e c j φ - hc - st j' φ' hc'
  cases hc
  cases hc'
  have := st (.input c) _ (role_input Z c)
  rw [truth_input] at this
  change Z.bit.pr ((program Z).form ⟨[], [given Z c, source Z c]⟩ 1 none h ((program Z).before 3 e)) = 0
  rw [form_one, List.map_nil, List.sum_nil, zero_add, List.map_cons, List.map_singleton, List.sum_pair, map_add, pr_given,
    pr_source, show (program Z).before 3 e (.input c) = e (.input c) from if_pos (show 1 < 3 by decide), this,
    add_sub_cancel]
  exact CharTwo.add_self_eq_zero _

theorem cancels : (program Z).Cancels (matching Z) := by
  have w := wiredDrops _ _ _ (layout Z) (fun _ _ _ _ _ => 0) (shape Z) (wired Z)
  refine coveredCancels _ _ _ _ _ (shape Z) (sealed Z) (splits Z) (ordered Z) (unread Z) w.1 w.2 fun t a c => ?_
  have c := rest_eq.1 c
  exact rest_iff.2 ⟨fun p _ => congrFun c.1 p, fun p hp => c.2 (.input p) trivial (not_not.2 hp)⟩

/-- The program meets all rules. -/
theorem good : (program Z).Good (matching Z) (Sizes.profile (parse Z) 255) :=
  ⟨shape Z, (framed Z).separates, meets Z, splits Z, ordered Z, unread Z, cancels Z, fun c => (c (sealed Z)).elim,
    fun c => (unlinked Z c).elim⟩

theorem fields_le {G : Setting} (y : G.Request) (h : ∀ s c, y.prog.reads s c = none) : #y.fields ≤ Fintype.card G.H := by
  unfold Request.fields
  rw [filter_false_of_mem fun _ _ ⟨s, c, d, _⟩ => by simp [h s c] at d, union_empty]
  exact card_image_le.trans (card_le_univ _)

/-- **A profile with a covered place meets the premises,** for each corrupt set and each `C⁺`. -/
theorem covered_ok : ∀ Z : Sizes, (Z.setting (names Z.N)).Ok ∧
    ∃ M, (Sizes.profile (n := names Z.N) (parse Z) 255).Ok M := fun Z =>
  ⟨Z.setting_ok _, fun _ => matching Z, Sizes.profile_ok _ _ _ (by norm_num) fun salt y hy => by
    cases hy
    refine ⟨good Z, ?_⟩
    exact (fields_le (G := setting Z) _ fun _ _ => rfl).trans ((Fintype.card_fin _).trans_le Z.few)⟩

/-- What the program holds: each list of salts names it, it is sealed, the sum is covered, the product is kept, each holder has
an input and an own claim, and the late read of a holder is the value of its bit. -/
theorem covered_holds : (∀ salt, ∃ y, parse Z salt = some y ∧ y.prog = program Z) ∧ (program Z).Sealed ∧
    (program Z).Opens .total .covered ∧ (∃ S φ, (program Z).role .product = .kept S φ ∧ φ.prods ≠ []) ∧
    (∀ p, (∃ v, (program Z).role (.input p) = .input p v) ∧ ∃ φ, (program Z).claim p = some (p, φ)) ∧
    ∀ p h e, (program Z).late p (held p h.t) = Z.bit.pr ((program Z).wire (source Z p) none h e) :=
  ⟨fun _ => ⟨_, rfl, rfl⟩, sealed Z, covered Z, ⟨_, _, rfl, List.cons_ne_nil _ _⟩, fun _ => ⟨⟨_, rfl⟩, _, rfl⟩,
    fun p h e => (own_held p h.t).trans (pr_source h e p).symm⟩

/-- The matching is not the natural one: the piece of the sum is a mask, and the piece of one input is a source. -/
theorem covered_swaps (t : (setting Z).Sets → Strand Z.N) :
    (matching Z).piece t .total = (program Z).mask (.input (star Z)) (t Z.plus) ∧
    (matching Z).piece t (.input (star Z)) = (layout Z).src (t Z.plus) (star Z) := ⟨rfl, piece_star t⟩

/-- Control: the natural matching leaves the covered place with no piece. -/
theorem natural_fails (gap) : ¬ (program Z).Splits ((program Z).natural (layout Z) gap) := fun c =>
  let ⟨_, _, h⟩ := (c 0).2 fun _ => (1 : ZMod 2)
  absurd (h .total trivial) (show (0 : ZMod 2) ≠ 1 by decide)

end SeedEngine.Witness.Covered
