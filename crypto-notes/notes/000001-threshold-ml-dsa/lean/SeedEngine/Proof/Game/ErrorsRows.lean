import SeedEngine.Proof.Game.ErrorsBase
/-! The rows of places, claims and coins, on values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Errors
open Common Finset Function Classical Setting
variable {G : Setting} [G.Chosen] {X : G.Profile} {P : G.Program} {N : G.Matching} {W : G.World} {x : G.H → G.Priv} {T : G.Track}
  {t : G.Table} {v : G.View} {sums : G.Replies} {u : G.Seen} {D : G.H → G.World} {S : Set G.H} {j : G.H}

theorem sum_linear {k : Kind G.H G.σ} (ws : List (G.Wire k)) (o : Option G.H) (h : G.Hand) (e : G.Replies) :
    ∑ s, P.linear ws (only s 1) o h e = P.linear ws 1 o h e := by
  unfold Program.linear
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
    simp [only]

theorem formRow_value {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) (φ : G.Form k) (y : G.σ → k.P)
    (o : Option G.H) (h : G.Hand) (e : G.Replies) :
    (P.formRow ι φ y o h e).value = ι.factor * ι.emb (P.form φ 1 o h e - ∑ s, y s) := by
  have e1 : ((P.formRow ι φ y o h e).prods.map fun a => a.2.1 * a.2.2).sum =
      ι.factor * ι.emb (φ.prods.map fun t => (1 : G.σ → k.P) t.1.slot * (P.wire t.1 o h e * P.wire t.2 o h e)).sum := by
    simp only [Program.formRow]
    induction φ.prods with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, map_add, map_mul, Pi.one_apply, one_mul]
      ring
  have e2 : ∑ s, (P.formRow ι φ y o h e).lin s = ι.factor * ι.emb (P.linear φ.lin 1 o h e - ∑ s, y s) := by
    simp only [Program.formRow]
    rw [← mul_sum, ← map_sum, sum_sub_distrib, sum_linear]
  rw [Row.value, e1, e2, Program.form, ← mul_add, ← map_add, add_sub_assoc]

theorem form_mem (hW : P.Values W.toHand) {k : Kind G.H G.σ} {φ : G.Form k} {b : Prop} (hφ : φ.All (P.Placed b)) (e : G.Replies) :
    P.form φ 1 none W.toHand e ∈ k.W := by
  have m {w : G.Wire k} (_ : P.Placed b w) : P.wire w none W.toHand e ∈ k.W := wire_mem hW w e
  refine add_mem (list_sum_mem ?_) (list_sum_mem ?_)
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact mul_mem (one_mem _) (mul_mem (m (hφ.1 b hb).1) (m (hφ.1 b hb).2.1))
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact mul_mem (one_mem _) (m (hφ.2 b hb))

theorem masked_mem (p : G.Place) (h : G.Hand) : P.masked p none h ∈ (G.kind (G.sort p)).W := by
  simp only [Program.masked]
  split
  · refine sum_mem fun U _ => ?_
    unfold without
    split_ifs
    exacts [(G.kind (G.sort p)).W.zero_mem, Kind.up_mem _ _]
  · exact sum_mem fun U _ => Kind.up_mem _ _
  · exact sum_mem fun U _ => Kind.up_mem _ _
  · exact (G.kind (G.sort p)).W.zero_mem

/-- A value and the lift of what is sent of it have one image in a check ring. -/
theorem into_up {k : Kind G.H G.σ} {c : CheckRing G.H G.σ} (ι : k.Into c) {a : k.P} (ha : a ∈ k.W) :
    ι.factor * ι.emb a = ι.factor * ι.emb (k.up (k.pr a)) := by
  rw [← sub_eq_zero, ← mul_sub, ← map_sub, ι.zero _ (sub_mem ha (k.up_mem _)), map_sub, k.pr_up, sub_self]

/-- The form of a kept or open place. -/
theorem checked_form (hP : P.Shape X) {p : G.Place} (hp : P.Checked p) :
    ∃ φ : G.Form (G.kind (G.sort p)), 1 ≤ P.round p ∧ φ.All (P.Placed (P.Sealed ∧ ¬ P.Opens p .fixed)) ∧ P.Checks (G.sort p) ∧
      (∀ h x e, P.truth h x e p = (G.kind _).pr (P.form φ 1 none h (P.before (P.round p) e) - P.masked p none h)) ∧
      ∀ c ι (W : G.World) u, P.into (G.sort p) c = some ι → P.row c none W u (.place p) =
        P.formRow ι φ (only (P.maskSlot p) (P.masked p none W.toHand) + only (P.maskSlot p) ((G.kind _).up (P.replies u p)))
          none W.toHand (P.before (P.round p) (P.replies u)) := by
  have hf := (hP.places p).1
  rcases hp with ⟨S, φ, hr⟩ | ⟨how, S, φ, hr⟩
  · simp only [Program.Fitted, hr] at hf
    exact ⟨φ, hf.1, hf.2.2.1, hf.2.2.2, fun h x e => by simp only [Program.truth, hr],
      fun c ι W u hi => by simp only [Program.row, hr, hi]⟩
  · simp only [Program.Fitted, hr] at hf
    exact ⟨φ, hf.1, hf.2.2.1, hf.2.2.2, fun h x e => by simp only [Program.truth, hr],
      fun c ι W u hi => by simp only [Program.row, hr, hi]⟩

/-- The row of a kept or open place is its true reply less its reply. -/
theorem place_value (hP : P.Shape X) (hW : P.Values W.toHand) {p : G.Place} (hp : P.Checked p) {c : G.Rg}
    {ι : (G.kind (G.sort p)).Into (G.ring c)} (hi : P.into (G.sort p) c = some ι) (x : G.H → G.Priv) :
    (P.row c none W u (.place p)).value =
      ι.factor * ι.emb ((G.kind _).up (P.truth W.toHand x (P.replies u) p - P.replies u p)) := by
  obtain ⟨φ, -, hφ, -, ht, hrow⟩ := checked_form hP hp
  rw [hrow c ι W u hi, formRow_value, ht]
  simp only [Pi.add_apply, sum_add_distrib, sum_only]
  rw [into_up ι (sub_mem (form_mem hW hφ _) (add_mem (masked_mem p _) (Kind.up_mem _ _)))]
  simp only [map_sub, map_add, Kind.pr_up, sub_sub]

theorem empty_value {Λ : Type} [CommRing Λ] : (⟨[], 0⟩ : G.Row Λ).value = 0 := by simp [Row.value]

theorem place_none {p : G.Place} {c : G.Rg} (h : ¬ P.Checked p ∨ P.into (G.sort p) c = none) (o : Option G.H) :
    P.row c o W u (.place p) = ⟨[], 0⟩ := by
  simp only [Program.row]
  split
  · rename_i S φ ι hr hi
    rcases h with h | h
    · exact absurd (Or.inl ⟨S, φ, hr⟩) h
    · rw [h] at hi; cases hi
  · rename_i S φ how ι hr hi
    rcases h with h | h
    · exact absurd (Or.inr ⟨how, S, φ, hr⟩) h
    · rw [h] at hi; cases hi
  · rfl

theorem claim_none {n : G.Claim} {c : G.Rg} (h : P.claim n = none ∨ P.into (G.claimSort n) c = none) (o : Option G.H) :
    P.row c o W u (.claim n) = ⟨[], 0⟩ := by
  simp only [Program.row]
  split
  · rename_i j φ ι hr hi
    rcases h with h | h
    · rw [h] at hr; cases hr
    · rw [h] at hi; cases hi
  · rfl

theorem claim_value {n : G.Claim} {c : G.Rg} {φ : G.Form (G.kind (G.claimSort n))} (hn : P.claim n = some (j, φ))
    {ι : (G.kind (G.claimSort n)).Into (G.ring c)} (hi : P.into (G.claimSort n) c = some ι) :
    (P.row c none W u (.claim n)).value =
      ι.factor * ι.emb (P.form φ 1 none W.toHand (P.before (P.depth + 1) (P.replies u))) := by
  simp only [Program.row, hn, hi, formRow_value, Pi.zero_apply, sum_const_zero, sub_zero]

theorem recorded_checked (hP : P.Shape X) {p : G.Place} (hp : P.Checked p) : P.Recorded (.prog p) ∧ ¬ P.IsLoose (.prog p) := by
  obtain ⟨φ₀, h1, -⟩ := checked_form hP hp
  rcases hp with ⟨S, φ, hr⟩ | ⟨how, S, φ, hr⟩
  all_goals
    refine ⟨⟨?_, ?_, ?_, ?_, nofun⟩, ?_⟩
    · simp only [Program.when, hr]; omega
    · rintro ⟨p', _, _, _, _, _, e, h⟩
      cases e; rw [hr] at h; cases h
    · rintro ⟨p', e, ⟨_, _, h⟩ | ⟨_, _, h, -⟩⟩ <;> (cases e; rw [hr] at h; cases h)
    · intro j h
      simp only [Program.owner, hr] at h
      cases h
    · rintro ⟨p', e, _, _, _, h⟩
      cases e; rw [hr] at h; cases h

theorem stands_of_honest (hP : P.Shape X) (h : Whole P N W x T t v sums) (hj : j ∉ G.corrupt) :
    P.Stands W.toHand x (P.replies v.seen) j := by
  intro p value hr
  have hf := (hP.places p).1
  simp only [Program.Fitted, hr] at hf
  have := h.stands (.prog p) j (by simp only [Program.when, hr]; omega) (by simp only [Program.owner, hr]) hj
    (fun p' a e c => by cases e; rw [hr] at c; cases c)
  simp only [actual, Program.owner, Program.listed, hr] at this
  simp only [Program.truth, hr]
  exact this

theorem formed_of_checked {p : G.Place} (hp : P.Checked p) : P.Formed p := by
  rcases hp with ⟨S, φ, hr⟩ | ⟨how, S, φ, hr⟩ <;> simp only [Program.Formed, hr]

theorem row_place (hP : P.Shape X) (h : Whole P N W x T t v sums) (c : G.Rg) (p : G.Place) :
    (P.row c none W v.seen (.place p)).value = T.rowValue P t v c (.place p) := by
  simp only [Track.rowValue]
  split_ifs with hp
  · cases hi : P.into (G.sort p) c with
    | none => rw [place_none (Or.inr hi), empty_value]; rfl
    | some ι =>
      have hr := recorded_checked hP hp
      rw [place_value hP h.spread.values hp hi x, h.record _ hr.1 hr.2, actual_prog (Or.inr (formed_of_checked hp))]
      rfl
  · rw [place_none (Or.inl hp), empty_value]

theorem form_known (h : Spread P W D S) (hj : j ∈ S) {k : Kind G.H G.σ} {φ : G.Form k}
    (hφ : φ.All fun w => P.Placed False w ∧ P.Known j w) (c : G.σ → k.P) (e : G.Replies) :
    P.form φ c none (P.mine j (D j).toHand) e = P.form φ c none W.toHand e := by
  unfold Program.form Program.linear
  congr 2
  · exact List.map_congr_left fun a ha => by
      rw [wire_known h hj (hφ.1 a ha).1.1 (hφ.1 a ha).1.2, wire_known h hj (hφ.1 a ha).2.1.1 (hφ.1 a ha).2.1.2]
  · exact List.map_congr_left fun a ha => by rw [wire_known h hj (hφ.2 a ha).1 (hφ.2 a ha).2]

theorem placed_of_claim {k : Kind G.H G.σ} {φ : G.Form k} (hφ : φ.All fun w => P.Placed False w ∧ P.Known j w) :
    φ.All (P.Placed False) :=
  ⟨fun a ha => ⟨(hφ.1 a ha).1.1, (hφ.1 a ha).2.1.1, (hφ.1 a ha).2.2⟩, fun a ha => (hφ.2 a ha).1⟩

theorem row_claim (ok : G.Ok) (hP : P.Good N X) (h : Whole P N W x T t v sums) (c : G.Rg) (n : G.Claim) :
    (P.row c none W v.seen (.claim n)).value = T.rowValue P t v c (.claim n) := by
  simp only [Track.rowValue]
  cases hn : P.claim n with
  | none => rw [claim_none (Or.inl hn), empty_value]; rfl
  | some a =>
    obtain ⟨j, φ⟩ := a
    have hc := hP.shape.claims n j φ hn
    simp only [Option.map_some, Option.getD_some]
    cases hi : P.into (G.claimSort n) c with
    | none => simp only [claim_none (Or.inr hi), empty_value, ite_self]
    | some ι =>
      split_ifs with hj
      · rw [claim_value hn hi, claim_value hn hi]
        exact congrArg _ (congrArg _ (form_known h.spread hj hc.2.1 _ _).symm)
      · have hj' := honest_of_not_plus ok hj
        rw [claim_value hn hi, ι.zero _ (form_mem h.spread.values (placed_of_claim hc.2.1) _)]
        exact hP.meets W.toHand x _ n j φ h.spread.values hn (h.allowed j (hP.shape.preparers.1 hc.1) hj')
          (stands_of_honest hP.shape h hj') j φ hn

theorem coin_value (b : Bool) : (P.row .two none W u (.coin b)).value =
    if P.Linked then P.term none W u (.coin b) - P.reply u (.coin b) else 0 := by
  simp only [Program.row, Program.linkRow, Row.value, Program.term, Setting.weights, List.map_nil, List.sum_nil, zero_add,
    Pi.one_apply, one_mul]
  split_ifs
  · exact sum_only _ _
  · simp

theorem row_coin (h : Whole P N W x T t v sums) (c : G.Rg) (b : Bool) :
    (P.row c none W v.seen (.coin b)).value = T.rowValue P t v c (.coin b) := by
  cases c with
  | two =>
    rw [coin_value]
    simp only [Track.rowValue]
    split_ifs with hl
    · rw [h.record (.coin b) ⟨?_, ?_, ?_, ?_, nofun⟩ ?_]
      · rfl
      · simp only [Program.when, if_pos hl]
        cases b <;> simp
      · rintro ⟨_, _, _, _, _, _, e, -⟩; cases e
      · rintro ⟨_, e, -⟩; cases e
      · intro j e; cases e
      · rintro ⟨_, e, -⟩; cases e
    · rfl
  | odd => exact empty_value
  | more r => exact empty_value

theorem place_true (hP : P.Shape X) (hW : P.Values W.toHand) {p : G.Place} (hp : P.Checked p)
    (h0 : ∀ c, (P.row c none W u (.place p)).value = 0) : P.replies u p = P.truth W.toHand x (P.replies u) p := by
  obtain ⟨-, -, -, ⟨c, hc⟩, -⟩ := checked_form hP hp
  obtain ⟨ι, hi⟩ := Option.isSome_iff_exists.1 hc
  have := h0 c
  rw [place_value hP hW hp hi x, ι.zero _ (Kind.up_mem _ _), Kind.pr_up, sub_eq_zero] at this
  exact this.symm

theorem claim_holds (hP : P.Shape X) (hW : P.Values W.toHand) {n : G.Claim}
    (h0 : ∀ c, (P.row c none W u (.claim n)).value = 0) : P.Holds W.toHand (P.replies u) n := by
  intro j φ hn
  have hc := hP.claims n j φ hn
  obtain ⟨c, hs⟩ := hc.2.2
  obtain ⟨ι, hi⟩ := Option.isSome_iff_exists.1 hs
  have := h0 c
  rwa [claim_value hn hi, ι.zero _ (form_mem hW (placed_of_claim hc.2.1) _)] at this

theorem coin_true (hl : P.Linked) {b : Bool} (h0 : (P.row .two none W u (.coin b)).value = 0) :
    P.reply u (.coin b) = P.term none W u (.coin b) := by
  rw [coin_value, if_pos hl, sub_eq_zero] at h0
  exact h0.symm

/-- A ring without rows has none, and so has a ring in which the program tests nothing. -/
theorem row_unrowed (hP : P.Shape X) {c : G.Rg} (hc : ¬ (c ∈ X.rowed ∧ P.Tests c)) (l : G.Line) :
    (P.row c none W u l).value = 0 := by
  have hi (s : G.S) : P.into s c = none := by
    by_contra e
    exact hc ⟨hP.rowed s c (Option.isSome_iff_ne_none.2 e), .inl ⟨s, Option.isSome_iff_ne_none.2 e⟩⟩
  have hl : c = .two → ¬ P.Linked := fun e l => hc ⟨e ▸ (hP.link l).2.2.1, .inr (.inr ⟨l, .inl e⟩)⟩
  cases l with
  | place p => rw [place_none (Or.inr (hi _)), empty_value]
  | claim n => rw [claim_none (Or.inr (hi _)), empty_value]
  | coin b =>
    cases c with
    | two => rw [coin_value, if_neg (hl rfl)]
    | odd => exact empty_value
    | more r => exact empty_value
  | layer j i =>
    cases c with
    | two =>
      have hd : j ∉ P.dealers := fun m => hl rfl ⟨j, m⟩
      simp only [Program.row, Program.linkRow, hd, false_and, if_false, empty_value]
    | odd => exact empty_value
    | more r => exact empty_value
  | leaves j =>
    cases c with
    | two =>
      have hd : j ∉ P.dealers := fun m => hl rfl ⟨j, m⟩
      simp only [Program.row, Program.linkRow, hd, if_false, empty_value]
    | odd => exact empty_value
    | more r => exact empty_value

end SeedEngine.Proof.Game.Errors
