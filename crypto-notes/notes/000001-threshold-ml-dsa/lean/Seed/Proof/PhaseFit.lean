import Seed.Proof.PhaseFresh
/-! # Points off a polynomial come from a read entry with bad weights -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Game
open Core
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ} {α : Type}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G]
  [Nonempty G] [Fintype I] [Fintype Tl] {N B : ℕ} {η : ℝ} {z : w.Draws} {σ σ' : w.State} {xs ys : List w.Call}

theorem mem_step (hn : σ.shift.tail = none) {x : w.Call} (j : F) : (step z σ true x).mem j = σ.mem j ∨
    ∃ y m o, x = .round j y ∧ out z σ j y = some (m, o) ∧ (step z σ true x).mem j = m := by
  cases x
  case corrupt => simp only [step, clean_none hn]; split_ifs <;> exact .inl rfl
  case fix => simp only [step]; split_ifs <;> exact .inl rfl
  case round i y => ?_
  all_goals try exact .inl rfl
  simp only [step]
  obtain ⟨s, hs⟩ := before_real (z := z) (σ := σ) i y
  rw [hs]
  unfold record
  split
  · exact .inl rfl
  · rename_i m o h
    by_cases c : j = i
    · subst c
      exact .inr ⟨y, m, o, rfl, h, by simp⟩
    · exact .inl (by simp [c])
theorem frozen (hw : w.Ok N B η) {j : F} (h : j ∈ (after true z ys).corrupt) (hs : ys <:+ xs) :
    (after true z xs).mem j = (after true z ys).mem j := by
  obtain ⟨t, rfl⟩ := hs
  induction t with
  | nil => rfl
  | cons x t ih =>
    rcases mem_step (z := z) (σ := after true z (t ++ ys)) (x := x) (inv_after hw).shift.2 j with e | ⟨y, m, o, -, ho,
        -⟩
    · exact e.trans ih
    · exact absurd ((le_after true (List.suffix_append t ys)).corrupt h) (out_cases (inv_after hw).shift ho).2.2.1

/-- A member has read the weights of each post that it holds. -/
theorem held_read (hw : w.Ok N B η) {j i : F} {d : Dealing F w.τ} (κ : Bool)
    (h : ((after true z xs).mem j).held i = some d) :
    WasRead z xs (runOf w.plan ((after true z xs).mem j), κ, i, d.1) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [after_cons] at h ⊢
    have hg := (inv_after (z := z) (xs := xs) hw).good j
    rcases mem_step (z := z) (σ := after true z xs) (x := x) (inv_after hw).shift.2 j with e | ⟨y, m, o, rfl, ho, e⟩
        <;> rw [e] at h ⊢
    · exact (ih h).mono (List.suffix_cons _ _)
    obtain ⟨sn, tw, en⟩ := split_noted w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
    rcases round_cases (out_cases (inv_after hw).shift ho).2.2.2 with ⟨-, rfl, -⟩ |
      ⟨-, ⟨-, -, rfl⟩ | ⟨t, -, -, rfl | ⟨s, -, -, rfl⟩⟩⟩ | ⟨n, s, b, ps, sl, hm, rfl, -⟩
    · cases h
    · obtain ⟨J, a, b, ec, hJ⟩ := split_catchUp w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
      rw [ec] at h ⊢
      cases hj : ((after true z xs).mem j).joins with
      | none => exact absurd (congrFun (hg.fresh' (.inl hj)).1 i ▸ h :) (by simp)
      | some J' =>
        rw [hJ (by rw [hj]; rfl)]
        exact (ih h).mono (List.suffix_cons _ _)
    · rw [en] at h ⊢; exact (ih h).mono (List.suffix_cons _ _)
    · rw [en] at h ⊢; exact (ih h).mono (List.suffix_cons _ _)
    rw [en] at hm
    cases hm
    case deal hl _ _ hn =>
      subst hn
      have := (hg.fresh' (.inr (by simp [Member.rank, show ((after true z xs).mem j).last = _ from hl, Step.rank]))).1
      exact absurd (congrFun this i ▸ h :) (by simp)
    case state hl =>
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      unfold receive at hr
      obtain ⟨c, hr⟩ := Option.ite_none_left_eq_some.1 hr
      split at hr
      · rename_i d u a hx
        refine ⟨_, xs, List.suffix_rfl, κ, i, (mem_sdiff.1 (not_not.1 c)).1, ?_⟩
        simp only [entryOf, show ((after true z xs).mem j).last = _ from hl, hx]
        split_ifs at hr <;> cases hr <;> rfl
      · cases hr
    all_goals exact (ih h).mono (List.suffix_cons _ _)

/-- A member that has dealt is listed with its own key. -/
theorem own_key' (hw : w.Ok N B η) {j : F} (h : ((after true z xs).mem j).joins.isSome)
    (h' : ((after true z xs).mem j).last ≠ some .reveal ∨ ((after true z xs).mem j).values.isSome) :
    (runOf w.plan ((after true z xs).mem j)).2 j = some (w.keyOf (nameOf w.plan ((after true z xs).mem j)) j) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [after_cons] at h h' ⊢
    have hg := (inv_after (z := z) (xs := xs) hw).good j
    rcases mem_step (z := z) (σ := after true z xs) (x := x) (inv_after hw).shift.2 j with e | ⟨y, m, o, rfl, ho, e⟩
        <;> rw [e] at h h' ⊢
    · exact ih h h'
    obtain ⟨sn, tw, en⟩ := split_noted w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
    rcases round_cases (out_cases (inv_after hw).shift ho).2.2.2 with ⟨-, rfl, -⟩ |
      ⟨-, ⟨hl, -, rfl⟩ | ⟨t, -, -, rfl | ⟨s, -, -, rfl⟩⟩⟩ | ⟨n, s, b, ps, sl, hm, rfl, -⟩
    · cases h
    · obtain ⟨J, a, b, ec, hJ⟩ := split_catchUp w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
      rw [ec] at h' ⊢
      have hv : ((after true z xs).mem j).values.isSome := h'.resolve_left (not_not.2 hl)
      rw [hJ (hg.spread hv).2]
      exact ih (hg.spread hv).2 (.inr hv)
    · rw [en] at h h' ⊢; exact ih h h'
    · rw [en] at h h' ⊢; exact ih h h'
    rw [en] at hm
    have nr := hm.not_reveal
    cases hm
    case deal hl _ hk hn =>
      subst hn
      exact hk
    all_goals exact ih h (.inl nr)
theorem own_key (hw : w.Ok N B η) {j : F} (h : ((after true z xs).mem j).values.isSome) :
    (runOf w.plan ((after true z xs).mem j)).2 j = some (w.keyOf (nameOf w.plan ((after true z xs).mem j)) j) :=
  own_key' hw (((inv_after hw).good j).spread h).2 (.inr h)

/-- A member with values has posted its true dealing. -/
theorem own_logged (hw : w.Ok N B η) {j : F} (h : ((after true z xs).mem j).values.isSome) :
    (j, Ctx.run (runOf w.plan ((after true z xs).mem j)), Body.deal (tdeal z (runOf w.plan ((after true z xs).mem j)) j
      (w.seed (nameOf w.plan ((after true z xs).mem j)) j))) ∈ (after true z xs).log := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    have hg' := (inv_after (z := z) (xs := x :: xs) hw).good j
    by_cases c : ((after true z (x :: xs)).mem j).rank ≤ 10
    · exact hg'.logged (hg'.spread h).2 (by have := (hg'.spread h).1; omega) c
    have hl := (le_step (z := z) (σ := after true z xs) true x).log
    rw [after_cons] at h c ⊢
    have hg := (inv_after (z := z) (xs := xs) hw).good j
    rcases mem_step (z := z) (σ := after true z xs) (x := x) (inv_after hw).shift.2 j with e | ⟨y, m, o, rfl, ho, e⟩
        <;> rw [e] at h c ⊢
    · exact hl (ih h)
    obtain ⟨sn, tw, en⟩ := split_noted w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
    rcases round_cases (out_cases (inv_after hw).shift ho).2.2.2 with ⟨-, rfl, -⟩ |
      ⟨-, ⟨-, -, rfl⟩ | ⟨t, -, -, rfl | ⟨s, -, -, rfl⟩⟩⟩ | ⟨n, s, b, ps, sl, hm, rfl, -⟩
    · cases h
    · obtain ⟨J, a, b, ec, hJ⟩ := split_catchUp w.plan ((after true z xs).mem j) (filtered (after true z xs) y)
      rw [ec] at h ⊢
      rw [hJ (hg.spread h).2]
      exact hl (ih h)
    · rw [en] at h ⊢; exact hl (ih h)
    · rw [en] at h ⊢; exact hl (ih h)
    rw [en] at hm
    cases hm
    case reveal => exact hl (ih h)
    all_goals exact absurd (by simp [Member.rank, Step.rank]) c

theorem RunOk.many (hw : w.Ok N B η) {r : w.τ.Run} (h : RunOk σ r) : 2 * f < #(w.act r.1) := by
  have := le_card_sdiff r.1.2 w.base.committee
  have := hw.sizes.1
  have := h.2.1
  unfold act
  omega
theorem Good.sharesC {j i : F} {m : Member F w.τ} (h : Good z σ j m) (hv : m.values.isSome) (hi : i ∈ active w.plan m) :
    ∃ d y, m.held i = some d ∧ acc z (runOf w.plan m) i j d = some y ∧ sharesC z (countedOf w.plan m) j i = some y := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hv
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ((h.values a ha).2.2 i hi)
  obtain ⟨d, h1, h2⟩ := h.shares i y hy
  refine ⟨d, y, h1, h2, ?_⟩
  change ((m.held i).map _).bind _ = _
  rw [h1]
  exact h2

/-- The points that the members of J hold of one dealer, at one place in use. -/
theorem dealer_fit (hw : w.Ok N B η) (hn : ∀ e, WasRead z xs e → weighAt z e ∉ bad z e) {c : w.τ.Counted} {J : Finset F}
    (hJ : ∀ j ∈ J, ((after true z xs).mem j).values.isSome ∧ countedOf w.plan ((after true z xs).mem j) = c)
    {i : F} (hi : i ∈ w.act c.1.1) (κ : Bool) {pl : I} (hp : w.Used (w.act c.1.1) κ pl) :
    ∃ W, Low (degree w.τ κ) W ∧ (κ → W 0 = 0) ∧ ∀ j ∈ J, W j = ((sharesC z c j i).map (· κ pl)).getD 0 := by
  have hI := inv_after (z := z) (xs := xs) hw
  rcases J.eq_empty_or_nonempty with rfl | ⟨j0, h0⟩
  · exact ⟨_, low_const 0, fun _ => rfl, by simp⟩
  have hr : ∀ j ∈ J, runOf w.plan ((after true z xs).mem j) = c.1 := fun j hj => congrArg Prod.fst (hJ j hj).2
  have hA : ∀ j ∈ J, active w.plan ((after true z xs).mem j) = w.act c.1.1 := fun j hj => by rw [← hr j hj]; rfl
  have hj : ∀ j ∈ J, j ∈ w.act c.1.1 ∧ RunOk (after true z xs) c.1 := fun j hj => by
    have := (hI.good j).joins ((hI.good j).spread (hJ j hj).1).2
    rw [hr j hj, hA j hj] at this
    exact this.symm
  have hm := (hj j0 h0).2.many hw
  obtain ⟨d, -, hd, -⟩ := (hI.good j0).sharesC (hJ j0 h0).1 ((hA j0 h0).symm ▸ hi)
  have hh : ∀ j ∈ J, ((after true z xs).mem j).held i = some d ∧ ∃ y, acc z c.1 i j d = some y ∧
      sharesC z c j i = some y := fun j hj => by
    obtain ⟨d', y, h1, h2, h3⟩ := (hI.good j).sharesC (hJ j hj).1 ((hA j hj).symm ▸ hi)
    have e := congrFun (congrArg Prod.snd ((hJ j hj).2.trans (hJ j0 h0).2.symm)) i
    change Option.map _ _ = Option.map _ _ at e
    rw [h1, hd] at e
    obtain rfl : d' = d := congrArg (·.2.2) (Option.some.inj e)
    rw [hr j hj] at h2
    rw [(hJ j hj).2] at h3
    exact ⟨h1, y, h2, h3⟩
  have hz : ∀ j ∈ J, j ≠ 0 := fun j h e => zero_not_act hw _ (e ▸ (hj j h).1)
  by_cases hiJ : i ∈ J
  · obtain rfl : d = tdeal z c.1 i (w.seed c.1.1 i) := hr i hiJ ▸ ((hI.good i).held i d (hh i hiJ).1).2.2 rfl
    refine ⟨_, (low_sharing (z := z) hw hi hm (w.seed c.1.1 i) κ).apply pl, fun e => by subst e; simp [tshare_zero],
      fun j h => ?_⟩
    obtain ⟨-, y, h1, h2⟩ := hh j h
    rw [h2, Option.map_some, Option.getD_some]
    unfold acc at h1
    split_ifs at h1 with e
    · cases h1
      rw [e]
    · obtain ⟨a1, a2, -⟩ := checked_eq (hz j h) h1 κ
      have hk := own_key hw (hJ j h).1
      change (runOf w.plan _).2 j = some (w.keyOf (runOf w.plan _).1 j) at hk
      rw [hr j h] at hk
      have hl := own_logged hw (hJ i hiJ).1
      have ho := hI.opens i _ _ hl j (by rw [hr i hiJ]; exact hk)
      rw [hr i hiJ] at ho
      replace ho := ho.resolve_right fun b => by have := b.2 (hr j h); rw [(hh j h).1] at this; cases this
      rw [a2, pt_true hw rfl (hz j h) hk ho a1]
  have hc := fun j (h : j ∈ J) => (hh j h).2.imp fun y hy =>
    And.intro (checked_eq (hz j h) ((if_neg fun e : i = j => hiJ (e ▸ h)).symm.trans hy.1) κ) hy.2
  by_contra hno
  refine hn (c.1, κ, i, d.1) (hr j0 h0 ▸ held_read hw κ hd) ?_
  have h00 : pt z (c.1, κ, i, d.1) 0 = 0 := if_pos rfl
  obtain ⟨S, hS, hcard, hoff⟩ := exists_loose (d := degree w.τ κ) (S := (if κ then {0} else ∅) ∪ J)
    (y := fun j => (pt z (c.1, κ, i, d.1) j).1 pl) fun ⟨W, hW, e⟩ => hno ⟨W, hW,
      fun a => by rw [e 0 (by simp [a]), h00]; rfl, fun j h => by
        obtain ⟨y, h1, h2⟩ := hc j h
        rw [e j (mem_union_right _ h), h2, Option.map_some, Option.getD_some, h1.2.1]⟩
  unfold bad
  rw [if_pos ⟨hi, hm⟩]
  refine mem_biUnion.2 ⟨S, mem_powersetCard.2 ⟨hS.trans (union_subset_union Subset.rfl fun j h => ?_), hcard⟩,
    mem_filter.2 ⟨mem_univ _, ⟨pl, hp, hoff⟩, _, low_through (card_nodes hw hi hm κ)
      fun x => if κ ∧ x = 0 then 0 else d.2 κ x, fun j h => ?_⟩⟩
  · obtain ⟨y, h1, -⟩ := hc j h
    exact mem_filter.2 ⟨mem_erase.2 ⟨fun e : j = i => hiJ (e ▸ h), (hj j h).1⟩, h1.1⟩
  · rcases mem_union.1 (hS h) with h | h
    · cases κ
      · simp at h
      · obtain rfl : j = 0 := by simpa using h
        rw [Uq.through_node (show (0 : F) ∈ nodes w.plan (w.frameR c.1) true i from mem_insert_self _ _), h00]
        simp
    · obtain ⟨y, h1, -⟩ := hc j h
      exact h1.2.2

theorem fit_of (hw : w.Ok N B η) (hn : ∀ e, WasRead z xs e → weighAt z e ∉ bad z e) : Fit z (after true z xs) := by
  intro c J hJ
  have key : ∀ κ (pl : I × ℕ), w.Used (w.act c.1.1) κ pl.1 → ∃ W, Low (degree w.τ κ) W ∧ (κ → W 0 = 0) ∧
      ∀ j ∈ J, extract (w.act c.1.1) (sharesC z c j) κ pl = W j := fun κ pl hp => by
    choose! W h1 h2 h3 using fun i hi => dealer_fit hw hn hJ (i := i) hi κ hp
    exact ⟨fun x => ∑ i ∈ w.act c.1.1, i ^ pl.2 * W i x, Uq.Poly.sum _ fun i hi => (h1 i hi).poly.smul _,
      fun a => sum_eq_zero fun i hi => by rw [h2 i hi a, mul_zero],
      fun j hj => sum_congr rfl fun i hi => by rw [h3 i hi j hj]⟩
  choose W h1 _ h3 using fun v => key false (w.base.place (w.act c.1.1) v) ⟨v, rfl⟩
  choose Z h4 h5 h6 using fun s => key true (w.base.mask (w.act c.1.1) s) ⟨s, rfl⟩
  exact ⟨⟨fun x v => W v x, low_pi h1, fun j hj => funext fun v => h3 v j hj⟩,
    fun x s => Z s x, low_pi h4, funext fun s => h5 s rfl, fun j hj s _ => h6 s j hj⟩
end Seed.Phase.Game
