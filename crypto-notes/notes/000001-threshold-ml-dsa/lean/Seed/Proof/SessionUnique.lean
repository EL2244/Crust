import Seed.Proof.SessionUniqueCoin
/-! # Uniqueness: a false fit -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Session.Frame
open Classical Finset Common Seed.Uq
open scoped ENNReal
variable {F S U V P : Type} [Field F] {p : Setup F S U V P} {Pr K G Col : Type} {A : Kinds} {k : ℕ} {Y α : Type}
  {w : Frame p Pr A K G Col k} [Fintype Pr] [Fintype F] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] {N B : ℕ} {ε η : ℝ}
  {rule : w.Rule} {z : w.Draws Y} {σ σ' : w.State} {r : w.τ.Run} {D : w.Record} {xs ys : List w.Call}

variable (z σ) in
/-- The keys that can fit falsely when π sets its run's record: those of the calls T, and the true key at each place. -/
def cands (π : Pr) (T : Finset (w.τ.Run × V × F × F × K)) : Finset (V × F × F × K) :=
  {a ∈ T | a.1 = σ.run π}.image (·.2) ∪ (univ ×ˢ (p.committee (w.attempt π)).biUnion fun j =>
    (placesOf (σ.run π) (recordOf σ π) j).image (j, ·)).image
      fun y : V × F × F => (y.1, y.2.1, y.2.2, trueKey z (σ.run π) y.1 y.2.1 y.2.2)
theorem card_cands (hw : w.Ok N B ε η) (π : Pr) (T : Finset (w.τ.Run × V × F × F × K)) :
    #(cands z σ π T) ≤ #{a ∈ T | a.1 = σ.run π} + Fintype.card V * N ^ 2 := by
  have hN := (hw.setup.2.1 (w.attempt π)).2.1
  refine (card_union_le _ _).trans (add_le_add card_image_le (card_image_le.trans ?_))
  rw [card_product, card_univ, sq]
  refine Nat.mul_le_mul_left _ ((card_biUnion_le_card_mul _ _ N fun j hj => card_image_le.trans ?_).trans
    (Nat.mul_le_mul_right _ hN))
  unfold placesOf
  split_ifs
  · exact (card_pos.2 ⟨j, hj⟩).trans_le hN
  · exact (card_le_card (filter_subset _ _)).trans hN

variable (rule) in
/-- A false fit shows at the round that sets the record, or at a later first call on a key that is not the true one. -/
def Hit (z : w.Draws Y) (ys : List w.Call) : w.Call → Prop
  | .round π i => Ready rule z ys π i ∧ ∃ c ∈ cands z (after rule z ys) π (padCalls ys),
      Falsely z (after rule z ys) ((after rule z ys).run π) (recordOf (after rule z ys) π) c.1 c.2.1 c.2.2.1 c.2.2.2
  | .hashPad r v j h κ => (r, v, j, h, κ) ∉ padCalls ys ∧ κ ≠ trueKey z r v j h ∧
      ∃ D, (after rule z ys).record r = some D ∧ Falsely z (after rule z ys) r D v j h κ
  | _ => False

theorem hit_of_other (hw : w.Ok N B ε η) (hf : Fit (after rule z xs)) (h : OtherValue z (after rule z xs)) :
    ∃ x ys, x :: ys <:+ xs ∧ Hit rule z ys x := by
  obtain ⟨r, D, zs, v, j, l, κ, a1, a2, a3, a4, a5, a6, a7⟩ := falsely_of_other hw hf h
  obtain ⟨x, ys, b1, b2, b3⟩ := first_record a2
  obtain ⟨π, i, rfl, rfl, c1, c2, rfl⟩ := sets_record hw b2 b3
  have s1 := (List.suffix_cons _ _).trans b1
  have s2 := s1.trans a1
  have hr : Ready rule z ys π i := ⟨c1, c2, b2,
    (card_le_card (exposedIn_mono (le_after s1).exposed)).trans a3, hf.of_le (inv_after hw) (le_after s2)⟩
  have hs := hr.settled hw
  by_cases e : ((after rule z ys).run π, v, j, l, κ) ∈ padCalls ys ∨ κ = trueKey z ((after rule z ys).run π) v j l
  · refine ⟨_, ys, b1.trans a1, hr, (v, j, l, κ), ?_, a7.congr (truth_stable (inv_after hw) (le_after s2) hf hs)⟩
    rcases e with e | e
    · exact mem_union_left _ (mem_image.2 ⟨_, mem_filter.2 ⟨e, rfl⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(v, j, l), mem_product.2 ⟨mem_univ _,
        mem_biUnion.2 ⟨j, a4, mem_image.2 ⟨l, a5, rfl⟩⟩⟩, by rw [e]⟩)
  · rw [book_after] at a6
    obtain ⟨us, d1, d2⟩ := first_call (mem_padCalls.1 (asked_subset a6))
    have s3 : .round π i :: ys <:+ us := by
      rcases List.suffix_or_suffix_of_suffix d1 (b1.trans a1) with d | d
      · rcases List.suffix_cons_iff.1 d with d | d
        · cases d
        · exact absurd (.inl (mem_padCalls.2 (d.subset List.mem_cons_self))) e
      · exact (List.suffix_cons_iff.1 d).resolve_left fun d => by cases d
    refine ⟨_, us, d1, fun a => d2 (mem_padCalls.1 a), fun a => e (.inr a), _, (le_after s3).record _ _ b3,
      a7.congr (truth_stable (inv_after hw) (le_after ((List.suffix_cons _ _).trans d1)) hf
        (hs.mono (inv_after hw) (le_after ((List.suffix_cons _ _).trans s3))))⟩

/-- A first call on a key that no honest process reads meets a uniform mask. -/
theorem late_le (hw : w.Ok N B ε η) (real : Bool) (v : V) (j h : F) (κ : K) (A : Finset (w.Draws Y))
    (hA : Tree.Whole (rep rule real) xs A) : (#{z ∈ A | Hit rule z xs (.hashPad r v j h κ)} : ℝ≥0∞) ≤
      ENNReal.ofReal ε * #{z ∈ A | ¬ (after rule z xs).record r = none} := by
  rcases (A.filter fun z => Hit rule z xs (.hashPad r v j h κ)).eq_empty_or_nonempty with e | ⟨z₀, hz₀⟩
  · simp [e]
  obtain ⟨hx, -, D₀, -, hD₀⟩ := (mem_filter.1 hz₀).2
  have h1 := one_le_of_universal (hw.setup.2.2 v) hD₀.2
  set A' := A.filter fun z => κ ≠ trueKey z r v j h ∧ ¬ (after rule z xs).record r = none with hA'
  let B (z : w.Draws Y) : Finset p.Tag := (((after rule z xs).record r).map fun D =>
    (target (after rule z xs) r D v j h).2 - p.mac v (trueTable (after rule z xs) r D).coin
      ((z.pad r v j h κ).1 - (target (after rule z xs) r D v j h).1)).toFinset
  have := Tree.card_meets_on (fun z : w.Draws Y => (z.pad r v j h κ).2) (setMask r v j h κ) A'
    (fun _ _ _ => by rw [setMask_pad]) (fun _ _ _ => setMask_back) (fun z hz b => by
      obtain ⟨a1, a2, a3⟩ := mem_filter.1 hz
      exact mem_filter.2 ⟨hA z a1 _ fun x ys hy => rep_setMask hw a2 real fun e =>
        hx (mem_padCalls.2 (hy.subset (e ▸ List.mem_cons_self))), a2, by rwa [after_setMask hw a2]⟩) B
    (fun z hz b => by simp only [B, after_setMask hw (mem_filter.1 hz).2.1, setMask_pad]) (fun _ => 1)
    fun z _ => by simp only [B]; cases (after rule z xs).record r <;> simp
  rw [sum_const, smul_eq_mul, mul_one] at this
  have h2 : #{z ∈ A | Hit rule z xs (.hashPad r v j h κ)} * Fintype.card p.Tag ≤
      1 * #{z ∈ A | ¬ (after rule z xs).record r = none} := by
    rw [one_mul]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun z hz => ?_)) (this.trans (card_le_card fun z hz => ?_))
    · obtain ⟨a1, -, a2, D, a3, a4⟩ := mem_filter.1 hz
      refine mem_filter'.2 ⟨mem_filter.2 ⟨a1, a2, by simp [a3]⟩, ?_⟩
      have := a4.1
      simp only [B, a3, Option.map_some, Option.toFinset_some, mem_singleton]
      rw [Prod.snd_sub, Prod.fst_sub] at this
      rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← this]
      abel
    · exact mem_filter.2 ⟨(mem_filter.1 hz).1, (mem_filter.1 hz).2.2⟩
  have h3 := le_of_mul_card (e := ENNReal.ofReal ε) Fintype.card_pos (by exact_mod_cast h2) 1 (by
    rw [Nat.cast_one, one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hw.setup.1, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal h1)
  rwa [Nat.cast_one, one_mul] at h3

/-- At the round that sets a record the coin is uniform, and each key spoils a share ε of its values at most. -/
theorem early_le (hw : w.Ok N B ε η) (real : Bool) (π : Pr) (i : Inbox p w.τ) (A : Finset (w.Draws Y))
    (hA : Tree.Whole (rep rule real) xs A) : (#{z ∈ A | Hit rule z xs (.round π i)} : ℝ≥0∞) ≤
      ∑ z ∈ A with Ready rule z xs π i,
        (#{a ∈ padCalls xs | a.1 = (after rule z xs).run π} + Fintype.card V * N ^ 2 : ℕ) * ENNReal.ofReal ε := by
  let B (z : w.Draws Y) : Finset p.Coin := (cands z (after rule z xs) π (padCalls xs)).biUnion fun c =>
    {g | Spoils c.1 (z.pad ((after rule z xs).run π) c.1 c.2.1 c.2.2.1 c.2.2.2 - target (after rule z xs)
      ((after rule z xs).run π) (recordOf (after rule z xs) π) c.1 c.2.1 c.2.2.1) g}
  set M := ⌊ε * Fintype.card p.Coin⌋₊
  have := Tree.card_meets_on (fun z : w.Draws Y => coinOf (after rule z xs) π)
    (fun z g => shiftZ z (shiftBy (after rule z xs) π (g - coinOf (after rule z xs) π)))
    {z ∈ A | Ready rule z xs π i}
    (fun z hz g => by rw [(mem_filter.1 hz).2.after_eq hw, (mem_filter.1 hz).2.coin_eq hw, add_sub_cancel])
    (fun z hz g => by
      have h := (mem_filter.1 hz).2
      rw [h.after_eq hw, h.coin_eq hw, shiftZ_shiftZ hw (h.shape hw _)]
      refine (congrArg _ (coinShift_add.trans ?_)).trans shiftZ_zero
      rw [add_sub_cancel, sub_add_sub_cancel, sub_self]
      exact coinShift_zero)
    (fun z hz g => mem_filter.2 ⟨hA z (mem_filter.1 hz).1 _ ((mem_filter.1 hz).2.rep_eq hw _ real),
      (mem_filter.1 hz).2.shifted hw _⟩) B
    (fun z hz g => by
      have h := (mem_filter.1 hz).2
      simp only [B, h.after_eq hw, pad_shiftBy]
      refine biUnion_congr rfl fun c _ => filter_congr fun g' _ => ?_
      exact iff_of_eq (congrArg (fun y => Spoils c.1 (z.pad _ c.1 c.2.1 c.2.2.1 c.2.2.2 - y) g') (h.target_eq hw _ ..)))
    (fun z => (#{a ∈ padCalls xs | a.1 = (after rule z xs).run π} + Fintype.card V * N ^ 2) * M) fun z _ => by
      refine (card_biUnion_le_card_mul _ _ M fun c _ => ?_).trans (Nat.mul_le_mul_right _ (card_cands hw π _))
      generalize z.pad _ c.1 c.2.1 c.2.2.1 c.2.2.2 - target _ _ _ c.1 c.2.1 c.2.2.1 = y
      by_cases hy : y.1 = 0
      · exact (card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ e => e.2 hy)).trans_le (Nat.zero_le _)
      · refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun g hg => ?_))
          (card_le_of_universal (hw.setup.2.2 c.1) hy (-y.2)))
        exact mem_filter'.2 ⟨mem_univ _, eq_neg_of_add_eq_zero_right (mem_filter.1 hg).2.1⟩
  have hM : (M : ℝ≥0∞) ≤ ENNReal.ofReal ε * Fintype.card p.Coin := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (Fintype.card p.Coin), ← ENNReal.ofReal_mul hw.setup.1]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (mul_nonneg hw.setup.1 (Nat.cast_nonneg _)))
  refine (ENNReal.mul_le_mul_iff_left (c := Fintype.card p.Coin) (by exact_mod_cast Fintype.card_ne_zero)
    (by simp)).1 ?_
  have h1 : #{z ∈ A | Hit rule z xs (.round π i)} ≤
      #{z ∈ {z ∈ A | Ready rule z xs π i} | coinOf (after rule z xs) π ∈ B z} := card_le_card fun z hz => by
    obtain ⟨a1, a2, c, a3, a4⟩ := mem_filter.1 hz
    exact mem_filter'.2 ⟨mem_filter.2 ⟨a1, a2⟩, mem_biUnion.2 ⟨c, a3, mem_filter'.2 ⟨mem_univ _, a4⟩⟩⟩
  have h2 := (Nat.mul_le_mul_right (Fintype.card p.Coin) h1).trans (le_of_eq_of_le (by congr) this)
  refine (by exact_mod_cast h2 : _ ≤ ∑ z ∈ A with Ready rule z xs π i,
    ((#{a ∈ padCalls xs | a.1 = (after rule z xs).run π} + Fintype.card V * N ^ 2 : ℕ) * M : ℝ≥0∞)).trans ?_
  rw [sum_mul]
  exact sum_le_sum fun z _ => by rw [mul_assoc]; gcongr

variable (rule N) in
/-- The keys that are still to be paid: calls in runs with no record, and true keys of records to come. -/
def pot (z : w.Draws Y) (xs : List w.Call) : ℕ := #{a ∈ padCalls xs | (after rule z xs).record a.1 = none} +
  Fintype.card V * N ^ 2 * #{π | ((after rule z xs).mem π).rank < 7}
theorem unset_of_le (h : σ.Le σ') (e : σ'.record r = none) : σ.record r = none := by
  cases a : σ.record r with
  | none => rfl
  | some D => rw [h.record _ _ a] at e; cases e
theorem behind_le (x : w.Call) :
    ({π | ((after rule z (x :: xs)).mem π).rank < 7} : Finset Pr) ⊆
      ({π | ((after rule z xs).mem π).rank < 7} : Finset Pr) :=
  fun π h => mem_filter.2 ⟨mem_univ _, ((le_step x).mem π).rank.trans_lt (mem_filter.1 h).2⟩
theorem pot_le {x : w.Call} (h : padCalls (x :: xs) = padCalls xs) : pot N rule z (x :: xs) ≤ pot N rule z xs := by
  refine add_le_add (card_le_card fun a ha => ?_) (Nat.mul_le_mul_left _ (card_le_card (behind_le x)))
  exact mem_filter.2 ⟨h ▸ (mem_filter.1 ha).1, unset_of_le (le_step x) (mem_filter.1 ha).2⟩
theorem pot_pad (v : V) (j h : F) (κ : K) : pot N rule z (.hashPad r v j h κ :: xs) ≤
    pot N rule z xs + if (after rule z xs).record r = none then 1 else 0 := by
  unfold pot
  rw [add_right_comm]
  refine add_le_add ?_ (Nat.mul_le_mul_left _ (card_le_card (behind_le _)))
  change #{a ∈ insert (r, v, j, h, κ) (padCalls xs) | (after rule z xs).record a.1 = none} ≤ _
  rw [filter_insert]
  split_ifs
  · exact card_insert_le _ _
  · exact le_rfl
theorem pot_ready (hw : w.Ok N B ε η) {π : Pr} {i : Inbox p w.τ} (h : Ready rule z xs π i) :
    pot N rule z (.round π i :: xs) + (#{a ∈ padCalls xs | a.1 = (after rule z xs).run π} + Fintype.card V * N ^ 2) ≤
      pot N rule z xs := by
  obtain ⟨⟨m, y⟩, ho⟩ := Option.isSome_iff_exists.1 h.goes
  have em : (after rule z (.round π i :: xs)).mem π = m := by simp [after_cons, step, ho]
  have hm : 7 ≤ m.rank := by have := (out_ext ho).2; rw [h.rank hw] at this; omega
  have hr := (inv_after hw : Inv z (after rule z (.round π i :: xs))).recorded π (em ▸ hm)
  rw [State.run, em, (out_ext ho).1.joins (by rw [h.rank hw]; omega)] at hr
  unfold pot
  rw [add_add_add_comm, ← Nat.mul_succ]
  refine add_le_add ?_ (Nat.mul_le_mul_left _ (card_lt_card ⟨behind_le _, fun a => ?_⟩))
  · rw [show padCalls (.round π i :: xs) = padCalls xs from rfl, ← card_union_of_disjoint
      (disjoint_filter.2 fun (a : w.τ.Run × V × F × F × K) _ (h1 : _ = none) (h2 : a.1 = _) => hr (by rwa [h2] at h1))]
    refine card_le_card (union_subset (fun a ha => ?_) fun a ha => ?_)
    · exact mem_filter.2 ⟨(mem_filter.1 ha).1,
        unset_of_le (le_after (List.suffix_cons (.round π i) xs)) (mem_filter.1 ha).2⟩
    · exact mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2 ▸ h.unset⟩
  · have := (mem_filter.1 (a (mem_filter.2 ⟨mem_univ π, by rw [h.rank hw]; omega⟩))).2
    rw [em] at this
    omega

theorem otherValue_le (hw : w.Ok N B ε η) (real : Bool) (𝒜 : w.Adversary Y α) (n : ℕ)
    (hn : 𝒜.Calls (· matches .hashPad ..) n) :
    (Tree.prob (rep rule real) 𝒜 fun _ z xs => Fit (after rule z xs) ∧ OtherValue z (after rule z xs)).toReal ≤
      (n + Fintype.card Pr * Fintype.card V * N ^ 2) * ε := by
  have key := Tree.hits_pot (rep rule real) (Hit rule) (fun z xs => pot N rule z xs * ENNReal.ofReal ε)
    (· matches .hashPad ..) (ENNReal.ofReal ε) ((Fintype.card Pr * Fintype.card V * N ^ 2 : ℕ) * ENNReal.ofReal ε)
    (fun z => by
      gcongr
      simp only [pot, padCalls, filter_empty, card_empty, zero_add]
      rw [mul_assoc (Fintype.card Pr), mul_comm (Fintype.card Pr)]
      exact Nat.mul_le_mul_left _ (card_le_univ (α := Pr) _))
    (fun xs x A hA => by
      have plain : (∀ z, ¬ Hit rule z xs x) → padCalls (x :: xs) = padCalls xs →
          (#{z ∈ A | Hit rule z xs x} : ℝ≥0∞) + ∑ z ∈ A, pot N rule z (x :: xs) * ENNReal.ofReal ε ≤
            ∑ z ∈ A, pot N rule z xs * ENNReal.ofReal ε := fun h1 h2 => by
        rw [filter_false_of_mem fun z _ => h1 z, card_empty, Nat.cast_zero, zero_add]
        exact sum_le_sum fun z _ => by gcongr; exact pot_le h2
      cases x
      case hashPad r v j h κ =>
        refine (add_le_add (late_le hw real v j h κ A hA) (sum_le_sum (g := fun z => pot N rule z xs *
          ENNReal.ofReal ε + if (after rule z xs).record r = none then ENNReal.ofReal ε else 0) fun z _ => ?_)).trans
          (le_of_eq ?_)
        · refine (mul_le_mul_left (Nat.cast_le.2 (pot_pad v j h κ)) _).trans (le_of_eq ?_)
          split_ifs <;> simp [add_mul]
        · rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul,
            ← card_filter_add_card_filter_not (s := A) fun z => (after rule z xs).record r = none]
          simp only [Bool.toNat_true, Nat.cast_one, Nat.cast_add]
          ring
      case round π i =>
        refine le_trans ?_ le_self_add
        refine (add_le_add (early_le hw real π i A hA) le_rfl).trans ?_
        rw [sum_filter, ← sum_add_distrib]
        refine sum_le_sum fun z _ => ?_
        split_ifs with h
        · rw [← add_mul, ← Nat.cast_add, add_comm]
          gcongr
          exact pot_ready hw h
        · rw [zero_add]
          gcongr
          exact pot_le rfl
      all_goals exact (plain (fun _ => id) rfl).trans le_self_add) 𝒜 n hn
  have := (Tree.prob_mono (rep rule real) 𝒜 (E := fun _ z xs => Fit (after rule z xs) ∧ OtherValue z (after rule z xs))
    fun _ z xs h => hit_of_other hw h.1 h.2).trans key
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hw.setup.1) (this.trans (le_of_eq ?_))
  rw [← add_mul, ← Nat.cast_add, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  ring
end Seed.Session.Frame
