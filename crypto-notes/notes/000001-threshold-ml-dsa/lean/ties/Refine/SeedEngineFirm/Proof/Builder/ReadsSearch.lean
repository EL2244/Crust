import Refine.SeedEngineFirm.Proof.Builder.ReadsOwners
/-! # What a search asks of a batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Local
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word set vec snoc most card need told bare one addShown word_val word_eq vec_eq vec_val snoc_val most_append most_le le_most)
open Build.Code (eq_ok of_eq unc idx sidx push_eq last_eq need_eq need_true need_congr ext' ext'')
open Plans (each_loop last_mem ite_spec word_max vec_max)
variable {P : Plan}

theorem isSum_eq (a : Kind) : Kind.Insts.CoreCmpPartialEqKind.eq a .Sum = ok (decide (a = .Sum)) := by
  cases a <;> simp [Kind.Insts.CoreCmpPartialEqKind.eq, read_discriminant, Kind.read_discriminant]
theorem within_bits {U V : ℕ} : U &&& V = U ↔ ∀ j, U.testBit j → V.testBit j :=
  ⟨fun h j e => by rw [← h, Nat.testBit_and, Bool.and_eq_true] at e; exact e.2, fun h => Nat.eq_of_testBit_eq fun j => by
    rw [Nat.testBit_and]; cases e : U.testBit j; exacts [rfl, h j e]⟩
theorem get_set {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (x : α) (j : ℕ) : (l.set i x)[j]! = if i = j then x else l[j]! := by
  split
  · subst j; rw [getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · simp [‹¬ _›]
theorem shift_one (j : Usize) (hj : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ x => ∀ i, x.val.testBit i ↔ i = j.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, U32.size, U32.numBits, Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by exact hj))]
  simp [Nat.testBit_two_pow, eq_comm]
theorem owners_spec (h : ∀ x ∈ P.numbers.val, x.owner.val < 32 ∧ ∀ k a, x.factors = .Direct k a → k.val < P.ties.val.length) (o : alloc.vec.Vec U32)
    (ho : o.val = List.replicate P.ties.val.length 0#u32) : firm.Plan.owned_loop0 ⟨0#usize, P.numbers.len⟩ P.numbers o
      ⦃ x => x.val.length = P.ties.val.length ∧ ∀ t < P.ties.val.length, ∀ j, x.val[t]!.val.testBit j ↔ OwnsTie P t j ⦄ := by
  unfold firm.Plan.owned_loop0
  refine each_loop P.numbers.val _ (fun k (x : alloc.vec.Vec U32) => x.val.length = P.ties.val.length ∧ ∀ t < P.ties.val.length, ∀ j,
    x.val[t]!.val.testBit j ↔ ∃ y ∈ k, y.owner.val = j ∧ ∃ u a, y.factors = .Direct u a ∧ u.val = t) _ _ _ (by simp)
    ⟨by simp [ho], fun t ht j => by simp [ho, ht]⟩ (fun i it it' s k x hi hx _ sub e ⟨h1, h2⟩ => ?_) fun it it' s e hs => ?_
  · obtain ⟨a, b⟩ := h x (last_mem sub)
    simp only [firm.Plan.owned_loop0.body, e, bind_tc_ok, unc, idx _ _ hi, hx, List.mem_append, List.mem_singleton, or_and_right, exists_or,
      exists_eq_left]
    cases q : x.factors with
    | Given _ => exact (spec_ok _).2 ⟨_, rfl, h1, by simpa using h2⟩
    | Direct u z =>
      have lt := b u z q
      refine spec_bind (shift_one _ a) fun y hy => ?_
      simp only [Build.Code.idxMut s u (by omega), bind_tc_ok, unc, lift]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [vec_max (by simp)]
      refine ⟨by simpa using h1, fun t ht j => ?_⟩
      rw [get_set (by omega), ← h2 t ht]
      split
      · subst t; rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hy]; simp [@eq_comm _ j]
      · simp [‹¬ _›]
  · simp only [firm.Plan.owned_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem sum_places : firm.Plan.owned_loop1 ⟨0#usize, P.steps.len⟩ P.steps 0#usize ⦃ x => x.val = (P.steps.val.filter (·.kind = .Sum)).length ⦄ := by
  have := P.steps.property
  unfold firm.Plan.owned_loop1
  refine each_loop P.steps.val _ (fun k (x : Usize) => x.val = (k.filter (·.kind = .Sum)).length) _ _ _ (by simp) rfl
    (fun i it it' s k x hi hx hk _ e hs => ?_) fun it it' s e hs => ?_
  · have := List.length_filter_le (fun s : Step => s.kind = .Sum) k
    have b := Bool.toNat_le (decide (x.kind = .Sum))
    rw [← UScalar.cast_fromBool_val_eq .Usize] at b
    simp only [firm.Plan.owned_loop1.body, e, bind_tc_ok, unc, idx _ _ hi, hx, isSum_eq, lift]
    step as ⟨y, hy⟩
    refine ⟨_, rfl, ?_⟩
    rw [hy, hs, List.filter_append, List.length_append, UScalar.cast_fromBool_val_eq]
    by_cases q : x.kind = .Sum <;> simp [q]
  · simp only [firm.Plan.owned_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem sums_loop (l : Slice Summed) (o : alloc.vec.Vec U32) (h : ∀ a ∈ l.val, a.tie.val < o.val.length ∧ a.place.val < P.steps.val.length)
    (hn : (l.val.map (·.tie)).Nodup) : firm.Plan.owned_loop2 ⟨0#usize, l.len⟩ P.steps l true o ⦃ g x => x.val.length = o.val.length ∧
      (∀ t, x.val[t]! = if ∃ a ∈ l.val, a.tie.val = t then 1#u32 else o.val[t]!) ∧
      (g = true ↔ (∀ a ∈ l.val, ∀ j, o.val[a.tie.val]!.val.testBit j → Sends (step P a.place.val) j) ∧ (l.val.map (·.place)).Nodup) ⦄ := by
  unfold firm.Plan.owned_loop2
  refine each_loop l.val _ (fun k (x : Bool × alloc.vec.Vec U32) => x.2.val.length = o.val.length ∧
    (∀ t, x.2.val[t]! = if ∃ a ∈ k, a.tie.val = t then 1#u32 else o.val[t]!) ∧
    (x.1 = true ↔ (∀ a ∈ k, ∀ j, o.val[a.tie.val]!.val.testBit j → Sends (step P a.place.val) j) ∧ (k.map (·.place)).Nodup)) _ _ _ (by simp)
    ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨g, s⟩ k x hi hx hk sub e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨a, b⟩ := h x (last_mem sub)
    have new : s.val[x.tie.val]! = o.val[x.tie.val]! := by
      rw [h2, if_neg]
      rintro ⟨y, hy, q⟩
      have := (sub.sublist.map (·.tie)).nodup hn
      rw [List.map_append, List.nodup_append] at this
      exact this.2.2 _ (List.mem_map_of_mem hy) _ (by simp) (UScalar.eq_of_val_eq q)
    have inner (g : Bool) : firm.Plan.owned_loop2_loop0 ⟨0#usize, i⟩ l g i = ok (g && decide (∀ y ∈ k, y.place ≠ x.place)) := by
      unfold firm.Plan.owned_loop2_loop0
      rw [all_eq _ (fun j => l.val[j]!.place ≠ x.place) _ _ (fun j it it' b hj e => by
        simp only [firm.Plan.owned_loop2_loop0.body, e, bind_tc_ok, unc, sidx l j (by omega), sidx _ _ hi, hx,
          ne_of_eq Place.Insts.CoreCmpPartialEqPlace (a := l.val[j.val]!.place) (b := x.place) (c := decide (l.val[j.val]!.place = x.place))
            (by simp [Place.Insts.CoreCmpPartialEqPlace.eq]), decide_not])
        fun it it' x e => by simp only [firm.Plan.owned_loop2_loop0.body, e, bind_tc_ok, unc]]
      refine congrArg (fun b => ok (g && b)) (decide_eq_decide.2 ?_)
      rw [← forall_at, hk]
      exact forall₂_congr fun j hj => by rw [Build.getElem!_prefix ((List.prefix_append ..).trans sub) (by omega)]
    simp only [firm.Plan.owned_loop2.body, e, bind_tc_ok, unc, sidx _ _ hi, hx, idx s x.tie (by omega), idx _ _ b, lift, inner, new,
      Build.Code.idxMut s x.tie (by omega), ← step.eq_1]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only
    rw [vec_max (by simp)]
    refine ⟨by simpa using h1, fun t => ?_, ?_⟩
    · rw [get_set (by omega), h2]
      simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      by_cases q : x.tie.val = t <;> simp only [q, if_true, if_false, or_true, or_false]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h3, inside_iff, within_bits, List.forall_mem_append, List.forall_mem_singleton, List.map_append,
        List.nodup_append, List.map_singleton, List.nodup_singleton, List.forall_mem_map, Sends]
      tauto
  · rintro it it' ⟨g, s⟩ e hs
    simp only [firm.Plan.owned_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem owned_eq (l : Slice Summed) (hl : l.val = summed P)
    (h1 : ∀ x ∈ P.numbers.val, x.owner.val < 32 ∧ ∀ k a, x.factors = .Direct k a → k.val < P.ties.val.length)
    (h2 : ∀ a ∈ summed P, a.tie.val < P.ties.val.length ∧ a.place.val < P.steps.val.length) (h3 : ((summed P).map (·.tie)).Nodup) :
    firm.Plan.owned P l = ok (decide ((∀ i < P.ties.val.length, (∃ a ∈ summed P, a.tie.val = i) ∨ ∃! j, OwnsTie P i j) ∧
      (∀ a ∈ summed P, ∀ j, OwnsTie P a.tie.val j → Sends (step P a.place.val) j) ∧ ((summed P).map (·.place)).Nodup ∧
      (P.steps.val.filter (·.kind = .Sum)).length = (summed P).length)) := by
  rw [← hl] at *
  refine decide_ok ?_
  unfold firm.Plan.owned firm.Plan.owned_loop3
  refine spec_bind (fromElem_spec _ _ rfl _) fun o ho => spec_bind (owners_spec h1 o (by simpa using ho)) fun o ⟨a1, a2⟩ => ?_
  refine spec_bind sum_places fun n hn => spec_bind (sums_loop l o (a1 ▸ h2) h3) ?_
  rintro ⟨g, x⟩ ⟨b1, b2, b3⟩
  simp only [unc]
  rw [all_eq _ (fun t => ∃! j, x.val[t]!.val.testBit j) _ _ (fun j it it' b hj e => by
    simp only [firm.Plan.owned_loop3.body, e, bind_tc_ok, unc, idx x j (by simpa using hj), Build.Code.count_eq, one_iff])
    fun it it' x e => by simp only [firm.Plan.owned_loop3.body, e, bind_tc_ok, unc], bind_tc_ok, spec_ok]
  simp only [Bool.and_eq_true, decide_eq_true_eq, b3, UScalar.eq_equiv, hn, alloc.vec.Vec.len_val, alloc.vec.Vec.length, b1, a1, Slice.len_val, Slice.length]
  have e1 : (∀ t < P.ties.val.length, ∃! j, x.val[t]!.val.testBit j) ↔
      ∀ i < P.ties.val.length, (∃ a ∈ l.val, a.tie.val = i) ∨ ∃! j, OwnsTie P i j := forall₂_congr fun t ht => by
    rw [b2]
    split <;> rename_i q
    · exact iff_of_true ((one_iff _).1 (by decide)) (.inl q)
    · simp only [q, false_or, a2 t ht]
  have e2 : (∀ a ∈ l.val, ∀ j, o.val[a.tie.val]!.val.testBit j → Sends (step P a.place.val) j) ↔
      ∀ a ∈ l.val, ∀ j, OwnsTie P a.tie.val j → Sends (step P a.place.val) j := forall₂_congr fun a ha => by simp only [a2 _ (h2 a ha).1]
  rw [e1, e2]
  tauto
theorem takes_eq (w : ℕ) (h : ((node P w).ring ≠ .Six ∧ (node P w).ring ≠ .Large6) ∧ ∀ a, (node P w).op = .Low a → a.val < P.nodes.val.length) :
    firm.searchable P.nodes.deref (node P w) (word (firmBits P)) = ok (decide (Takes P w)) := by
  refine decide_ok ?_
  unfold firm.searchable Takes
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ a, (node P w).op = .Low a → ∃ G i, (node P a.val).op = .Drawn G i) ?_ fun b hb => ?_
  · unfold firm.low_of_drawn
    split <;> rename_i e <;> try simp [e]; done
    rw [sidx _ _ (by simpa using h.2 _ e), bind_tc_ok, deref_val, ← node]
    split <;> simp [*]
  rw [whole_eq h.1, bind_tc_ok]
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (node P w).op = .Given) (by cases (node P w).op <;> simp) fun g hg => ?_
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ n, (node P w).ring = .Z n → firmBits P = 22 ∧ ((node P w).op = .Given → n.val = 22)) ?_
    fun d hd => (spec_ok _).2 ?_
  · cases (node P w).ring <;> simp only [spec_ok, reduceCtorEq, false_imp_iff, implies_true, Ring.Z.injEq, forall_eq', ← hg]
    cases g <;> simp [UScalar.eq_equiv, Plans.firmBits_val]
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hb, hg, hd, UScalar.eq_equiv, show (0#u32).val = 0 from rfl]
    tauto
theorem searchable_eq (h1 : ∀ x ∈ P.numbers.val, x.owner.val < 32 ∧ ∀ k a, x.factors = .Direct k a → k.val < P.ties.val.length)
    (h2 : ∀ a ∈ summed P, a.tie.val < P.ties.val.length ∧ a.place.val < P.steps.val.length) (h3 : ((summed P).map (·.tie)).Nodup)
    (h4 : P.own_wires.val ≤ P.nodes.val.length) (h5 : ∀ w < P.own_wires.val, ((node P w).ring ≠ .Six ∧ (node P w).ring ≠ .Large6) ∧
      ∀ a, (node P w).op = .Low a → a.val < P.nodes.val.length) :
    firm.Plan.searchable P = ok (decide (P.factors.val = [] ∧ (∀ L ∈ P.lines.val, L.form.star = none) ∧
      (∀ w < P.own_wires.val, Takes P w) ∧ (∀ i < P.ties.val.length, (∃ a ∈ summed P, a.tie.val = i) ∨ ∃! j, OwnsTie P i j) ∧
      (∀ a ∈ summed P, ∀ j, OwnsTie P a.tie.val j → Sends (step P a.place.val) j) ∧ ((summed P).map (·.place)).Nodup ∧
      (P.steps.val.filter (·.kind = .Sum)).length = (summed P).length)) := by
  obtain ⟨l, e, hl⟩ := spec_imp_exists (Plans.sums_spec P)
  unfold firm.Plan.searchable firm.Plan.searchable_loop0 firm.Plan.searchable_loop1
  simp only [empty_eq, e, owned_eq l hl h1 h2 h3, Plans.firm_bits_eq, bind_tc_ok]
  rw [all_eq _ (fun i => P.lines.val[i]!.form.star = none) _ _ (fun j it it' b hj e => by
    simp only [firm.Plan.searchable_loop0.body, e, bind_tc_ok, unc, idx P.lines j (by simpa using hj)]
    cases P.lines.val[j.val]!.form.star <;> simp) fun it it' x e => by simp only [firm.Plan.searchable_loop0.body, e, bind_tc_ok, unc], bind_tc_ok,
    all_eq _ (Takes P) _ _ (fun j it it' b hj e => by
      simp only [firm.Plan.searchable_loop1.body, e, bind_tc_ok, unc, idx P.nodes j (by omega), ← node.eq_1, takes_eq _ (h5 _ hj)])
      fun it it' x e => by simp only [firm.Plan.searchable_loop1.body, e, bind_tc_ok, unc]]
  refine congrArg ok (Bool.eq_iff_iff.2 ?_)
  simp only [Bool.and_eq_true, decide_eq_true_eq, alloc.vec.Vec.len_val, alloc.vec.Vec.length, forall_at (p := fun L : Line => L.form.star = none)]
  tauto

end Refine.SeedEngineFirm.Builder.Local
