import Refine.OwnKeys.Proof.Check
import Seed.OwnKeys.Proof.Read
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]
open Common (Bytes)

theorem fit {tb : table.Table} (hg : Good N tb) : Fit point (model N tb) := by
  have hN := hg.small
  refine ⟨fun i j h => ?_, fun j h => ?_, hg.pos⟩
  · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega

theorem lowest_all (t : ℕ) (A : Finset (Fin N)) (h : #A ≤ t) : lowest t A = A :=
  filter_true_of_mem fun j hj => lt_of_lt_of_le
    (card_lt_card ⟨filter_subset _ _, fun hs => lt_irrefl j (mem_filter.1 (hs hj)).2⟩) h
theorem card_lowest_min (t : ℕ) (A : Finset (Fin N)) : #(lowest t A) = min t #A := by
  rcases le_total t #A with h | h
  · rw [card_lowest t A h, min_eq_left h]
  · rw [lowest_all t A h, min_eq_right h]
theorem below_succ (A : Finset (Fin N)) (j : Fin N) :
    #{i ∈ A | i.val < j.val + 1} = #{i ∈ A | i.val < j.val} + if j ∈ A then 1 else 0 := by
  split_ifs with h
  · rw [← card_insert_of_notMem (a := j) (by simp)]
    congr 1; ext i
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with c | c
      exacts [.inr ⟨h1, c⟩, .inl (Fin.ext c)]
    · rintro (rfl | ⟨h1, h2⟩)
      exacts [⟨h, by omega⟩, ⟨h1, by omega⟩]
  · rw [add_zero]
    congr 1; ext i
    simp only [mem_filter, and_congr_right_iff]
    intro hi
    have : i.val ≠ j.val := fun e => h (Fin.ext e ▸ hi)
    omega

theorem rule_eq (r : table.Rule) :
    table.Rule.Insts.CoreCmpPartialEqRule.eq r .Late = ok (r matches .Late) := by
  cases r <;> simp [table.Rule.Insts.CoreCmpPartialEqRule.eq, read_discriminant, table.Rule.read_discriminant]

theorem keyed_spec (valid : Key → Bool) (hv : ∀ e, X.ext_valid_key e = ok (valid e)) (an : Slice (Option table.Entry))
    (cap : Usize) (hN : an.val.length = N) (A : Finset (Fin N)) (hA : ∀ j, j ∈ A ↔ ∃ e ∈ entries an.val j, valid e.1) :
    table.keyed an cap ⦃ e s => e.val.length = N ∧ s.val = min cap.val #A ∧
      ∀ j : Fin N, e.val[j.val]! = if j ∈ lowest cap.val A then an.val[j.val]! else none ⦄ := by
  unfold table.keyed table.keyed_loop
  have hmax : N ≤ Usize.max := hN ▸ an.property
  refine index_loop _ (fun n (x : alloc.vec.Vec (Option table.Entry) × Usize) => x.1.val.length = n ∧
    x.2.val = min cap.val #{i ∈ A | i.val < n} ∧ x.2.val ≤ n ∧
    ∀ j : Fin N, j.val < n → x.1.val[j.val]! = if j ∈ lowest cap.val A then an.val[j.val]! else none) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨v, s⟩ hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < N := by simpa [nums, hN] using hi
    dsimp only at h1 h2 h3 h4
    have hs := below_succ A ⟨i.val, hi⟩
    dsimp only at hs
    have hm : (⟨i.val, hi⟩ : Fin N) ∈ lowest cap.val A ↔ ⟨i.val, hi⟩ ∈ A ∧ #{j ∈ A | j.val < i.val} < cap.val := mem_filter
    have keep : (if s < cap then do
          let o1 ← Slice.index_usize an i
          table.valid o1
        else ok false) ⦃ b => b = true ↔ (⟨i.val, hi⟩ : Fin N) ∈ lowest cap.val A ⦄ := by
      split
      · rename_i hc
        have hc : s.val < cap.val := by simpa [nums] using hc
        step as ⟨o, ho⟩
        have ho' : o = an.val[i.val]! := by rw [ho]; simp_lists
        rw [hm, hA, and_iff_left (by omega)]
        cases o with
        | none => simp [table.valid, entries, ← ho']
        | some z => simp [table.valid, ext.valid_key, hv, entries, ← ho']
      · rename_i hc
        have hc : ¬ s.val < cap.val := by simpa [nums] using hc
        simp only [WP.spec_ok, hm, Bool.false_eq_true, false_iff]
        omega
    have last : ∀ (w : alloc.vec.Vec (Option table.Entry)) o, w.val = v.val ++ [o] →
        o = (if (⟨i.val, hi⟩ : Fin N) ∈ lowest cap.val A then an.val[i.val]! else none) →
        ∀ j : Fin N, j.val < i.val + 1 → w.val[j.val]! = if j ∈ lowest cap.val A then an.val[j.val]! else none := by
      intro w o hw ho j hj
      rw [hw]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
      · rw [← h4 j c]; simp_lists
      · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext c
        rw [← ho]; simp_lists
    simp only [table.keyed_loop.body, e, bind_tc_ok]
    step with keep as ⟨b, hb⟩
    split
    · rename_i hk
      have hk := hb.1 hk
      step as ⟨o, ho⟩
      step as ⟨w, hw⟩
      step as ⟨one, h1'⟩
      step as ⟨s1, hs1⟩
      have := hm.1 hk
      have e1 : one.val = 1 := h1'
      rw [if_pos this.1] at hs
      refine ⟨(w, s1), rfl, by simp [hw, h1], ?_, ?_, last w o hw (by rw [if_pos hk, ho]; simp_lists)⟩ <;>
        dsimp only <;> omega
    · rename_i hk
      have hk := mt hb.2 hk
      step as ⟨w, hw⟩
      step as ⟨one, h1'⟩
      step as ⟨s1, hs1⟩
      have := mt hm.2 hk
      have e1 : one.val = 0 := h1'
      refine ⟨(w, s1), rfl, by simp [hw, h1], ?_, by dsimp only; omega, last w none hw (by rw [if_neg hk])⟩
      dsimp only
      split_ifs at hs with c
      · have : ¬ #{j ∈ A | j.val < i.val} < cap.val := fun h => this ⟨c, h⟩
        omega
      · omega
  · rintro it it' ⟨v, s⟩ e ⟨h1, h2, h3, h4⟩
    have hl : (Slice.len an).val = N := by simp [hN]
    rw [hl] at h1 h2 h4
    simp only [table.keyed_loop.body, e, bind_tc_ok]
    refine ⟨_, rfl, h1, ?_, fun j => h4 j j.isLt⟩
    rw [filter_true_of_mem fun j _ => j.isLt] at h2
    exact h2

@[step] theorem epoch_spec (e : table.Epoch) : e.encode ⦃ v => bytes v.val = epochBytes e ⦄ := by
  unfold table.Epoch.encode
  have hb := usize_big
  have l1 : e.chain.val.length = 32 := e.chain.property
  have l2 : e.committee.val.length = 64 := e.committee.property
  have l3 : (core.num.U64.to_le_bytes e.number).val.length = 8 := (core.num.U64.to_le_bytes e.number).property
  simp only [lift, bind_tc_ok, rule_eq]
  step as ⟨a, ha⟩
  simp only [to_slice_val] at ha
  have la : a.val.length = 32 := by simp [ha]
  step as ⟨b, hb'⟩
  simp only [to_slice_val] at hb'
  have lb : b.val.length = 40 := by rw [hb', List.length_append, la, l3]
  step as ⟨c, hc⟩
  simp only [to_slice_val] at hc
  have lc : c.val.length = 104 := by rw [hc, List.length_append, lb, l2]
  have l4 : (core.num.U64.to_le_bytes (UScalar.cast .U64 e.n)).val.length = 8 := (core.num.U64.to_le_bytes _).property
  step as ⟨c', hc'⟩
  simp only [to_slice_val] at hc'
  have lc' : c'.val.length = 112 := by rw [hc', List.length_append, lc, l4]
  cases hr : e.rule
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨d, hd⟩
    simp [hd, hc', hc, hb', ha, epochBytes, hr, u64_to_le]; rfl
  · simp only [if_true]
    step as ⟨d, hd⟩
    simp [hd, hc', hc, hb', ha, epochBytes, hr, u64_to_le]; rfl
theorem epoch_length (e : table.Epoch) : (epochBytes e).length = 113 := by
  simp [epochBytes, show e.chain.val.length = 32 from e.chain.property,
    show e.committee.val.length = 64 from e.committee.property]
theorem length_of_bytes {l : List U8} {x : Bytes} (h : bytes l = x) : l.length = x.length := by rw [← h, bytes_length]

def entryOf (e : Option table.Entry) : Option (Key × Word) := e.map fun e => (e.key, e.digest)
theorem entryBytes_length (e : Option (Key × Word)) : (entryBytes e).length ≤ 1601 := by
  cases e with
  | none => simp [entryBytes]
  | some e => simp [entryBytes, show e.1.val.length = 1568 from e.1.property, show e.2.val.length = 32 from e.2.property]
theorem push_entry_spec (out : alloc.vec.Vec U8) (e : Option table.Entry) (h : out.val.length + 1601 < 2 ^ 32 - 1) :
    table.push_entry out e ⦃ v => bytes v.val = bytes out.val ++ entryBytes (entryOf e) ⦄ := by
  have hb := usize_big
  cases e with
  | none =>
    unfold table.push_entry
    step as ⟨a, ha⟩
    simp [ha, entryOf, entryBytes]; rfl
  | some e =>
    have l1 : e.key.val.length = 1568 := e.key.property
    have l2 : e.digest.val.length = 32 := e.digest.property
    unfold table.push_entry
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    have la : a.val.length = out.val.length + 1 := by simp [ha]
    step as ⟨b, hb'⟩
    simp only [to_slice_val] at hb'
    have lb : b.val.length = out.val.length + 1569 := by rw [hb', List.length_append, la, l1]
    step as ⟨c, hc⟩
    simp [hc, hb', ha, entryOf, entryBytes]; rfl

theorem table_digest_spec (digest : Bytes → Long) (hd : ∀ s, Short s → X.hash_table s = ok (digest (bytes s.val)))
    (cx : Array U8 64#usize) (salt : Array U8 32#usize) (en : Slice (Option table.Entry)) (t : Usize) (hN : en.val.length = N) (h128 : N ≤ 128)
    (ht : t.val < 256) : table.table_digest cx salt en t ⦃ d =>
      d = digest (bytes cx.val ++ bytes salt.val ++ le 1 t.val ++ (List.ofFn (entries (N := N) en.val)).flatMap entryBytes) ⦄ := by
  unfold table.table_digest table.table_digest_loop
  have hb := usize_big
  have l1 : cx.val.length = 64 := cx.property
  have l2 : salt.val.length = 32 := salt.property
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  simp only [to_slice_val] at ha
  have la : a.val.length = 64 := by simp [ha]
  step as ⟨b, hb'⟩
  simp only [to_slice_val] at hb'
  have lb : b.val.length = 96 := by rw [hb', List.length_append, la, l2]
  step as ⟨c, hc⟩
  have lc : c.val.length = 97 := by simp [hc, lb]
  have hcb : bytes c.val = bytes cx.val ++ bytes salt.val ++ le 1 t.val := by
    have : (UScalar.cast .U8 t).val = t.val := by scalar_tac
    rw [← this, le_one]; simp [hc, hb', ha]
  have hloop := index_loop (fun x : Span × alloc.vec.Vec U8 => table.table_digest_loop.body en x.1 x.2)
    (fun n v => v.val.length ≤ 97 + 1601 * n ∧
      bytes v.val = bytes c.val ++ (List.range n).flatMap fun j => entryBytes (entryOf en.val[j]!))
    (fun v => v.val.length ≤ 97 + 1601 * N ∧ bytes v.val = bytes c.val ++ (List.range N).flatMap fun j => entryBytes (entryOf en.val[j]!))
    0#usize (Slice.len en) c (by simp) (by simp [lc]) ?_ ?_
  · step with hloop as ⟨v, lv, hv⟩
    have e : (List.ofFn (entries (N := N) en.val)).flatMap entryBytes =
        (List.range N).flatMap fun j => entryBytes (entryOf en.val[j]!) := by
      rw [List.ofFn_eq_map, List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]; rfl
    simp only [hash.table, hd v.deref (by simp only [Short, deref_val]; omega), WP.spec_ok, deref_val, hv, hcb, e]
  · rintro i it it' v hi e ⟨h1, h2⟩
    have hi : i.val < N := by simpa [nums, hN] using hi
    simp only [table.table_digest_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    have ho' : o = en.val[i.val]! := by rw [ho]; simp_lists
    step with push_entry_spec v o (by omega) as ⟨w, hw⟩
    refine ⟨w, rfl, ?_, by rw [hw, h2, List.range_succ, List.flatMap_append, ho']; simp⟩
    have := length_of_bytes hw
    have := entryBytes_length (entryOf o)
    simp only [List.length_append, bytes_length] at *
    omega
  · rintro it it' v e ⟨h1, h2⟩
    simp only [table.table_digest_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa [hN] using h1, by simpa [hN] using h2⟩

theorem contexts : Contexts := by
  refine ⟨fun context hc epoch view => ?_, fun _ => ⟨rfl, rfl, rfl⟩⟩
  unfold table.Epoch.context
  step as ⟨v, hv⟩
  have := (length_of_bytes hv).trans (epoch_length _)
  simp only [hash.context, hc v.deref view (by simp only [Short, deref_val]; omega), deref_val, hv, WP.spec_ok]

theorem tables : Tables (N := N) := by
  intro valid context digest hv hc hd epoch view salt an hN f keyed J
  have hf0 : f = (N - 1) / 3 := rfl
  have hA : ∀ j, j ∈ keyed ↔ ∃ e ∈ entries an.val j, valid e.1 := fun j => by simp [keyed]
  have hJ0 : J = if (epoch.rule matches .Late) = true then lowest (2 * f + 1) keyed else keyed := rfl
  clear_value J keyed f
  have hb := usize_big
  have hl : (Slice.len an).val = N := by simp [hN]
  unfold table.Table.for_rule
  dsimp only
  split
  · rename_i h; simp only [nums, hN] at h; exact (WP.spec_ok _).2 (.inl fun e => h e.symm)
  rename_i hn0
  have hn0 : epoch.n.val = N := by simp only [nums, hN, not_not] at hn0; exact hn0.symm
  split
  · rename_i h; exact (WP.spec_ok _).2 (.inr (.inl (by simpa [nums, hN] using h)))
  rename_i h4
  split
  · rename_i h; exact (WP.spec_ok _).2 (.inr (.inr (.inl (by simpa [nums, hN] using h))))
  rename_i h128
  have h4 : 4 ≤ N := by simpa [nums, hN] using h4
  have h128 : N ≤ 128 := by simpa [nums, hN] using h128
  have hk : #keyed ≤ N := by simpa using card_le_univ keyed
  step as ⟨i, hi⟩
  step as ⟨g, hg⟩
  have hf : g.val = f := by rw [hg, hi, hl, hf0]
  simp only [rule_eq, bind_tc_ok]
  generalize hlate : (epoch.rule matches .Late) = late at *
  have cap : (if late = true then do
        let i1 ← 2#usize * g
        i1 + 1#usize
      else ok (Slice.len an)) ⦃ n => n.val = if late = true then 2 * f + 1 else N ⦄ := by
    split
    · step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      omega
    · simp [hN]
  step with cap as ⟨n, hn⟩
  step with keyed_spec valid hv an n hN keyed hA as ⟨en, s, h1, h2, h3⟩
  have hJ : lowest n.val keyed = J := by
    rw [hJ0, hn]
    split
    · rfl
    · exact lowest_all _ _ hk
  step as ⟨a, ha⟩
  step as ⟨b, hb'⟩
  split
  · rename_i h
    have h : s.val < b.val := by simpa [nums] using h
    refine (WP.spec_ok _).2 (.inr (.inr (.inr ?_)))
    split_ifs at hn <;> omega
  rename_i h
  have h : ¬ s.val < b.val := by simpa [nums] using h
  have thr : (if late = true then g + 1#usize else s - g) ⦃ t => t.val = if late = true then f + 1 else #keyed - f ⦄ := by
    split
    · step as ⟨t, ht⟩; omega
    · rename_i hl'
      rw [if_neg hl'] at hn
      step as ⟨t, ht⟩; omega
  step with thr as ⟨t, ht⟩
  have ctx := contexts.1 context hc epoch view
  step with ctx as ⟨cx, hcx⟩
  step with table_digest_spec digest hd cx salt en.deref t (by simpa using h1) h128 (by split_ifs at ht <;> omega) as ⟨d, hd'⟩
  have he : ∀ j : Fin N, entries en.val j = if j ∈ J then entries an.val j else none := fun j => by
    simp only [entries, h3 j, hJ]; split <;> rfl
  have good : Good N ⟨cx, salt, en, s, t, d⟩ := by
    refine ⟨h1, h128, ?_, by dsimp only; split_ifs at ht <;> omega, by dsimp only; split_ifs at ht hn <;> omega⟩
    rw [h2, ← card_lowest_min, hJ]
    congr 1; ext j
    simp only [model, he, mem_filter, mem_univ, true_and]
    split_ifs with hj
    · obtain ⟨e, h, _⟩ := (hA j).1 (mem_filter.1 (hJ ▸ hj : j ∈ lowest n.val keyed)).1
      simp [hj, Option.mem_def.1 h]
    · simp [hj]
  exact ⟨hn0, h4, by omega, good, fit good, hcx, he, ht.trans (by rw [← hlate]; cases epoch.rule <;> rfl), by simpa [model, tableString] using hd'⟩

@[step] theorem increasing_spec (v : Slice U64) :
    table.increasing v ⦃ r => r = true ↔ v.val ≠ [] ∧ (nats v.val).IsChain (· < ·) ⦄ := by
  unfold table.increasing table.increasing_loop
  refine span_loop stepsSize _ (fun n (r : Bool) => r = true ↔ v.val ≠ [] ∧ ∀ i, i + 1 < n → v.val[i]!.val < v.val[i + 1]!.val) _ _ _ _
    (by simp [List.length_pos_iff]) ?_ ?_
  · intro i it it' r h1 hi e hr
    have h1 : 1 ≤ i.val := h1
    have hi : i.val < v.val.length := by simpa [nums] using hi
    simp only [table.increasing_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ha' : a = v.val[i.val - 1]! := by rw [ha, ← show p.val = i.val - 1 by omega]; simp_lists
    have hb' : b = v.val[i.val - 1 + 1]! := by rw [hb, show i.val - 1 + 1 = i.val by omega]; simp_lists
    split <;> rename_i h <;> simp only [nums] at h <;> refine (WP.spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
    · exact ⟨nofun, fun g => absurd (g.2 (i.val - 1) (by omega)) (by rw [← ha', ← hb']; omega)⟩
    · rw [hr]
      refine and_congr_right fun _ => ⟨fun g j hj => ?_, fun g j hj => g j (by omega)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | c
      · exact g j c
      · rw [show j = i.val - 1 by omega, ← ha', ← hb']; omega
  · intro it it' r e hr
    simp only [table.increasing_loop.body, e, bind_tc_ok]
    refine (WP.spec_ok _).2 ⟨_, rfl, hr.trans (and_congr_right fun hne => ?_)⟩
    have : 0 < v.val.length := List.length_pos_iff.2 hne
    rw [List.isChain_iff_getElem, show max (1#usize).val v.len.val = v.val.length by simp; omega]
    simp only [nats, List.length_map, List.getElem_map]
    exact forall_congr' fun j => ⟨fun g h => by simpa [h, show j < v.val.length by omega] using g h,
      fun g h => by simpa [h, show j < v.val.length by omega] using g h⟩

theorem carries : Carries (N := N) := by
  intro vote view
  constructor
  · simp [table.carried, table.Rule.Insts.CoreCmpPartialEqRule.eq]
  · have e1 : table.Rule.Insts.CoreCmpPartialEqRule.eq .Late .InView = ok false := by
      simp [table.Rule.Insts.CoreCmpPartialEqRule.eq, read_discriminant, table.Rule.read_discriminant]
    have e2 : table.Vote.Insts.CoreCmpPartialEqVote.eq vote .Finalize = ok (vote matches .Finalize) := by
      cases vote <;> simp [table.Vote.Insts.CoreCmpPartialEqVote.eq, read_discriminant, table.Vote.read_discriminant]
    have late : (if view > 1#u64 then do let i ← view - 1#u64; ok (some i) else ok none) ⦃ o =>
        (view.val = 0 → o = none) ∧ ∀ u : U64, 0 < view.val → (o = some u ↔ 0 < u.val ∧ view.val = u.val + 1) ⦄ := by
      split <;> rename_i h <;> simp only [nums] at h
      · step as ⟨i, hi⟩
        refine ⟨fun h0 => by omega, ?_⟩
        simp only [Option.some.injEq, nums]; omega
      · exact (WP.spec_ok _).2 ⟨fun _ => rfl, fun u _ => ⟨nofun, fun g => by omega⟩⟩
    simp only [table.carried, e1, e2, bind_tc_ok, Bool.false_eq_true, if_false]
    cases vote
    · exact WP.spec_mono late fun o h => ⟨by simpa using h.1,
        fun _ _ u p => (h.2 u p).trans (by simp only [kind, Late.Vote.Carries]; omega)⟩
    · exact WP.spec_mono late fun o h => ⟨by simpa using h.1,
        fun _ _ u p => (h.2 u p).trans (by simp only [kind, Late.Vote.Carries]; omega)⟩
    · refine (WP.spec_ok _).2 ⟨fun _ => rfl, fun j b u h => ?_⟩
      simp only [Option.some.injEq, nums, kind, Late.Vote.Carries]; omega

theorem batches : Batches := by
  refine ⟨fun digest hd epoch i views salt items h => ?_, fun root cx i => by simp [table.release, lift, hash.release],
    by unfold table.BATCH_CONTEXT; decide⟩
  have h61 : 8 * views.val.length + items.val.length + 162 ≤ 2 ^ 61 - 1 := by omega
  replace h : 8 * views.val.length + items.val.length + 162 ≤ Usize.max := by have := usize_big; omega
  unfold table.Epoch.batch table.Epoch.batch_loop
  have l8 : ∀ x : U64, (core.num.U64.to_le_bytes x).val.length = 8 := fun x => (core.num.U64.to_le_bytes x).property
  have sz : (if salt.isSome = true then ok table.KEM_BYTES else ok 32#usize)
      ⦃ s => s.val = if salt.isSome then 1568 else 32 ⦄ := by cases salt <;> simp [table.KEM_BYTES]
  simp only [lift, bind_tc_ok]
  refine WP.spec_bind sz fun size hsz => ?_
  have pos : 0 < size.val := by rw [hsz]; split <;> omega
  rw [← hsz]
  step as ⟨count, hcount⟩
  have hcount : count.val = items.val.length / size.val := by simpa using hcount
  step as ⟨up, hup⟩
  split
  swap
  · rename_i g; exact (WP.spec_ok _).2 (if_neg fun c => g (hup.2 ⟨c.1, c.2.1⟩)).symm
  rename_i g1
  split
  · rename_i g
    simp only [nums] at g
    exact (WP.spec_ok _).2 (if_neg fun c => g (by rw [hcount, c.2.2, Nat.mul_div_cancel _ pos])).symm
  rename_i g2
  simp only [nums, not_not] at g2
  have hm : count.val * size.val ≤ items.val.length := hcount ▸ Nat.div_mul_le_self _ _
  step as ⟨tot, htot⟩
  split
  · rename_i g
    simp only [nums] at g
    exact (WP.spec_ok _).2 (if_neg fun c => g (by rw [htot, g2, c.2.2])).symm
  rename_i g3
  simp only [nums, not_not] at g3
  rw [if_pos ⟨(hup.1 g1).1, (hup.1 g1).2, by rw [← g3, htot, g2]⟩]
  step as ⟨a, ha⟩
  have la : a.val.length = 113 := (length_of_bytes ha).trans (epoch_length _)
  have := l8 (UScalar.cast .U64 i)
  step as ⟨b, hb⟩
  simp only [to_slice_val] at hb
  have lb : b.val.length = 121 := by rw [hb, List.length_append, la, l8]
  have kind : (match salt with
      | none => alloc.vec.Vec.push b 0#u8
      | some salt1 => do
        let out3 ← alloc.vec.Vec.push b 1#u8
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out3 salt1.to_slice) ⦃ c => c.val.length ≤ 154 ∧
      bytes c.val = bytes b.val ++ salt.elim [0] fun s => 1 :: bytes s.val ⦄ := by
    cases salt with
    | none =>
      dsimp only
      step as ⟨c, hc⟩
      exact ⟨by simp [hc, lb], by simp [hc]; rfl⟩
    | some s =>
      have ls : s.val.length = 32 := s.property
      dsimp only
      step as ⟨c, hc⟩
      have lc : c.val.length = 122 := by simp [hc, lb]
      step as ⟨d, hd⟩
      exact ⟨by simp [hd, lc], by simp [hd, hc]; rfl⟩
  step with kind as ⟨c, lc, hc⟩
  have := l8 (UScalar.cast .U64 (Slice.len views))
  step as ⟨d, hd'⟩
  simp only [to_slice_val] at hd'
  have ld : d.val.length ≤ 162 := by rw [hd', List.length_append, l8]; omega
  have hloop := index_loop (fun x : Span × alloc.vec.Vec U8 => table.Epoch.batch_loop.body views x.1 x.2)
    (fun n v => v.val.length ≤ 162 + 8 * n ∧ bytes v.val = bytes d.val ++ (views.val.take n).flatMap fun u => le 8 u.val)
    (fun v => v.val.length ≤ 162 + 8 * views.val.length ∧ bytes v.val = bytes d.val ++ views.val.flatMap fun u => le 8 u.val)
    0#usize (Slice.len views) d (by simp) (by simp [ld]) ?_ ?_
  · step with hloop as ⟨v, lv, hv⟩
    step as ⟨w, hw⟩
    simp only [hash.batch, hd w.deref (by simp only [Short, deref_val, hw, List.length_append]; omega), bind_tc_ok, WP.spec_ok, deref_val, hw, bytes_append, hv, hd', hc, hb, ha, u64_to_le, usize_cast_u64,
      Slice.len_val, batchString]
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < views.val.length := by simpa [nums] using hj
    simp only [table.Epoch.batch_loop.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    have := l8 u
    step as ⟨w, hw⟩
    simp only [to_slice_val] at hw
    refine ⟨w, rfl, by rw [hw, List.length_append, l8]; omega, ?_⟩
    rw [hw, bytes_append, h2, u64_to_le, List.take_succ_eq_append_getElem hj, List.flatMap_append, hu]; simp
  · rintro it it' v e ⟨h1, h2⟩
    simp only [table.Epoch.batch_loop.body, e, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨_, rfl, by simpa using h1, by simpa using h2⟩
end Refine.OwnKeys
