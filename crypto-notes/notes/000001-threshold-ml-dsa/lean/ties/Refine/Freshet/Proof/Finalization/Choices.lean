import Refine.Freshet.Proof.Finalization.ChoicesMore
import Refine.RangeKeys.Proof.Sort
/-! # The choices of points to erase -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (nats_get get_set! list_ext! sget vpush eq_ok less more shuffled_perm filter_range_succ filter_range_le)

/-- The first g numbers of a choice. -/
def picks (g : ℕ) (c : Std.Array Usize 4#usize) : List ℕ := (nats c.val).take g
theorem picks_length {g : ℕ} (c : Std.Array Usize 4#usize) (h : g ≤ 4) : (picks g c).length = g := by
  have : c.val.length = 4 := c.property
  simp [picks, this, h]
theorem picks_get {g j : ℕ} (c : Std.Array Usize 4#usize) (h : j < g) : (picks g c)[j]! = (c.val[j]!).val := by
  rw [← nats_get]; simp [picks, List.getElem!_eq_getElem?_getD, h]
theorem choice_get (c : Std.Array Usize 4#usize) {i : Usize} {k : ℕ} (hi : i.val = k) (h : k < 4) :
    Array.index_usize c i = ok c.val[k]! := by
  subst hi
  refine eq_ok ?_
  have : c.val.length = 4 := c.property
  step as ⟨y, hy⟩
  rw [hy, getElem!_pos c.val i.val (by omega)]

theorem advance_top (c : Std.Array Usize 4#usize) (g m : Usize) (hg : g.val ≤ 4) (hm : g.val ≤ m.val) (h : m.val ≤ 128) :
    finalization.advance_loop0 c g m g ⦃ k => k.val ≤ g.val ∧ (∀ j, k.val ≤ j → j < g.val → (c.val[j]!).val + g.val = m.val + j) ∧
      (k.val ≠ 0 → (c.val[k.val - 1]!).val + g.val ≠ m.val + (k.val - 1)) ⦄ := by
  unfold finalization.advance_loop0
  have big := usize_big
  refine loop.spec_decr_nat (fun k : Usize => k.val)
    (fun k => k.val ≤ g.val ∧ ∀ j, k.val ≤ j → j < g.val → (c.val[j]!).val + g.val = m.val + j) _ _ _ ?_
    ⟨le_rfl, fun j h1 h2 => by omega⟩
  rintro k ⟨h1, h2⟩
  unfold finalization.advance_loop0.body
  split
  · have k0 : 0 < k.val := by scalar_tac
    obtain ⟨i, ei, hi⟩ := less k (k := k.val - 1) (by omega)
    simp only [ei, bind_tc_ok, choice_get c hi (by omega)]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨e, he⟩
    split
    · rename_i c'
      have : (c.val[k.val - 1]!).val = e.val := by rw [c']
      refine (spec_ok _).2 ⟨by omega, fun j j1 j2 => ?_, by omega⟩
      by_cases e' : j = k.val - 1
      · subst e'; omega
      · exact h2 j (by omega) j2
    · rename_i c'
      have : (c.val[k.val - 1]!).val ≠ e.val := fun e' => c' (UScalar.eq_of_val_eq e')
      exact (spec_ok _).2 ⟨h1, h2, fun _ => by omega⟩
  · exact (spec_ok _).2 ⟨h1, h2, fun _ => by scalar_tac⟩

theorem advance_spec (c : Std.Array Usize 4#usize) (g m : Usize) (hg : g.val ≤ 4) (hm : g.val ≤ m.val) (h : m.val ≤ 128)
    (hc : ∀ j ∈ picks g.val c, j < m.val) :
    finalization.advance c g m ⦃ b c' => after m.val (picks g.val c) = if b = true then some (picks g.val c') else none ⦄ := by
  unfold finalization.advance finalization.advance_loop1
  have big := usize_big
  have l4 : c.val.length = 4 := c.property
  apply spec_bind (advance_top c g m hg hm h)
  rintro k ⟨k1, k2, k3⟩
  have lp := picks_length c hg
  have e := after_eq (m := m.val) (picks g.val c) k.val (by omega)
    (fun j j1 j2 => by rw [lp] at j2 ⊢; rw [picks_get c j2]; exact k2 j j1 j2)
    (fun k0 => by rw [lp, picks_get c (by omega)]; exact k3 k0)
  split
  · exact (spec_ok _).2 (by rw [e, if_pos (by scalar_tac)]; rfl)
  have k0 : k.val ≠ 0 := by scalar_tac
  obtain ⟨i, ei, hi⟩ := less k (k := k.val - 1) (by omega)
  have hb : (c.val[k.val - 1]!).val < m.val := by
    rw [← picks_get c (show k.val - 1 < g.val by omega), getElem!_pos _ _ (by omega)]
    exact hc _ (List.getElem_mem _)
  obtain ⟨u, eu, hu⟩ := more c.val[k.val - 1]! (by omega)
  simp only [ei, bind_tc_ok, choice_get c hi (by omega), eu]
  step as ⟨a, ha⟩
  have ea : ∀ j, a.val[j]! = if j = k.val - 1 then u else c.val[j]! := fun j => by
    rw [ha, Array.set_val_eq, get_set! _ _ _ _ (by omega), hi]
  apply spec_bind (fill_loop _ (fun j (v : Usize) => v.val = u.val + (j - (k.val - 1))) k g a k1 (by simpa using hg) ?_ ?_)
  · rintro r ⟨r1, r2⟩
    refine (spec_ok _).2 ?_
    show _ = if true = true then some (picks g.val r) else none
    rw [e, if_neg k0, if_pos rfl, lp, picks_get c (by omega), ← hu]
    refine congrArg some (list_ext! (by simp [picks_length _ hg]; omega) fun j hj => ?_)
    have jg : j < g.val := by simp [picks_length _ hg] at hj; omega
    rw [picks_get r jg]
    by_cases c1 : j < k.val - 1
    · rw [r2 j (by omega), ea, if_neg (by omega), ← picks_get c jg]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left, lp, c1, jg, show k.val - 1 ≤ g.val by omega]
    · have : (r.val[j]!).val = u.val + (j - (k.val - 1)) := by
        by_cases c2 : j = k.val - 1
        · rw [r2 j (by omega), ea, if_pos c2]; omega
        · exact r1 j (by omega) jg
      rw [this, getElem!_pos (_ ++ _ : List ℕ) j hj, List.getElem_append_right (by simp; omega)]
      simp [lp, show k.val - 1 ≤ g.val by omega]
  · intro j it it' y j1 j2 hn p1 p2
    obtain ⟨w, ew, hw⟩ := less j (k := j.val - 1) (by omega)
    have : (y.val[j.val - 1]!).val = u.val + (j.val - 1 - (k.val - 1)) := by
      by_cases c2 : j.val = k.val
      · rw [p2 _ (by omega), ea, if_pos (by omega)]; omega
      · exact p1 _ (by omega) (by omega)
    obtain ⟨v, ev, hv⟩ := more y.val[j.val - 1]! (by omega)
    unfold finalization.advance_loop1.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, ew, choice_get y hw (by omega), ev]
    step as ⟨y', hy'⟩
    exact ⟨v, by omega, by rw [hy']⟩
  · intro it it' y hn
    unfold finalization.advance_loop1.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem choices_spec (_hw : Wide) (g m : Usize) (hg : g.val ≤ 4) (hm : g.val ≤ m.val) (h : m.val ≤ 128) :
    finalization.choices g m ⦃ r => r.val.map (picks g.val) = choices g.val 0 m.val ⦄ := by
  unfold finalization.choices finalization.choices_loop
  have big := usize_big
  have cap : (choices g.val 0 m.val).length ≤ 128 ^ 4 :=
    (choices_length _ _ _).trans ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (by omega) hg))
  refine loop.spec_decr_nat
    (fun y : Std.Array Usize 4#usize × alloc.vec.Vec (Std.Array Usize 4#usize) × Bool => 128 ^ 4 - y.2.1.val.length)
    (fun y => ∃ R, y.2.1.val.map (picks g.val) ++ R = choices g.val 0 m.val ∧
      if y.2.2 = true then Walk m.val (picks g.val y.1) R else R = []) _ _ _ ?_ ⟨_, rfl, ?_⟩
  · rintro ⟨c, out, go⟩ ⟨R, h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold finalization.choices_loop.body
    split
    · rw [if_pos ‹_›] at h2
      have mem : picks g.val c ∈ choices g.val 0 m.val := h1 ▸ List.mem_append_right _ h2.head
      have len := congrArg List.length h1
      have pos := List.length_pos_of_mem h2.head
      rw [List.length_append, List.length_map] at len
      apply spec_bind (vpush out c (by omega))
      rintro out' ⟨o1, o2⟩
      apply spec_bind (advance_spec c g m hg hm h fun j hj => ((choices_mem mem).2.2 j hj).2)
      rintro ⟨b, c'⟩ e
      replace e : after m.val (picks g.val c) = if b = true then some (picks g.val c') else none := e
      refine (spec_ok _).2 ⟨⟨R.tail, ?_, ?_⟩, by dsimp only; omega⟩
      · rw [← h1, o1]; cases h2 <;> simp
      · dsimp only
        generalize picks g.val c = l at *
        cases h2 with
        | last e' => rw [e'] at e; rw [if_neg (fun c => by simp [c] at e)]; rfl
        | more e' w =>
          rw [e'] at e
          have : b = true := by by_contra c; simp [c] at e
          rw [if_pos this] at e ⊢
          exact Option.some.inj e ▸ w
    · rw [if_neg ‹_›] at h2
      exact (spec_ok _).2 (by simpa [h2] using h1)
  · have : picks g.val (Array.make 4#usize [0#usize, 1#usize, 2#usize, 3#usize]) = List.range' 0 g.val := by
      generalize g.val = n at hg
      interval_cases n <;> rfl
    dsimp only
    rw [if_pos rfl, this]
    exact walk_choices (by omega)

theorem final_shuffle_spec (P draws : Slice U32) (d : ℕ → ℕ) (hl : P.val.length ≤ draws.val.length)
    (hd : ∀ j < P.val.length, (draws.val[j]!).val = d j) :
    finalization.shuffle P draws ⦃ r => nats r.val = shuffled (nats P.val) d P.val.length ⦄ := by
  unfold finalization.shuffle finalization.shuffle_loop
  have hdl : P.val.length ≤ Usize.max := P.property
  refine index_loop _ (fun k (y : Slice U32) => nats y.val = shuffled (nats P.val) d k) _ 0#usize P.len P (by simp) rfl ?_ ?_
  · intro j it it' o hj hn h1
    replace hj : j.val < P.val.length := by simpa using hj
    have l1 : o.val.length = P.val.length := by
      rw [← nats_length, h1, (shuffled_perm _ d (by simp; omega)).length_eq, nats_length]
    unfold finalization.shuffle_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, sget draws rfl (show j.val < _ by omega), lift]
    have eu : (UScalar.cast .Usize draws.val[j.val]!).val = d j.val := by rw [← hd _ hj]; simp
    have lo : o.len.val = P.val.length := by simpa using l1
    step as ⟨e, he⟩
    step as ⟨w, hw⟩
    have ew : w.val = d j.val % (P.val.length - j.val) := by rw [hw, he, eu, lo]
    have lw : w.val < P.val.length - j.val := ew ▸ Nat.mod_lt _ (by omega)
    step as ⟨r, hr⟩
    apply spec_bind (core.slice.Slice.swap_spec o j r (by rw [Slice.length]; omega) (by rw [Slice.length]; omega))
    rintro y ⟨s1, s2, s3, s4⟩
    have ls : y.val.length = P.val.length := s1.trans l1
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [shuffled, ← h1, nats_length, ← ew, ← hr]
    refine list_ext! (by simp [ls, l1]) fun i _ => ?_
    rw [get_set! _ _ _ _ (by simp; omega), get_set! _ _ _ _ (by simp; omega), nats_get, nats_get, nats_get, nats_get]
    split_ifs with c1 c2
    · rw [c1, s2]
    · rw [c2, s3]
    · rw [s4 i c1 c2]
  · intro it it' o hn h
    unfold finalization.shuffle_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem without_sublist (P c : List ℕ) (r groups : ℕ) : (without P c r groups).Sublist P := by
  unfold without
  split
  · have e : (List.range P.length).map (P[·]!) = P := list_ext! (by simp) fun i hi => by simp at hi; simp [hi]
    conv_rhs => rw [← e]
    exact List.filter_sublist.map _
  · exact List.nil_sublist _
theorem without_spec (P : Slice U32) (c : Std.Array Usize 4#usize) (g r groups : Usize) (hg : g.val ≤ 4)
    (h1 : 1 ≤ groups.val) (h2 : groups.val ≤ 128) (h3 : r.val ≤ 128) (hc : (picks g.val c).Pairwise (· < ·))
    (hb : ∀ j ∈ picks g.val c, j < 128) :
    finalization.without P c g r groups ⦃ y => nats y.val = without (nats P.val) (picks g.val c) r.val groups.val ⦄ := by
  unfold finalization.without finalization.without_loop
  have big := usize_big
  have hdl : P.val.length ≤ Usize.max := P.property
  have lp := picks_length c hg
  obtain ⟨at', hat⟩ : ∃ f : ℕ → ℕ, ∀ j, f j = r.val + groups.val * (c.val[j]!).val := ⟨_, fun _ => rfl⟩
  have get : ∀ j (h : j < g.val), (picks g.val c)[j]'(by omega) = (c.val[j]!).val := fun j h => by
    rw [← picks_get c h, getElem!_pos _ j (by omega)]
  have all : ∀ p : ℕ → Prop, (∀ a ∈ picks g.val c, p (r.val + groups.val * a)) ↔ ∀ j < g.val, p (at' j) := fun p =>
    ⟨fun h j hj => by rw [hat, ← get j hj]; exact h _ (List.getElem_mem _), fun h a ha => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      rw [get j (by omega), ← hat]; exact h j (by omega)⟩
  have rise : ∀ i j, i < j → j < g.val → at' i < at' j := fun i j ij hj => by
    have := List.pairwise_iff_getElem.1 hc i j (by omega) (by omega) ij
    rw [get i (by omega), get j hj] at this
    rw [hat, hat]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left this h1) _
  let I (k : ℕ) (y : alloc.vec.Vec U32 × Usize) : Prop := y.2.val ≤ g.val ∧ (∀ j < y.2.val, at' j < k) ∧
    (∀ j, y.2.val ≤ j → j < g.val → k ≤ at' j) ∧ nats y.1.val =
      ((List.range k).filter fun k => ∀ a ∈ picks g.val c, k ≠ r.val + groups.val * a).map ((nats P.val)[·]!)
  apply spec_bind (index_loop _ I (I P.val.length) 0#usize P.len (_, _) (by simp) ⟨by simp, by simp, by simp, rfl⟩ ?_ ?_)
  · rintro ⟨out, n⟩ ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4
    simp only [uncurry_apply_pair]
    split
    · rename_i e
      rw [without, nats_length, if_pos ((all (· < P.val.length)).2 (e ▸ i2))]
      exact (spec_ok _).2 i4
    · rename_i e
      have ng : n.val < g.val := lt_of_le_of_ne i1 fun e' => e (UScalar.eq_of_val_eq e')
      rw [without, nats_length, if_neg fun a => absurd ((all (· < P.val.length)).1 a _ ng) (not_lt.2 (i3 _ le_rfl ng))]
      exact (spec_ok _).2 rfl
  · rintro k it it' ⟨out, n⟩ hk hn ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4
    replace hk : k.val < P.val.length := by simpa using hk
    have lo : out.val.length ≤ k.val := by rw [← nats_length, i4, List.length_map]; exact filter_range_le _ _
    have keep (h : n.val < g.val → k.val ≠ at' n.val) : (do
        let out1 ← alloc.vec.Vec.push out P.val[k.val]!
        ok (cont (it', out1, n)) : Result (ControlFlow (Span × alloc.vec.Vec U32 × Usize) (alloc.vec.Vec U32 × Usize)))
        ⦃ y => ∃ s', y = cont (it', s') ∧ I (k.val + 1) s' ⦄ := by
      have up : ∀ j, n.val ≤ j → j < g.val → k.val + 1 ≤ at' j := fun j j1 j2 => by
        have := h (by omega)
        have := i3 _ le_rfl (by omega)
        rcases Nat.eq_or_lt_of_le j1 with rfl | lt
        · omega
        · have := rise _ _ lt j2; omega
      apply spec_bind (vpush out _ (by omega))
      rintro out' ⟨o1, -⟩
      refine (spec_ok _).2 ⟨_, rfl, i1, fun j hj => (i2 j hj).trans (by omega), up, ?_⟩
      rw [filter_range_succ, if_pos, List.map_append, ← i4, o1, nats_append, List.map_singleton, nats_get]
      · rfl
      refine decide_eq_true ((all (k.val ≠ ·)).2 fun j hj => ?_)
      by_cases c' : j < n.val
      · have := i2 j c'; omega
      · have := up j (by omega) hj; omega
    unfold finalization.without_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair, sget P rfl hk]
    split
    · have ng : n.val < g.val := by scalar_tac
      have cb : (c.val[n.val]!).val < 128 := get _ ng ▸ hb _ (List.getElem_mem _)
      have mb : groups.val * (c.val[n.val]!).val ≤ 128 * 128 := Nat.mul_le_mul h2 cb.le
      simp only [choice_get c rfl (show n.val < 4 by omega), bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb'⟩
      have eb : b.val = at' n.val := by rw [hb', ha, hat]
      split
      · rename_i e
        rw [← e] at eb
        step as ⟨n', hn'⟩
        refine ⟨_, rfl, by dsimp only; omega, fun j hj => ?_, fun j j1 j2 => ?_, ?_⟩
        · dsimp only at hj
          by_cases c' : j = n.val
          · rw [c']; omega
          · exact (i2 j (by omega)).trans (by omega)
        · dsimp only at j1
          have := rise n.val j (by omega) j2; omega
        · rw [filter_range_succ, if_neg, List.append_nil]
          · exact i4
          exact fun a => (all (k.val ≠ ·)).1 (of_decide_eq_true a) _ ng eb
      · rename_i e
        exact keep fun _ e' => e (UScalar.eq_of_val_eq (e'.trans eb.symm))
    · exact keep fun a => absurd a (by scalar_tac)
  · rintro it it' ⟨out, n⟩ hn h
    unfold finalization.without_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem covers_spec (whole part : Slice U32) (h : (nats whole.val).Pairwise (· < ·)) (h' : (nats part.val).Pairwise (· < ·)) :
    finalization.covers whole part ⦃ b => b = true ↔ nats part.val ⊆ nats whole.val ⦄ := by
  unfold finalization.covers finalization.covers_loop
  have hdl : part.val.length ≤ Usize.max := part.property
  let I (k : ℕ) (n : Usize) : Prop := n.val ≤ part.val.length ∧
    (part.val.Sublist whole.val ↔ (part.val.drop n.val).Sublist (whole.val.drop k))
  apply spec_bind (index_loop _ I (I whole.val.length) 0#usize whole.len _ (by simp) ⟨by simp, by simp⟩ ?_ ?_)
  · rintro n ⟨i1, i2⟩
    refine (spec_ok _).2 ?_
    rw [List.drop_length, List.sublist_nil, List.drop_eq_nil_iff] at i2
    have e : part.val.Sublist whole.val ↔ nats part.val ⊆ nats whole.val := by
      refine ⟨fun a => (a.map _).subset, fun a => ?_⟩
      obtain ⟨l, l1, l2⟩ := List.sublist_map_iff.1
        (List.sublist_of_subperm_of_pairwise (List.subperm_of_subset (h'.imp ne_of_lt) a) h' h)
      exact List.map_injective_iff.2 (fun _ _ => UScalar.eq_of_val_eq) l2 ▸ l1
    rw [← e, i2, decide_eq_true_eq]
    exact ⟨fun a => by scalar_tac, fun a => by scalar_tac⟩
  · rintro k it it' n hk hn ⟨i1, i2⟩
    replace hk : k.val < whole.val.length := by simpa using hk
    unfold finalization.covers_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    rw [List.drop_eq_getElem_cons hk] at i2
    split
    · have np : n.val < part.val.length := by scalar_tac
      simp only [sget whole rfl hk, sget part rfl np, bind_tc_ok, getElem!_pos whole.val k.val hk, getElem!_pos part.val n.val np]
      split
      · rename_i e
        step as ⟨n', hn'⟩
        refine ⟨_, rfl, by omega, ?_⟩
        rw [i2, List.drop_eq_getElem_cons np, e, List.cons_sublist_cons, hn']
      · rename_i e
        refine (spec_ok _).2 ⟨_, rfl, i1, ?_⟩
        rw [i2, List.drop_eq_getElem_cons np, List.cons_sublist_cons']
        exact or_iff_left fun a => e a.1.symm
    · have np : part.val.length ≤ n.val := by scalar_tac
      refine (spec_ok _).2 ⟨_, rfl, i1, ?_⟩
      rw [i2, List.drop_of_length_le np]
      simp
  · rintro it it' n hn h
    unfold finalization.covers_loop.body
    simp only [hn, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.Freshet
