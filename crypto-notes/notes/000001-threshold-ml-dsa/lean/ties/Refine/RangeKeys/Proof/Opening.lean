import Refine.RangeKeys.Proof.Dealings
/-! # The coordinator: replies, relays and joins -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem tag_val : shape.TAG_LEN.val = 32 := by simp [shape.TAG_LEN]
theorem owned_out {l : List (alloc.vec.Vec U8)} {j : ℕ} (h : l.length ≤ j) : (owned l)[j]! = [] := by
  rw [getElem!_neg _ _ (by simp [owned]; omega)]; rfl
@[simp] theorem owned_length (l : List (alloc.vec.Vec U8)) : (owned l).length = l.length := by simp [owned]
theorem owned_snoc (l : List (alloc.vec.Vec U8)) (v : alloc.vec.Vec U8) : owned (l ++ [v]) = owned l ++ [bytes v.val] := by
  simp [owned]
theorem bytes_eq_nil {l : List U8} : bytes l = [] ↔ l = [] := by simp [bytes]
theorem upto_eq (n : ℕ) : List.range' 1 n = (List.range n).map (· + 1) := by
  rw [List.range'_eq_map_range]; simp [Nat.add_comm]

/-- A loop that appends one piece of at most B bytes in each turn from a on. -/
theorem flat_loop (body : Span × alloc.vec.Vec U8 → Result (ControlFlow (Span × alloc.vec.Vec U8) (alloc.vec.Vec U8)))
    (piece : ℕ → Bytes) (B : ℕ) (a b : Usize) (n : ℕ) (s : alloc.vec.Vec U8) (hb : b.val = a.val + n)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec U8), a.val ≤ i.val → i.val < a.val + n → nextOf it = ok (some i, it') →
      v.val.length ≤ s.val.length + B * n → body (it, v) ⦃ r => ∃ v', r = cont (it', v') ∧
        bytes v'.val = bytes v.val ++ piece i.val ∧ v'.val.length ≤ v.val.length + B ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨a, b⟩, s) ⦃ r => bytes r.val = bytes s.val ++ (List.range' a.val n).flatMap piece ∧
      r.val.length ≤ s.val.length + B * n ⦄ := by
  refine spec_mono (fold_loop body (fun v => bytes v.val) (fun acc j => acc ++ piece j)
    (fun j v => v.val.length ≤ s.val.length + B * (j - a.val)) a b s (by omega) (by simp) ?_ hd) ?_
  · intro i it it' v h1 h2 e h
    have := Nat.mul_le_mul_left B (show i.val - a.val ≤ n by omega)
    refine spec_mono (hs i it it' v h1 (by omega) e (by omega)) ?_
    rintro _ ⟨v', rfl, e1, e2⟩
    exact ⟨_, rfl, e1, by rw [show i.val + 1 - a.val = i.val - a.val + 1 by omega, Nat.mul_succ]; omega⟩
  · rintro r ⟨h1, h2⟩
    rw [show b.val - a.val = n by omega] at h1 h2
    exact ⟨by rw [h1, foldl_append_range'], h2⟩
/-- A loop that pushes one string in each turn from a on. -/
theorem list_loop {T β : Type} (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (rd : T → β) (f : ℕ → β) (a b : Usize) (n : ℕ) (hb : b.val = a.val + n)
    (hs : ∀ (i : Usize) it it' (v : alloc.vec.Vec T), a.val ≤ i.val → i.val < a.val + n → nextOf it = ok (some i, it') →
      v.val.length ≤ n → body (it, v) ⦃ r => ∃ y v', r = cont (it', v') ∧ v'.val = v.val ++ [y] ∧ rd y = f i.val ⦄)
    (hd : ∀ it it' v, nextOf it = ok (none, it') → body (it, v) ⦃ r => r = done v ⦄) :
    loop body (⟨a, b⟩, alloc.vec.Vec.new T) ⦃ r => r.val.map rd = (List.range' a.val n).map f ⦄ := by
  refine spec_mono (fold_loop body (fun v => v.val.map rd) (fun acc j => acc ++ [f j])
    (fun j v => v.val.length = j - a.val) a b _ (by omega) (by simp) ?_ hd) ?_
  · intro i it it' v h1 h2 e h
    refine spec_mono (hs i it it' v h1 (by omega) e (by omega)) ?_
    rintro _ ⟨y, v', rfl, e1, e2⟩
    exact ⟨_, rfl, by simp [e1, e2], by simp [e1, h]; omega⟩
  · rintro r ⟨h1, -⟩
    rw [show b.val - a.val = n by omega] at h1
    rw [h1, foldl_snoc_range']; simp

theorem lives_spec (h : GroupIs grp g) (rs : Strings) : coordinator.lives grp rs ⦃ r => bytes r.val = lives g (owned rs.val) ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold coordinator.lives coordinator.lives_loop
  refine spec_mono (flat_loop _ (fun l => if (owned rs.val)[l]!.length = 64 then (owned rs.val)[l]! else zeros 64) 64 0#usize grp.n
    g.n _ (by simpa using hn) ?_ ?_) fun r hr => by rw [hr.1, lives, List.range_eq_range']; rfl
  · intro i it it' v _ hi e hv
    rw [new_val, List.length_nil] at hv
    unfold coordinator.lives_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift]
    split
    · simp only [sget rs rfl (show i.val < _ by scalar_tac), bind_tc_ok]
      rw [owned_get, bytes_length]
      split
      · have c : (rs.val[i.val]!).val.length = 64 := by scalar_tac
        apply spec_bind (dext v _ (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos c, b1], by omega⟩
      · apply spec_bind (aext 64 v _ (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac), b1, bytes_zeros']; rfl, by omega⟩
    · apply spec_bind (aext 64 v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [owned_out (by scalar_tac), b1, bytes_zeros']; rfl, by omega⟩
  · intro it it' v e
    unfold coordinator.lives_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem tags_for_spec (h : GroupIs grp g) (rs : Strings) (l : Usize) (hl : l.val < g.n) : coordinator.tags_for grp rs l ⦃ r =>
    bytes r.val = (List.range g.n).flatMap fun i =>
      if (owned rs.val)[i]!.length = 32 * g.n then cut (owned rs.val)[i]! (32 * l.val) 32 else zeros 32 ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  obtain ⟨a, ea, ha⟩ := times _ 32 grp.n (by omega) tag_val
  obtain ⟨b, eb, hb⟩ := times _ 32 l (by omega) tag_val
  obtain ⟨c, ec, hc⟩ := more l (by omega)
  obtain ⟨d, ed, hd⟩ := times _ 32 c (by omega) tag_val
  unfold coordinator.tags_for coordinator.tags_for_loop
  refine spec_mono (flat_loop _ (fun i => if (owned rs.val)[i]!.length = 32 * g.n then cut (owned rs.val)[i]! (32 * l.val) 32
    else zeros 32) 32 0#usize grp.n g.n _ (by simpa using hn) ?_ ?_) fun r hr => by rw [hr.1, List.range_eq_range']; rfl
  · intro i it it' v _ hi e hv
    rw [new_val, List.length_nil] at hv
    unfold coordinator.tags_for_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, lift, ea, eb, ec, ed]
    split
    · simp only [sget rs rfl (show i.val < _ by scalar_tac), bind_tc_ok]
      rw [owned_get, bytes_length]
      split
      · have c : (rs.val[i.val]!).val.length = 32 * g.n := by scalar_tac
        apply spec_bind (vrange _ b d 32 (by omega) (by omega))
        rintro s ⟨hs, ls⟩
        apply spec_bind (vext v _ (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos c, b1, hs, bytes_cut, hb], by omega⟩
      · apply spec_bind (aext 32 v _ (by omega))
        rintro v1 ⟨b1, l1⟩
        exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by scalar_tac), b1, bytes_zeros']; rfl, by omega⟩
    · apply spec_bind (aext 32 v _ (by omega))
      rintro v1 ⟨b1, l1⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [owned_out (by scalar_tac), if_neg (by simp; omega), b1, bytes_zeros']; rfl, by omega⟩
  · intro it it' v e
    unfold coordinator.tags_for_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem relay_spec (h : GroupIs grp g) (rs : Strings) : coordinator.relay grp rs ⦃ r => owned r.val = relay g (owned rs.val) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes h.ok
  have big := usize_big
  unfold coordinator.relay coordinator.relay_loop
  refine spec_mono (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) _ 0#usize grp.n g.n (by simpa using h.n) ?_ ?_)
    fun r hr => by rw [relay, List.range_eq_range' (n := g.n)]; exact hr
  · intro i it it' v _ hi e hv
    unfold coordinator.relay_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (tags_for_spec h rs i (by simpa using hi))
    intro y hy
    apply spec_bind (vpush v y (by omega))
    rintro v1 ⟨b1, -⟩
    exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [hy, List.range_eq_range']⟩
  · intro it it' v e
    unfold coordinator.relay_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem key_at_spec (i l : Usize) (i1 : 1 ≤ i.val) (i2 : i.val ≤ 128) (l1 : 1 ≤ l.val) (hne : i.val ≠ l.val) :
    coordinator.key_at i l ⦃ a => a.val = 1568 * if i.val < l.val then i.val - 1 else i.val - 2 ⦄ := by
  have big := usize_big
  have he := ek_val
  unfold coordinator.key_at
  split
  · step as ⟨j, hj⟩
    exact spec_mono (umul _ j (by rw [he]; omega)) fun r hr => by rw [hr, he, if_pos (by scalar_tac), hj]
  · step as ⟨j, hj⟩
    exact spec_mono (umul _ j (by rw [he]; omega)) fun r hr => by rw [hr, he, if_neg (by scalar_tac), hj]

theorem admitted_spec [X : Ext] (U : Under X O grp g) (sid : A64) (l : Usize) (join : Slice U8) (l1 : 1 ≤ l.val) (l2 : l.val ≤ g.n) :
    coordinator.admit grp sid l join ⦃ r => bytes r.val = admitted O g (bytes sid.val) l.val (bytes join.val) ⦄ := by
  obtain ⟨s1, s2, -, -, -, -, -, s8⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have big := usize_big
  have he := ek_val
  have cl := small_cast8 l (by omega)
  generalize hS : admitted O g _ _ _ = S
  unfold admitted at hS
  dsimp only at hS
  unfold coordinator.admit coordinator.admit_loop
  simp only [lift, bind_tc_ok]
  step as ⟨i, hi⟩
  apply spec_bind (umul _ i (by rw [he]; omega))
  intro e he'
  rw [he, hi, hn] at he'
  apply spec_bind (sig_len_spec U.group)
  intro sl hsl
  step as ⟨i3, hi3⟩
  split
  · exact (spec_ok _).2 (no hS fun c => by have := c.1; rw [bytes_length] at this; scalar_tac)
  have hl : join.val.length = 1568 * (g.n - 1) + g.sigLen := by scalar_tac
  step as ⟨i4, hi4⟩
  let I (k : ℕ) (s : alloc.vec.Vec U8 × Bool) : Prop := bytes s.1.val = (List.range' 1 k).flatMap (fun i =>
    if i = l.val then zeros 64 else keyDig O (keyIn (bytes join.val) i l.val)) ∧ s.1.val.length = 64 * k ∧
    (s.2 = true ↔ ∀ i ∈ List.range' 1 k, i ≠ l.val → O.kemValid (keyIn (bytes join.val) i l.val) = true)
  apply spec_bind (party_loop _ I (I g.n) g.n i4 (_, true) (by omega) ⟨rfl, rfl, by simp⟩ ?_ ?_)
  · rintro ⟨ds, valid⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [uncurry_apply_pair]
    apply spec_bind (label_join_spec U.runs sid _ _ U.wide (by rw [deref_val]; omega))
    intro d hd
    split
    swap
    · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (h3.2 c.2.1))
    apply spec_bind (list_key_spec U.group _ (by omega) (by omega))
    intro k hk
    apply spec_bind (sfrom join e (by omega))
    rintro s ⟨hs, -⟩
    apply spec_bind (verify_spec U.runs _ k _ _ s (by rw [alen]; decide))
    intro b hb
    rw [U.group.set, hk, join_label, to_slice_val, hd, cl, deref_val, h1, hs, bytes_drop, he'] at hb
    split
    · exact (spec_ok _).2 (h1.trans (yes hS ⟨by rw [bytes_length, hl], h3.1 ‹_›, hb.symm.trans ‹_›⟩).symm)
    · exact (spec_ok _).2 (no hS fun c => ‹¬ b = true› (hb.trans c.2.2))
  · rintro j k it it' ⟨ds, valid⟩ hj hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    unfold coordinator.admit_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, lift]
    split
    · have c : k + 1 = l.val := by scalar_tac
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · rw [b1, upto_succ, List.flatMap_append, h1, List.flatMap_singleton, if_pos c, bytes_zeros']; rfl
      · rw [h3, upto_succ]; simp [or_imp, forall_and, c]
    · have c : k + 1 ≠ l.val := by scalar_tac
      apply spec_bind (key_at_spec j l (by omega) (by omega) l1 (by omega))
      intro a ha
      have hb : a.val + 1568 ≤ join.val.length := by rw [ha]; split <;> omega
      obtain ⟨b, eb, hb'⟩ := spec_imp_exists (uadd a shape.EK_LEN (by have : join.val.length ≤ Usize.max := join.property; omega))
      obtain ⟨s, es, hs, -⟩ := spec_imp_exists (srange join a b 1568 (by omega) (by omega))
      have ks : bytes s.val = keyIn (bytes join.val) (k + 1) l.val := by rw [hs, bytes_cut, ha, hj]; rfl
      simp only [eb, es, bind_tc_ok, ext.valid_key, U.runs.valid, ks]
      refine spec_bind (Pₘ := fun v : Bool => v = true ↔ valid = true ∧ O.kemValid (keyIn (bytes join.val) (k + 1) l.val) = true) ?_ ?_
      · split <;> exact (spec_ok _).2 (by simp [*])
      intro v1 hv1
      apply spec_bind (label_key_spec U.runs s)
      intro d hd
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, n1⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; omega, ?_⟩
      · rw [b1, upto_succ, List.flatMap_append, h1, List.flatMap_singleton, if_neg c, hd, ks]
      · rw [hv1, h3, upto_succ]; simp [or_imp, forall_and, c]
  · rintro it it' ⟨ds, valid⟩ e' h
    unfold coordinator.admit_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.RangeKeys
