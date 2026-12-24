import Refine.RangeKeys.Proof.Opening
/-! # The coordinator: from the joins to the requests of round 3 -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem dig_length (lab : String) (x : Bytes) : (dig O lab x).length = 64 := by simp [dig, first]
theorem flatMap_const {α β : Type} (l : List α) (f : α → List β) {m : ℕ} (h : ∀ a ∈ l, (f a).length = m) :
    (l.flatMap f).length = m * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun b hb => h b (by simp [hb]), List.length_cons]; ring
theorem admitted_cases (sid : Bytes) (l : ℕ) (join : Bytes) : admitted O g sid l join = [] ∨
    (admitted O g sid l join).length = 64 * g.n ∧ join.length = 1568 * (g.n - 1) + g.sigLen := by
  unfold admitted
  dsimp only
  split
  · refine Or.inr ⟨?_, by simp [*]⟩
    rw [flatMap_const _ _ (m := 64) fun i _ => by split <;> simp [zeros, keyDig, dig_length]]; simp [Group.parties]
  · exact Or.inl rfl
theorem flatMap_ite {α β : Type} (l : List α) (p : α → Bool) (f : α → List β) :
    (l.filter p).flatMap f = l.flatMap fun a => if p a then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [c, ih]

theorem flags_of_spec (h : GroupIs grp g) (keys : Strings) (hl : keys.val.length = g.n) :
    coordinator.flags_of grp keys ⦃ fl n =>
      bytes fl.val = g.parties.map (fun l => if (owned keys.val)[l - 1]! ≠ [] then (1 : Fin 256) else 0) ∧
      n.val = (g.parties.filter fun l => (owned keys.val)[l - 1]! ≠ []).length ⦄ := by
  obtain ⟨-, s2, -⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  unfold coordinator.flags_of coordinator.flags_of_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Usize) =>
    bytes s.1.val = (List.range' 1 k).map (fun l => if (owned keys.val)[l - 1]! ≠ [] then (1 : Fin 256) else 0) ∧
    s.2.val = ((List.range' 1 k).filter fun l => (owned keys.val)[l - 1]! ≠ []).length) _ 0#usize grp.n _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨fl, n⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have l1 : fl.val.length = i.val := by simpa using congrArg List.length h1
    have l2 : n.val ≤ i.val := h2 ▸ (List.length_filter_le _ _).trans (by simp)
    have ek : (owned keys.val)[i.val + 1 - 1]! = bytes (keys.val[i.val]!).val := owned_get _ _
    unfold coordinator.flags_of_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget keys rfl (show i.val < _ by omega), vempty, decide_eq_true_eq]
    rw [upto_succ, List.map_append, List.filter_append, List.map_singleton, List.length_append, ← h1, ← h2, ek]
    split
    · rename_i c
      apply spec_bind (vpush fl _ (by omega))
      rintro f1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg (by rw [c]; simp), b1, bytes_append]; rfl, by rw [one_no (by rw [ek, c]; simp)]; rfl⟩
    · rename_i c
      apply spec_bind (vpush fl _ (by omega))
      rintro f1 ⟨b1, -⟩
      apply spec_bind (uadd n 1#usize (by scalar_tac))
      intro n1 hn1
      have c' : bytes (keys.val[i.val]!).val ≠ [] := fun z => c (bytes_eq_nil.1 z)
      exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos c', b1, bytes_append]; rfl, by
        rw [one_yes (by rw [ek]; exact decide_eq_true c')]; exact hn1⟩
  · rintro it it' ⟨fl, n⟩ e h'
    unfold coordinator.flags_of_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hn] at h'; exact h'⟩

theorem invite_spec (h : GroupIs grp g) (keys joins : Strings) (flags : Slice U8) (i : Usize) (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.n)
    (hl : keys.val.length = g.n) (hf : flags.val.length = g.n) (hk : ∀ l, 1 ≤ l → l ≤ g.n → (owned keys.val)[l - 1]! ≠ [] →
      (owned keys.val)[l - 1]!.length = 64 * g.n ∧ (owned joins.val)[l - 1]!.length = 1568 * (g.n - 1) + g.sigLen) :
    coordinator.invite grp keys joins flags i ⦃ r => bytes r.val = bytes flags.val ++ g.parties.flatMap fun l =>
      if l ≠ i.val ∧ (owned keys.val)[l - 1]! ≠ [] then (owned keys.val)[l - 1]! ++ keyIn (owned joins.val)[l - 1]! i.val l ++
        (owned joins.val)[l - 1]!.drop (1568 * (g.n - 1)) else [] ⦄ := by
  obtain ⟨s1, s2, -, -, -, -, -, s8⟩ := group_sizes h.ok
  have hn := h.n
  have big := usize_big
  obtain ⟨m, em, hm⟩ := less grp.n (k := g.n - 1) (by omega)
  obtain ⟨z, ez, hz⟩ := times _ 1568 m (by omega) ek_val
  unfold coordinator.invite coordinator.invite_loop
  apply spec_bind (to_vec_spec flags)
  intro v hv
  step as ⟨e, he⟩
  refine spec_mono (flat_loop _ _ 14387 1#usize e g.n v (by scalar_tac) ?_ ?_) fun r hr => by rw [hr.1, hv]; rfl
  · intro l it it' o l1 l2 e' ho
    have l1' : 1 ≤ l.val := by simpa using l1
    have l2' : l.val ≤ g.n := by scalar_tac
    rw [hv, hf] at ho
    obtain ⟨j, ej, hj⟩ := less l (k := l.val - 1) (by omega)
    unfold coordinator.invite_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, em, ez, sget keys hj (by omega), vempty, decide_eq_true_eq]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => c.1 (by scalar_tac), List.append_nil], by omega⟩
    have c1 : l.val ≠ i.val := by scalar_tac
    split
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => c.2 ((owned_get _ _).trans (bytes_eq_nil.2 ‹_›)), List.append_nil], by omega⟩
    have c2 : (owned keys.val)[l.val - 1]! ≠ [] := by rw [owned_get]; exact fun z => ‹¬ _ = []› (bytes_eq_nil.1 z)
    obtain ⟨k1, k2⟩ := hk _ l1' l2' c2
    have lj : l.val - 1 < joins.val.length := by
      by_contra c; rw [owned_out (by omega)] at k2; simp at k2; omega
    rw [if_pos ⟨c1, c2⟩]
    rw [owned_get, bytes_length] at k1 k2
    simp only [sget joins hj lj, bind_tc_ok]
    apply spec_bind (key_at_spec i l i1 (by omega) l1' (Ne.symm c1))
    intro a ha
    have hb : a.val + 1568 ≤ 1568 * (g.n - 1) := by rw [ha]; split <;> omega
    apply spec_bind (dext o _ (by omega))
    rintro o1 ⟨b1, n1⟩
    apply spec_bind (uadd a _ (by rw [ek_val]; omega))
    intro b hb'
    rw [ek_val] at hb'
    apply spec_bind (vrange _ a b 1568 hb' (by omega))
    rintro s ⟨hs, ls⟩
    apply spec_bind (vext o1 s (by omega))
    rintro o2 ⟨b2, n2⟩
    apply spec_bind (vfrom _ z (by omega))
    rintro t ⟨ht, lt⟩
    apply spec_bind (vext o2 t (by omega))
    rintro o3 ⟨b3, n3⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, by omega⟩
    rw [b3, b2, b1, hs, ht, bytes_cut, bytes_drop, ha, hz, hm, owned_get, owned_get, keyIn]
    simp only [List.append_assoc]
  · intro it it' o e'
    unfold coordinator.invite_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

theorem co_new_spec [X : Ext] (U : Under X O grp g) (rs : Strings) (sh : shape.Shape) (τ : nilas.certificate.Terms) (ls : Slice U8)
    (ht : τ.note.val.length ≤ 2 ^ 32) : coordinator.Opened.new grp sh τ ls rs ⦃ r =>
      Gives faultOf (fun y => (coOpenedOf y.1, owned y.2.val)) (fun y => (coOpenedOf y.1).Ok g) r
        (Opened.new O g (shapeOf sh) (terms τ) (bytes ls.val) (owned rs.val)) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  generalize hS : Opened.new O g _ _ _ _ = S
  unfold Opened.new at hS
  dsimp only at hS
  unfold coordinator.Opened.new coordinator.Opened.new_loop0 coordinator.Opened.new_loop1
  simp only [lift, bind_tc_ok]
  apply spec_bind (fits_spec U.group sh)
  intro b hb
  split
  swap
  · exact (spec_ok _).2 (yes hS (Or.inl fun c => ‹¬ _› (hb.2 c)))
  have hf := hb.1 ‹_›
  step as ⟨i1, hi1⟩
  split
  · exact (spec_ok _).2 (yes hS (Or.inr (by rw [bytes_length]; scalar_tac)))
  have hl : ls.val.length = 64 * g.n := by scalar_tac
  replace hS := no hS (by simp [hf, hl])
  apply spec_bind (group_name_spec U.group)
  intro a ha
  apply spec_bind (group_rule_spec U.group)
  rintro ru ⟨hru, lru⟩
  apply spec_bind (encode_spec sh)
  intro a1 ha1
  apply spec_bind (Refine.Nilas.terms_encode_spec τ (by omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs _ _ _ _ _ U.wide (by rw [deref_val]; omega) (by rw [alen]; scalar_tac) (by omega)
    (by rw [deref_val]; omega))
  intro sid hsid
  rw [to_slice_val, ha1, deref_val, deref_val, hru, hv, ha, ← sessionId] at hsid
  rw [← hsid] at hS
  step as ⟨e, he⟩
  apply spec_bind (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val)
    (fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]!) 1#usize e g.n (by scalar_tac) ?_ ?_)
  rotate_left
  · intro l it it' o l1 l2 e' ho
    have l1' : 1 ≤ l.val := by simpa using l1
    have l2' : l.val ≤ g.n := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less l (k := l.val - 1) (by omega)
    unfold coordinator.Opened.new_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej]
    split
    · simp only [sget rs hj (by scalar_tac), bind_tc_ok]
      apply spec_bind (admitted_spec U sid l _ l1' l2')
      intro y hy
      apply spec_bind (vpush o y (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [hy, deref_val, owned_get]⟩
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      refine (spec_ok _).2 ⟨_, _, rfl, b1, ?_⟩
      rw [owned_out (by scalar_tac)]
      exact ((admitted_cases _ _ _).resolve_right fun c => by have := c.2; simp at this; omega).symm
  · intro it it' o e'
    unfold coordinator.Opened.new_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  intro keys hk
  replace hk : owned keys.val = g.parties.map fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]! := hk
  have lk : keys.val.length = g.n := by simpa [Group.parties] using congrArg List.length hk
  have at' : ∀ l, 1 ≤ l → l ≤ g.n → (owned keys.val)[l - 1]! = admitted O g (bytes sid.val) l (owned rs.val)[l - 1]! :=
    fun l l1 l2 => by rw [hk, Group.parties, upto_get _ l1 l2]
  rw [← hk] at hS
  apply spec_bind (flags_of_spec U.group _ (by rwa [deref_val]))
  rintro ⟨fl, n⟩ ⟨f1, f2⟩
  rw [deref_val] at f1 f2
  rw [← f2] at hS
  apply spec_bind (quorum_spec U.group)
  intro qn hq
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  replace hS := no hS (by scalar_tac)
  step as ⟨e2, he2⟩
  apply spec_bind (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) (fun i => if (owned keys.val)[i - 1]! = [] then [] else
    bytes fl.val ++ g.parties.flatMap fun l => if l ≠ i ∧ (owned keys.val)[l - 1]! ≠ [] then (owned keys.val)[l - 1]! ++
      keyIn (owned rs.val)[l - 1]! i l ++ (owned rs.val)[l - 1]!.drop (1568 * (g.n - 1)) else []) 1#usize e2 g.n (by scalar_tac) ?_ ?_)
  · intro qs hqs
    apply spec_bind (group_name_spec U.group)
    intro nm hnm
    apply spec_bind (terms_clone_spec τ)
    rintro _ rfl
    apply spec_bind (to_vec_spec ls)
    intro v1 hv1
    refine (spec_ok _).2 ⟨?_, hf, by simpa [coOpenedOf, terms] using ht, by simp [coOpenedOf, hv1, hl],
      by simp [coOpenedOf, lk], fun k hk' => ?_⟩
    · rw [← hS]
      refine congrArg Except.ok (Prod.ext (by simp only [coOpenedOf, hv1, hnm]) (Eq.trans ?_ hqs.symm))
      refine List.map_congr_left fun i hi => ?_
      have mem : ∀ l ∈ g.parties, l ∈ g.parties.filter (fun l => (owned keys.val)[l - 1]! ≠ []) ↔ (owned keys.val)[l - 1]! ≠ [] :=
        fun l hl => by rw [List.mem_filter, decide_eq_true_eq]; exact and_iff_right hl
      rw [List.filter_filter, flatMap_ite, f1]
      simp only [mem i hi, not_not, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.map_congr_left fun l hl => if_congr (mem l hl) rfl rfl]
    · dsimp only [coOpenedOf] at hk'
      rw [hk] at hk'
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk'
      exact (admitted_cases _ _ _).imp_right (·.1)
  · intro i it it' o l1 l2 e' ho
    have l1' : 1 ≤ i.val := by simpa using l1
    have l2' : i.val ≤ g.n := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.Opened.new_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, vget keys hj (by omega), vempty, decide_eq_true_eq]
    split
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [if_pos ((owned_get _ _).trans (bytes_eq_nil.2 ‹_›))]; rfl⟩
    · apply spec_bind (invite_spec U.group _ rs _ i l1' l2' (by rwa [deref_val])
        (by simpa [Group.parties] using congrArg List.length f1) fun l a b c => by
          rw [deref_val, at' l a b] at c ⊢; exact (admitted_cases _ _ _).resolve_left c)
      intro y hy
      apply spec_bind (vpush o y (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by
        rw [if_neg (by rw [owned_get]; exact fun z => ‹¬ _ = []› (bytes_eq_nil.1 z)), hy, deref_val, deref_val]⟩
  · intro it it' o e'
    unfold coordinator.Opened.new_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

end Refine.RangeKeys
