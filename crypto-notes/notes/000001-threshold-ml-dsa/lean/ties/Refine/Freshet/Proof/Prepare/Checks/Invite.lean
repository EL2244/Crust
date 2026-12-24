import Refine.Freshet.Proof.Prepare.Checks.Relay
/-! # The coordinator: from the joins to the requests of round 3 -/
noncomputable section
namespace Refine.Freshet.Prepare.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.Nilas (byteList)
open Refine.RangeKeys (Wide Gives Moves A32 A64 Strings vidx sidx srange sfrom vrange vto vfrom vmut vget sget vempty vpush get_last
  vfill new_val vext dext aext alen bytes_zeros' uadd umul less more times yes no party_loop upto_succ one_yes one_no upto_get owned_get
  owned_out owned_length owned_snoc bytes_eq_nil upto_eq flat_loop list_loop flatMap_const flatMap_ite bytes_cut bytes_get byte_one
  small_cast8 digest_at_spec digest_from_spec)
open Refine.RangeKeys.Spec (cut zeros packedLen keyIn Fault)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem invite_spec (h : GroupIs grp g) (keys joins : Strings) (flags : Slice U8) (i : Usize) (i1 : 1 ≤ i.val) (i2 : i.val ≤ g.s.n)
    (hl : keys.val.length = g.s.n) (hf : flags.val.length = g.s.n)
    (hb : ∀ l, 1 ≤ l → l ≤ g.s.n → (flags.val[l - 1]! = 1#u8 ↔ (owned keys.val)[l - 1]! ≠ []))
    (hk : ∀ l, 1 ≤ l → l ≤ g.s.n → (owned keys.val)[l - 1]! ≠ [] →
      (owned keys.val)[l - 1]!.length = 64 * g.s.n ∧ (owned joins.val)[l - 1]!.length = 1568 * (g.s.n - 1) + 3309) :
    coordinator.invite grp keys joins flags i ⦃ r => bytes r.val = bytes flags.val ++ g.s.parties.flatMap fun l =>
      if l ≠ i.val ∧ (owned keys.val)[l - 1]! ≠ [] then (owned keys.val)[l - 1]! ++ keyIn (owned joins.val)[l - 1]! i.val l ++
        (owned joins.val)[l - 1]!.drop (1568 * (g.s.n - 1)) else [] ⦄ := by
  obtain ⟨s1, s2⟩ := h.setting.ok
  have hn := h.setting.n
  have big := usize_big
  obtain ⟨m, em, hm⟩ := less grp.setting.n (k := g.s.n - 1) (by omega)
  obtain ⟨z, ez, hz⟩ := times _ 1568 m (by omega) kem_val
  unfold coordinator.invite coordinator.invite_loop
  apply spec_bind (to_vec_spec flags)
  intro v hv
  step as ⟨e, he⟩
  refine spec_mono (flat_loop _ _ 14387 1#usize e g.s.n v (by scalar_tac) ?_ ?_) fun r hr => by rw [hr.1, hv]; rfl
  · intro l it it' o l1 l2 e' ho
    have l1' : 1 ≤ l.val := by simpa using l1
    have l2' : l.val ≤ g.s.n := by scalar_tac
    rw [hv, hf] at ho
    obtain ⟨j, ej, hj⟩ := less l (k := l.val - 1) (by omega)
    unfold coordinator.invite_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, em, ez, sget keys hj (by omega), sget flags hj (by omega)]
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => c.1 (by scalar_tac), List.append_nil], by omega⟩
    have c1 : l.val ≠ i.val := by scalar_tac
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [if_neg fun c => ‹¬ _› ((hb _ l1' l2').2 c.2), List.append_nil], by omega⟩
    have c2 := (hb _ l1' l2').1 ‹_›
    obtain ⟨k1, k2⟩ := hk _ l1' l2' c2
    have lj : l.val - 1 < joins.val.length := inside (by omega)
    rw [if_pos ⟨c1, c2⟩]
    rw [owned_get, bytes_length] at k1 k2
    obtain ⟨a, ea, ha⟩ := spec_imp_exists (key_at_spec i l i1 (by omega) l1' (Ne.symm c1))
    simp only [sget joins hj lj, bind_tc_ok, ea]
    have hb : a.val + 1568 ≤ 1568 * (g.s.n - 1) := by rw [ha]; split <;> omega
    apply spec_bind (dext o _ (by omega))
    rintro o1 ⟨b1, n1⟩
    apply spec_bind (uadd a _ (by rw [kem_val]; omega))
    intro b hb'
    rw [kem_val] at hb'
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

/-- The digests, the flags and the count after the first k joins, where a gives the digests of each party. -/
def Admits (a : ℕ → Bytes) (k : ℕ) (s : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × Usize) : Prop :=
  owned s.1.val = (List.range' 1 k).map a ∧
    bytes s.2.1.val = (List.range' 1 k).map (fun l => if a l ≠ [] then (1 : Fin 256) else 0) ∧
    s.2.2.val = ((List.range' 1 k).filter fun l => a l ≠ []).length
theorem admits_spec [X : Ext] (U : On X O grp g) (rs : Strings) (sid : A64) (e : Usize) (he : e.val = g.s.n + 1) :
    coordinator.Checking.new_loop0 ⟨1#usize, e⟩ grp.setting.n grp.setting.f grp.setting.t grp.setting.slots grp.setting.degree
      grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses grp.members grp.basis rs sid
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) 0#usize ⦃
        Admits (fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]!) g.s.n ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have big := usize_big
  unfold coordinator.Checking.new_loop0
  refine party_loop _ (Admits fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]!) _ g.s.n e _ he ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro l k it it' ⟨keys, fl, n⟩ hl hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have n1 : keys.val.length = k := by simpa using congrArg List.length h1
    have n2 : fl.val.length = k := by simpa using congrArg List.length h2
    have n3 : n.val ≤ k := h3 ▸ (List.length_filter_le _ _).trans (by simp)
    obtain ⟨j, ej, hj⟩ := less l hl
    unfold coordinator.Checking.new_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, lift]
    refine spec_bind (Pₘ := fun v : alloc.vec.Vec (alloc.vec.Vec U8) => ∃ y, v.val = keys.val ++ [y] ∧
      bytes y.val = admitted O g (bytes sid.val) (k + 1) (owned rs.val)[k]!) ?_ ?_
    · split
      · simp only [sget rs hj (by scalar_tac), bind_tc_ok]
        apply spec_bind (admitted_spec U.at sid l _ (by omega) (by omega))
        intro y hy
        exact spec_mono (vpush keys y (by omega)) fun v hv => ⟨y, hv.1, by rw [hy, deref_val, owned_get, hl]⟩
      · refine spec_mono (vpush keys _ (by omega)) fun v hv => ⟨_, hv.1, ?_⟩
        rw [owned_out (by scalar_tac)]
        exact ((admitted_cases _ _ _).resolve_right fun c => by have := c.2; simp at this).symm
    rintro keys1 ⟨y, b1, hy⟩
    have g1 : keys1.val[k]! = y := by rw [b1, get_last _ _ n1.symm]
    simp only [vget keys1 hj (by rw [b1]; simp; omega), bind_tc_ok, vempty, decide_eq_true_eq, g1]
    have k1 : owned keys1.val = (List.range' 1 (k + 1)).map fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]! := by
      rw [b1, owned_snoc, h1, upto_succ, List.map_append, hy]; rfl
    have fin : ∀ (b : U8) (p : Prop) [Decidable p], (p ↔ y.val ≠ []) → b.val = (if p then 1 else 0) → (do
        let flags1 ← fl.push b
        let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) flags1 j
        let present1 ← n + UScalar.cast .Usize i10
        ok (cont (it', keys1, flags1, present1)) : Result (ControlFlow _ (alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8 × Usize))) ⦃ r =>
          ∃ s', r = cont (it', s') ∧ Admits (fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]!) (k + 1) s' ⦄ := by
      intro b p _ hp hb
      have c : admitted O g (bytes sid.val) (k + 1) (owned rs.val)[k + 1 - 1]! ≠ [] ↔ p := by
        rw [hp, Nat.add_one_sub_one, ← hy, Ne, bytes_eq_nil]
      apply spec_bind (vpush fl b (by omega))
      rintro f1 ⟨b2, l2⟩
      simp only [vget f1 hj (by omega), bind_tc_ok, b2, get_last _ _ n2.symm]
      have cv : (UScalar.cast .Usize b).val = b.val := by simp
      apply spec_bind (uadd n _ (by rw [cv, hb]; split <;> omega))
      intro n' hn'
      refine (spec_ok _).2 ⟨_, rfl, k1, ?_, ?_⟩
      · dsimp only
        rw [b2, bytes_append, h2, upto_succ, List.map_append, List.map_singleton, if_congr c rfl rfl]
        refine congrArg _ (congrArg (· :: []) (Fin.ext ?_))
        rw [byte_val, hb]; split <;> rfl
      · dsimp only
        rw [hn', cv, hb, h3, upto_succ, List.filter_append, List.length_append]
        split
        · rw [one_yes (by exact decide_eq_true (c.2 ‹_›))]; rfl
        · rw [one_no (by exact fun z => ‹¬ p› (c.1 (of_decide_eq_true z)))]; rfl
    split
    · exact fin 0#u8 False (by simp [*]) rfl
    · exact fin 1#u8 True (by simp [*]) rfl
  · rintro it it' ⟨keys, fl, n⟩ e' h
    unfold coordinator.Checking.new_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem new_spec [X : Ext] (U : On X O grp g) (rs : Strings) (sh : shape.Shape) (ls : Slice U8) :
    coordinator.Checking.new grp sh ls rs ⦃ r =>
      Gives faultOf (fun y => (checkingOf y.1, owned y.2.val)) (fun y => (checkingOf y.1).Ok g) r
        (Checking.new O g (shapeOf sh) (bytes ls.val) (owned rs.val)) ⦄ := by
  obtain ⟨s1, s2⟩ := U.group.setting.ok
  have hn := U.group.setting.n
  have ht := U.group.setting.t
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  generalize hS : Checking.new O g _ _ _ = S
  unfold Checking.new at hS
  dsimp only at hS
  unfold coordinator.Checking.new coordinator.Checking.new_loop1
  apply spec_bind (shape_fits_spec U.wide U.group sh)
  rintro _ rfl
  simp only [U.fit, true_and]
  by_cases hf : (shapeOf sh).Fits g
  swap
  · simp only [if_neg hf, core.result.Result.is_err, bind_tc_ok, if_true]
    exact (spec_ok _).2 (yes hS (Or.inl hf))
  rw [if_pos hf]
  simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false]
  step as ⟨i1, hi1⟩
  split
  · exact (spec_ok _).2 (yes hS (Or.inr (by rw [bytes_length]; scalar_tac)))
  have hl : ls.val.length = 64 * g.s.n := by scalar_tac
  replace hS := no hS (by simp [hf, hl])
  have ln : sh.note.val.length ≤ 255 := by simpa [shapeOf] using hf.2.2.1
  apply spec_bind (mark_spec U.group)
  intro a ha
  apply spec_bind (shape_encode_spec U.wide sh (by rw [Short]; omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs U.wide _ _ _ (by rw [Short]; omega) (by rw [Short, deref_val]; omega))
  intro sid hsid
  replace hsid := hsid _ (by rw [deref_val, hv])
  rw [ha] at hsid
  rw [← hsid] at hS
  step as ⟨e, he⟩
  apply spec_bind (admits_spec U rs sid e (by omega))
  rintro ⟨keys, fl, n⟩ ⟨hk, f1, f2⟩
  dsimp only at hk f1 f2
  have lk : keys.val.length = g.s.n := by simpa using congrArg List.length hk
  have lf : fl.val.length = g.s.n := by simpa using congrArg List.length f1
  have at' : ∀ l, 1 ≤ l → l ≤ g.s.n → (owned keys.val)[l - 1]! = admitted O g (bytes sid.val) l (owned rs.val)[l - 1]! :=
    fun l l1 l2 => by rw [hk, upto_get _ l1 l2]
  have at2 : ∀ l ∈ g.s.parties, (owned keys.val)[l - 1]! = admitted O g (bytes sid.val) l (owned rs.val)[l - 1]! :=
    fun l h => at' l (mem_parties.1 h).1 (mem_parties.1 h).2
  replace f1 : bytes fl.val = g.s.parties.map fun l => if (owned keys.val)[l - 1]! ≠ [] then (1 : Fin 256) else 0 :=
    f1.trans (List.map_congr_left fun l h => by rw [at2 l h])
  replace f2 : n.val = (g.s.parties.filter fun l => (owned keys.val)[l - 1]! ≠ []).length :=
    f2.trans (congrArg _ (List.filter_congr fun l h => by rw [at2 l h]))
  have fb : ∀ l, 1 ≤ l → l ≤ g.s.n → (fl.val[l - 1]! = 1#u8 ↔ (owned keys.val)[l - 1]! ≠ []) := fun l l1 l2 => by
    rw [← byte_one, ← bytes_get, f1, Setting.parties, upto_get _ l1 l2]
    split
    exacts [iff_of_true rfl ‹_›, iff_of_false (by decide) ‹_›]
  rw [show g.s.parties.map (fun l => admitted O g (bytes sid.val) l (owned rs.val)[l - 1]!) = owned keys.val from hk.symm, ← f2] at hS
  simp only [uncurry_apply_pair]
  split
  · exact (spec_ok _).2 (yes hS (by scalar_tac))
  replace hS := no hS (by scalar_tac)
  step as ⟨e2, he2⟩
  apply spec_bind (list_loop _ (fun v : alloc.vec.Vec U8 => bytes v.val) (fun i => if (owned keys.val)[i - 1]! = [] then [] else
    bytes fl.val ++ g.s.parties.flatMap fun l => if l ≠ i ∧ (owned keys.val)[l - 1]! ≠ [] then (owned keys.val)[l - 1]! ++
      keyIn (owned rs.val)[l - 1]! i l ++ (owned rs.val)[l - 1]!.drop (1568 * (g.s.n - 1)) else []) 1#usize e2 g.s.n (by scalar_tac) ?_ ?_)
  · intro qs hqs
    apply spec_bind (vfill _ _ _ (vec_clone _))
    intro fr hfr
    apply spec_bind (vfill _ _ _ (vec_clone _))
    intro bk hbk
    apply spec_bind (vfill _ _ _ rfl)
    intro ou hou
    apply spec_bind (shape_clone_spec sh)
    rintro _ rfl
    apply spec_bind (to_vec_spec ls)
    intro v1 hv1
    have ofr : owned fr.val = .replicate g.s.n [] := by rw [hfr, owned, List.map_replicate, hn]; rfl
    have obk : owned bk.val = .replicate g.s.n [] := by rw [hbk, owned, List.map_replicate, hn]; rfl
    refine (spec_ok _).2 ⟨?_, hf, by simp [checkingOf, hv1, hl], by simp [checkingOf, lk], fun k hk' => ?_,
      by simp [checkingOf, ofr], by simp [checkingOf, obk, hou, hn], List.nodup_nil, fun i c => ?_⟩
    · rw [← hS]
      refine congrArg Except.ok (Prod.ext (by simp only [checkingOf, hv1, ofr, obk, hou, hn]; rfl) (Eq.trans ?_ hqs.symm))
      refine List.map_congr_left fun i hi => ?_
      have mem : ∀ l ∈ g.s.parties, l ∈ g.s.parties.filter (fun l => (owned keys.val)[l - 1]! ≠ []) ↔ (owned keys.val)[l - 1]! ≠ [] :=
        fun l hl => by rw [List.mem_filter, decide_eq_true_eq]; exact and_iff_right hl
      rw [List.filter_filter, flatMap_ite, f1]
      simp only [mem i hi, not_not, Bool.and_eq_true, decide_eq_true_eq]
      rw [List.map_congr_left fun l hl => if_congr (mem l hl) rfl rfl]
    · dsimp only [checkingOf] at hk'
      rw [hk] at hk'
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hk'
      exact (admitted_cases _ _ _).imp_right (·.1)
    · dsimp only [checkingOf] at c
      rw [ofr] at c
      refine (c ?_).elim
      by_cases z : i < g.s.n
      · simp [z]
      · rw [getElem!_neg _ i (by simpa using z)]; rfl
  · intro i it it' o l1 l2 e' ho
    have l1' : 1 ≤ i.val := by simpa using l1
    have l2' : i.val ≤ g.s.n := by scalar_tac
    obtain ⟨j, ej, hj⟩ := less i (k := i.val - 1) (by omega)
    unfold coordinator.Checking.new_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, ej, vget fl hj (by omega)]
    split
    · apply spec_bind (invite_spec U.group _ rs _ i l1' l2' (by rwa [deref_val]) (by rwa [deref_val])
        (by rw [deref_val, deref_val]; exact fb) fun l a b c => by
          rw [deref_val, at' l a b] at c ⊢; exact (admitted_cases _ _ _).resolve_left c)
      intro y hy
      apply spec_bind (vpush o y (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [if_neg ((fb _ l1' l2').1 ‹_›), hy, deref_val, deref_val]⟩
    · apply spec_bind (vpush o _ (by omega))
      rintro o1 ⟨b1, -⟩
      exact (spec_ok _).2 ⟨_, _, rfl, b1, by rw [if_pos (not_not.1 fun c => ‹¬ _› ((fb _ l1' l2').2 c))]; rfl⟩
  · intro it it' o e'
    unfold coordinator.Checking.new_loop1.body
    simp only [e', bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare.Check
