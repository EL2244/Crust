import Refine.RangeKeys.Proof.Reads
import Refine.RangeKeys.Statement.Unsigned
/-! # Rounds 1 and 2: hello and join -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem hello_spec [X : Ext] (U : Under X O grp g) (seed : A64) (lasting : A32) (me : Usize) :
    keygen.hello grp me seed lasting ⦃ r =>
      Moves id greetedOf (GreetedGood g) r (hello O g me.val (bytes seed.val) (bytes lasting.val)) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  unfold keygen.hello hello
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  split
  · exact (spec_ok _).2 (if_pos (by scalar_tac))
  have hm : 1 ≤ me.val ∧ me.val ≤ g.n := by scalar_tac
  rw [if_neg (not_not.2 hm)]
  simp only [lift, bind_tc_ok, znew, zref]
  apply spec_bind (label_once_seed_spec U.runs seed lasting grp.list.hash (UScalar.cast .U8 me))
  rintro v ⟨hv, hvl⟩
  rw [U.group.h, small_cast8 me (by omega)] at hv
  apply spec_bind (one_time_spec U.runs _ (by simpa using hvl))
  rintro (k | e) hr
  · simp only [Refine.Nilas.branch_ok, bind_tc_ok]
    apply spec_bind (Refine.Nilas.public_key_spec k)
    intro s hs
    apply spec_bind (label_key_spec U.runs s)
    intro life hlife
    apply spec_bind (group_name_spec U.group)
    intro a ha
    apply spec_bind (to_vec_spec _)
    intro v2 h2
    refine (spec_ok _).2 ⟨?_, hm.1, hm.2, hvl⟩
    rw [deref_val, hv] at hr
    simp only [hr.1, greetedOf, h2, to_slice_val, hlife, hs, ha, hv]
    rfl
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    rw [deref_val, hv] at hr
    refine (spec_ok _).2 ?_
    simp only [Gives] at hr ⊢
    simp only [hr]
    rfl

theorem join_label : bytes keygen.JOIN.to_slice.val = label "range-keys/join" := by
  rw [to_slice_val]; unfold keygen.JOIN; decide

theorem join_loop_spec [X : Ext] (U : Under X O grp g) (me e : Usize) (seed sid : A64) (lasting : A32)
    (v : alloc.vec.Vec A64) (hv : v.val = []) (he : e.val = g.n + 1) (hm : me.val ≤ g.n) (sd : ℕ → Bytes)
    (hsd : ∀ i, sd i = dig O "range-keys/kem" (bytes seed.val ++ bytes lasting.val ++ bytes sid.val ++ le 1 me.val ++ le 1 i)) :
    keygen.Greeted.join_unsigned_loop ⟨1#usize, e⟩ me seed lasting sid ⟨v⟩ (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8) ⦃ z reply ds =>
      arrays z.val.val = g.parties.map sd ∧
      bytes reply.val = (g.parties.filter (· ≠ me.val)).flatMap (fun i => O.kemKey (sd i)) ∧ reply.val.length ≤ 1568 * g.n ∧
      bytes ds.val = g.parties.flatMap (fun i => if i = me.val then zeros 64 else keyDig O (O.kemKey (sd i))) ∧
      ds.val.length = 64 * g.n ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have big := usize_big
  unfold keygen.Greeted.join_unsigned_loop
  refine party_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec A64) × alloc.vec.Vec U8 × alloc.vec.Vec U8) =>
    arrays s.1.val.val = (List.range' 1 k).map sd ∧
      bytes s.2.1.val = ((List.range' 1 k).filter (· ≠ me.val)).flatMap (fun i => O.kemKey (sd i)) ∧ s.2.1.val.length ≤ 1568 * k ∧
      bytes s.2.2.val = (List.range' 1 k).flatMap (fun i => if i = me.val then zeros 64 else keyDig O (O.kemKey (sd i))) ∧
      s.2.2.val.length = 64 * k) _ g.n e _ he (by simp [hv, arrays]) ?_ ?_
  · rintro i k it it' ⟨z, reply, ds⟩ hi hk e' ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    have lz : z.val.val.length = k := by simpa using congrArg List.length h1
    unfold keygen.Greeted.join_unsigned_loop.body
    simp only [e', bind_tc_ok, zmut, zref, lift]
    apply spec_bind (label_kem_seed_spec U.runs seed lasting sid _ _)
    intro a ha
    rw [small_cast8 me (by omega), small_cast8 i (by omega), ← hsd, hi] at ha
    apply spec_bind (vpush _ a (by omega))
    rintro v1 ⟨hv1, lv1⟩
    have k1 : arrays v1.val = (List.range' 1 (k + 1)).map sd := by
      rw [hv1, upto_succ, List.map_append, ← h1]; simp [arrays, ha]
    split
    · rename_i c
      have c' : k + 1 = me.val := by rw [← hi, c]
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, l1⟩
      refine (spec_ok _).2 ⟨_, rfl, k1, ?_, by dsimp only; omega, ?_, by dsimp only; omega⟩
      · dsimp only; rw [upto_succ, List.filter_append, h2]; simp [c']
      · dsimp only; rw [b1, bytes_zeros', h4, upto_succ]; simp [c']
    · rename_i c
      have c' : k + 1 ≠ me.val := fun h => c (by scalar_tac)
      step as ⟨i3, h3'⟩
      apply spec_bind (vidx v1 i3 (by omega))
      intro a1 ha1
      have ea : a1 = a := by rw [ha1, hv1, get_last _ _ (by omega)]
      apply spec_bind (U.runs.kemKey a1)
      rintro key ⟨hk1, hk2⟩
      rw [ea, ha] at hk1
      apply spec_bind (label_key_spec U.runs _)
      intro a2 ha2
      apply spec_bind (aext 64 ds _ (by omega))
      rintro d1 ⟨b1, l1⟩
      apply spec_bind (dext reply _ (by omega))
      rintro r1 ⟨b2, l2⟩
      refine (spec_ok _).2 ⟨_, rfl, k1, ?_, by dsimp only; omega, ?_,
        by dsimp only; omega⟩
      · dsimp only; rw [b2, hk1, h2, upto_succ]; simp [List.filter_append, c']
      · dsimp only; rw [b1, ha2, deref_val, hk1, h4, upto_succ]; simp [c']
  · rintro it it' s e' h
    unfold keygen.Greeted.join_unsigned_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem join_unsigned_spec [X : Ext] (U : Under X O grp g) (seed : A64) (lasting : A32) (pub req : Slice U8) (x : keygen.Greeted)
    (sh : shape.Shape) (τ : nilas.certificate.Terms) (hx : Own g x.group (GreetedGood g x)) :
    keygen.Greeted.join_unsigned x grp pub sh τ req seed lasting ⦃ r =>
      Gives id (fun y => (joinedOf y.1, bytes y.2.val)) (fun y => JoinedGood g y.1 ∧ y.2.val.length ≤ 1568 * g.n) r
        ((greetedOf x).joinUnsigned O g (bytes pub.val) (shapeOf sh) (terms τ) (bytes req.val) (bytes seed.val)
          (bytes lasting.val)) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have hn := U.group.n
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  generalize hS : Greeted.joinUnsigned O g _ _ _ _ _ _ _ = S
  unfold Greeted.joinUnsigned at hS
  dsimp only [greetedOf] at hS
  unfold keygen.Greeted.join_unsigned
  apply spec_bind (group_name_spec U.group)
  intro a ha
  simp only [ne_group U.group _ a ha, bind_tc_ok, lift, znew, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (yes hS ‹_›)
  rename_i c0
  replace hS := no hS c0
  obtain ⟨m1, m2, m3⟩ := hx (not_not.1 c0)
  have cm := small_cast8 x.me (by omega)
  apply spec_bind (list_key_spec U.group _ (by omega) (by omega))
  intro s hs
  apply spec_bind (equal_spec U.runs s pub)
  intro b1 hb1
  rw [hs, cm] at hb1
  split
  swap
  · exact (spec_ok _).2 (yes hS fun e => ‹¬ _› (hb1.2 e))
  replace hS := no hS (not_not.2 (hb1.1 ‹_›))
  step as ⟨i2, hi2⟩
  split
  · exact (spec_ok _).2 (yes hS (Or.inl (by rw [bytes_length]; scalar_tac)))
  have hl : req.val.length = 64 * g.n := by scalar_tac
  apply spec_bind (fits_spec U.group sh)
  intro b2 hb2
  split
  swap
  · exact (spec_ok _).2 (yes hS (Or.inr fun e => ‹¬ _› (hb2.2 e)))
  have hf := hb2.1 ‹_›
  replace hS := no hS (by simp [hl, hf])
  apply spec_bind (fit_spec U.group τ)
  intro b3 hb3
  split
  swap
  · exact (spec_ok _).2 (yes hS fun e => ‹¬ _› (hb3.2 e))
  have ht := hb3.1 ‹_›
  have hnote : τ.note.val.length ≤ 255 := by simpa [terms] using ht.2.2
  replace hS := no hS (not_not.2 ht)
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  apply spec_bind (srange req i4 i5 64 (by omega) (by omega))
  rintro s2 ⟨hs2, -⟩
  apply spec_bind (equal_spec U.runs s2 _)
  intro b4 hb4
  rw [hs2, bytes_cut, to_slice_val, hi4, hi3] at hb4
  split
  swap
  · exact (spec_ok _).2 (yes hS fun e => ‹¬ _› (hb4.2 e))
  replace hS := no hS (not_not.2 (hb4.1 ‹_›))
  apply spec_bind (group_rule_spec U.group)
  rintro ru ⟨hru, lru⟩
  apply spec_bind (encode_spec sh)
  intro a1 ha1
  apply spec_bind (Refine.Nilas.terms_encode_spec τ (by omega))
  rintro v ⟨hv, lv⟩
  apply spec_bind (label_session_spec U.runs _ _ _ _ _ U.wide (by rw [deref_val]; omega) (by rw [alen]; scalar_tac) (by omega)
    (by rw [deref_val]; omega))
  intro sid hsid
  rw [to_slice_val, ha1, deref_val, deref_val, hru, hv, not_not.1 c0, ← sessionId] at hsid
  step as ⟨i6, hi6⟩
  apply spec_bind (join_loop_spec U x.me i6 seed sid lasting _ rfl (by omega) m2 _ fun _ => rfl)
  rintro ⟨z, reply, ds⟩ ⟨h1, h2, h3, h4, h5⟩
  rw [hsid] at h1 h2 h4
  have hek : ∀ i ∈ g.parties, (g.parties.map fun i => dig O "range-keys/kem" (bytes seed.val ++ bytes lasting.val ++
      sessionId O g (shapeOf sh) (terms τ) (bytes req.val) ++ le 1 x.me.val ++ le 1 i))[i - 1]! = dig O "range-keys/kem"
      (bytes seed.val ++ bytes lasting.val ++ sessionId O g (shapeOf sh) (terms τ) (bytes req.val) ++ le 1 x.me.val ++ le 1 i) :=
    fun i hi => upto_get _ (mem_upto.1 hi).1 (mem_upto.1 hi).2
  rw [List.flatMap_congr fun i hi => by rw [← hek i (List.mem_of_mem_filter hi)]] at h2
  rw [List.flatMap_congr fun i hi => by rw [← hek i hi]] at h4
  apply spec_bind (terms_clone_spec τ)
  rintro _ rfl
  apply spec_bind (to_vec_spec _)
  intro v2 hv2
  refine (spec_ok _).2 ⟨?_, ⟨m1, m2, hf, hnote, by rw [hv2, hl], by simpa [Group.parties] using congrArg List.length h1, h5, m3⟩, h3⟩
  rw [← hS]
  simp only [joinedOf, h1, h2, h4, hv2, hsid]

theorem to_sign_spec [X : Ext] (U : Under X O grp g) (x : keygen.Joined) (hx : JoinedGood g x) :
    keygen.Joined.to_sign x ⦃ d => bytes d.val = (joinedOf x).toSign O ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  obtain ⟨-, m2, -, -, -, -, lk, -⟩ := hx
  unfold keygen.Joined.to_sign
  simp only [lift, bind_tc_ok]
  refine spec_mono (label_join_spec U.runs x.sid _ _ U.wide (by rw [deref_val]; omega)) fun d hd => ?_
  rw [hd, small_cast8 x.me (by omega), deref_val]
  rfl

theorem join_then (id : Identity) (req rnd : Bytes) (x : Greeted) (sh τ seed lasting) : x.join O g id sh τ req seed lasting rnd = (do
    let y ← x.joinUnsigned O g id.pub sh τ req seed lasting
    let σ ← id.sign O "range-keys/join" (y.1.toSign O) rnd
    pure (y.1, y.2 ++ σ)) := by
  unfold Greeted.join Greeted.joinUnsigned
  dsimp only
  split_ifs <;> rfl

theorem join_spec [X : Ext] (U : Under X O grp g) (seed : A64) (lasting rnd : A32) (req : Slice U8) (x : keygen.Greeted)
    (id' : nilas.certificate.Identity) (sh : shape.Shape) (τ : nilas.certificate.Terms) (hx : Own g x.group (GreetedGood g x)) :
    keygen.Greeted.join x grp id' sh τ req seed lasting rnd ⦃ r =>
      Moves id joinedOf (JoinedGood g) r ((greetedOf x).join O g (identityOf id') (shapeOf sh) (terms τ) (bytes req.val)
        (bytes seed.val) (bytes lasting.val) (bytes rnd.val)) ⦄ := by
  obtain ⟨s1, s2, -⟩ := group_sizes U.group.ok
  have w : 2 ^ 62 ≤ Usize.max := U.wide
  rw [join_then]
  unfold keygen.Greeted.join
  apply spec_bind (Refine.Nilas.public_key_spec id')
  intro s hs
  apply spec_bind (join_unsigned_spec U seed lasting s req x sh τ hx)
  rw [hs, show bytes id'.public.val = (identityOf id').pub from rfl]
  rintro (⟨y, reply⟩ | e) hr
  swap
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    exact (spec_ok _).2 (by rw [show Greeted.joinUnsigned O g _ _ _ _ _ _ _ = _ from hr]; rfl)
  obtain ⟨e1, good, len⟩ := hr
  rw [e1]
  simp only [Refine.Nilas.branch_ok, bind_tc_ok, lift]
  apply spec_bind (to_sign_spec U y good)
  intro a ha
  apply spec_bind (sign_spec U.runs id' _ _ rnd _ join_label (by rw [alen]; scalar_tac) (by decide))
  rw [to_slice_val, ha]
  rintro (σ | e) hr
  · simp only [Refine.Nilas.branch_ok, bind_tc_ok]
    apply spec_bind (dext reply _ (by have := hr.2; dsimp only at this len; omega))
    rintro r1 ⟨b, -⟩
    refine (spec_ok _).2 ⟨?_, good⟩
    show (Identity.sign O _ _ _ _ >>= _) = _
    rw [hr.1]
    exact congrArg (fun z => Except.ok (joinedOf y, z)) b.symm
  · simp only [Refine.Nilas.branch_err, bind_tc_ok, Refine.Nilas.residual_eq]
    refine (spec_ok _).2 ?_
    show (Identity.sign O _ _ _ _ >>= _) = _
    rw [show Identity.sign O _ _ _ _ = _ from hr]
    rfl

end Refine.RangeKeys
