import Refine.Freshet.Proof.Prepare.LabelOn
/-! # label.rs and echo.rs of the preparation -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (alen zref znew empty_val)

variable [X : Ext]
@[step] theorem label_commit_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (a : Usize) (op : Slice U8) (h : Short op.val) :
    label.commit sid i a op ⦃ d y => Within q 6 y.val ∧ (bytes d.val, modQ 6 y.val) = commit O (bytes sid.val) i.val a.val (bytes op.val) ⦄ := by
  unfold label.commit
  simp only [lift, bind_tc_ok]
  apply spec_bind (lot_name_spec i a)
  intro n hn
  apply spec_bind (lot_tail n hn)
  rintro s ⟨e, ls⟩
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, lv⟩
  have e' : bytes sid.val ++ Nilas.le 1 i.val ++ bytes v.deref.val = bytes sid.val ++ lotName i.val a.val ++ bytes op.val := by
    simp [hv, e, lotName, Refine.RangeKeys.nilas_le, empty_val]
  apply spec_bind (Refine.Nilas.pad_mod_q_spec hX.range.nilas _ sid i _ (by
    have := max_eq hw; simp only [alen, deref_val, Short] at *; scalar_tac))
  rintro ⟨d, p⟩ ⟨k1, k2, k3⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  rw [e', show bytes _ = label "freshet/commit" by decide] at k1 k3
  refine (spec_ok _).2 ⟨k2, ?_⟩
  rw [Refine.Nilas.bytes64, k1, k3]; rfl
@[step] theorem label_cover_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (a : Usize) (op : Slice U8) (b : U32) (h : Short op.val) (h1 : 1 ≤ b.val) (hb : b.val ≤ 23) :
    label.cover sid i a op b ⦃ y => Within (2 ^ b.val) 6 y.val ∧ modB b.val 6 y.val = cover O (bytes sid.val) i.val a.val (bytes op.val) b.val ⦄ := by
  unfold label.cover
  simp only [lift, bind_tc_ok]
  apply spec_bind (lot_name_spec i a)
  intro n hn
  apply spec_bind (lot_tail n hn)
  rintro s ⟨e, ls⟩
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, lv⟩
  have e' : bytes sid.val ++ Nilas.le 1 i.val ++ bytes v.deref.val = bytes sid.val ++ lotName i.val a.val ++ bytes op.val := by
    simp [hv, e, lotName, Refine.RangeKeys.nilas_le, empty_val]
  apply spec_bind (Refine.Nilas.pad_bits_spec Refine.RangeKeys.nilas_vectors hX.range.nilas _ sid i _ b (by
    have := max_eq hw; simp only [alen, deref_val, Short] at *; scalar_tac) h1 hb)
  rintro ⟨d, p⟩ ⟨-, k2, k3⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  rw [e', show bytes _ = label "freshet/cover" by decide] at k3
  exact (spec_ok _).2 ⟨k2, k3⟩
@[step] theorem label_draw_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (a : Usize) (seed : Slice U8) (w₁ w₂ : Std.Array I32 6#usize) (h : Short seed.val)
    (h₁ : ∀ m, (weights w₁ m).natAbs ≤ 2 ^ 13) (h₂ : ∀ m, (weights w₂ m).natAbs ≤ 2 ^ 13) :
    label.draw sid i a seed w₁ w₂ ⦃ r => let d := draw O (bytes sid.val) i.val a.val (bytes seed.val) (weights w₁) (weights w₂)
      Small q 5 r.x1.val ∧ Small q 6 r.x2.val ∧ (intVec 5 r.x1.val, intVec 6 r.x2.val) = d.x ∧ bytes r.bytes.val = d.op ∧
        Red r.values.val ∧ r.values.val.length = 17 ∧ fq r.values.val = d.vals ⦄ := by
  have big := usize_big
  have hL : nilas.suite.L.val = 5 := by unfold nilas.suite.L; rfl
  have hK : nilas.suite.K.val = 6 := by unfold nilas.suite.K; rfl
  have hS : shape.SEED.val = 17 := by unfold shape.SEED; rfl
  have hO : shape.OPENING_LEN.val = 48 := by unfold shape.OPENING_LEN; rfl
  have u1 := Refine.Nilas.used_le (weights w₁)
  have u2 := Refine.Nilas.used_le (weights w₂)
  have small : ∀ {w : Fin 6 → ℤ}, (∀ m, (w m).natAbs ≤ 2 ^ 13) → ∀ x b k, (Refine.Nilas.drawn w x b k).natAbs < q :=
    fun hw x b k => (Refine.Nilas.drawn_abs hw x b k).trans_lt (by norm_num [q])
  unfold label.draw
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  apply spec_bind (lot_name_spec i a)
  intro m hm
  apply spec_bind (chain_spec _ _ _ _)
  rintro v ⟨hv, -⟩
  apply spec_bind (Refine.Nilas.length_spec w₁ _ (by rw [hL]; omega))
  intro n₁ e₁
  apply spec_bind (Refine.Nilas.length_spec w₂ _ (by rw [hK]; omega))
  intro n₂ e₂
  rw [hL] at e₁
  rw [hK] at e₂
  step as ⟨n, e⟩
  step as ⟨n', e'⟩
  rw [hO] at e'
  apply spec_bind (g_vals hX _ v.deref n' shape.SEED (lab := "freshet/draw")
    (z := bytes sid.val ++ lotName i.val a.val ++ bytes seed.val) (by decide) (by simp [hv, hm, empty_val]))
  rintro ⟨b, op⟩ ⟨k1, k2, k3, k4⟩
  have lb : b.val.length = n'.val := by simpa using congrArg List.length k1
  apply spec_bind (opening_from_spec _ n (by simp only [deref_val]; omega))
  intro o ho
  apply spec_bind (Refine.Nilas.vector_spec _ 0#usize w₁ _ _ (by simp [hL]) (fun m => (h₁ m).trans (by norm_num))
    (by simp only [deref_val, hL]; scalar_tac))
  rintro x₁ ⟨a1, a2, -⟩
  apply spec_bind (Refine.Nilas.vector_spec _ n₁ w₂ _ _ (by simp [hK]) (fun m => (h₂ m).trans (by norm_num))
    (by simp only [deref_val, hK]; scalar_tac))
  rintro x₂ ⟨b1, b2, -⟩
  apply spec_bind (wipe_bytes v)
  intro _ _
  apply spec_bind (wipe_bytes b)
  intro _ _
  rw [hL, deref_val] at a2
  rw [hK, deref_val] at b2
  have f1 := Array.from_slice_val (Array.repeat 5#usize (Array.repeat 256#usize 0#i32)) x₁ (by simpa using a1)
  have f2 := Array.from_slice_val (Array.repeat 6#usize (Array.repeat 256#usize 0#i32)) x₂ (by simpa using b1)
  refine (spec_ok _).2 ⟨fun j hj => ?_, fun j hj => ?_, ?_, ?_, k2, k3.trans hS, ?_⟩
  · rw [f1, a2 ⟨j, by omega⟩]; exact small h₁ ..
  · rw [f2, b2 ⟨j, by omega⟩]; exact small h₂ ..
  · rw [f1, f2, show intVec 5 x₁.val = _ from funext a2, show intVec 6 x₂.val = _ from funext b2, k1, e', e, e₁, e₂]
    simp [draw]
  · rw [ho, deref_val, k1, e', e, e₁, e₂]
    exact List.take_of_length_le (by simp)
  · rw [k4, hS, e', e, e₁, e₂]; rfl
@[step] theorem label_listed_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i : U8) (a : Usize) (master op : Slice U8) (h : Short master.val) (hl : op.val.length = 48) :
    label.listed sid i a master op ⦃ r => bytes r.val = listed O (bytes sid.val) i.val a.val (bytes master.val) (bytes op.val) ⦄ := by
  have hO : shape.OPENING_LEN.val = 48 := by unfold shape.OPENING_LEN; rfl
  unfold label.listed
  simp only [lift, bind_tc_ok]
  apply spec_bind (lot_name_spec i a)
  intro m hm
  apply spec_bind (label_on_spec hX _ _ _ _ _ _ (lab := "freshet/listed") (z := bytes sid.val ++ lotName i.val a.val ++ bytes master.val)
    (k := 48) rfl (by decide) (by simp [hm, empty_val]))
  rintro z ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  apply spec_bind (opening_from_spec _ _ (by simp [h1]))
  intro o ho
  rw [deref_val, h2, cut_whole] at ho
  have lo : o.val.length = 48 := o.property
  unfold label.listed_loop
  refine index_loop _ (fun k (s : Std.Array U8 48#usize) => ∀ j < 48, s.val[j]! = if j < k then o.val[j]! ^^^ op.val[j]! else o.val[j]!)
    _ 0#usize shape.OPENING_LEN _ (by simp) (by simp) ?_ ?_
  · intro j it it' s hj hn hs
    rw [hO] at hj
    have ls : s.val.length = 48 := s.property
    unfold label.listed_loop.body
    simp only [hn, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨w, hw'⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    have := hs k hk
    rw [hs', Array.set_val_eq]
    by_cases c : k = j.val
    · subst c
      rw [if_neg (by omega)] at this
      rw [if_pos (by omega), ← this, hu, hw']
      simp [ls, hl, hj]
    · rw [show (s.val.set j.val _)[k]! = s.val[k]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)], this]
      split_ifs <;> first | rfl | omega
  · intro it it' s hn hs
    unfold label.listed_loop.body
    simp only [hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, ?_⟩
    have ls : s.val.length = 48 := s.property
    rw [listed, ← ho]
    refine List.ext_getElem (by simp [ls, lo, hl]) fun k k1 k2 => ?_
    have hk : k < 48 := by simpa [ls] using k1
    have := hs k hk
    rw [hO, if_pos hk, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)] at this
    simp only [bytes, List.getElem_map, List.getElem_zipWith, this]
    apply Fin.ext
    simp only [byte_val, UScalar.val_xor, Fin.xor_val]
    exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (by scalar_tac) (by scalar_tac))).symm
omit X in
@[step] theorem label_pair_spec (sid : A64) (i l : U8) : label.pair sid i l ⦃ r => bytes r.val = pair (bytes sid.val) i.val l.val ⦄ := by
  have := sid.property
  unfold label.pair
  simp only [lift, bind_tc_ok]
  step as ⟨t, back, et, lt, eb⟩
  step as ⟨t1, et1⟩
  step as ⟨b3, e3⟩
  step as ⟨b4, e4⟩
  have e2 : (back t1).val = sid.val ++ [0#u8, 0#u8] := by
    rw [eb, et1]; simp [List.setSlice!, this, Array.repeat, List.replicate]
  rw [e4, e3, Array.set_val_eq, Array.set_val_eq, e2]
  simp [this, pair, le_one]
@[step] theorem label_link_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i l : U8) (secret : A32) :
    label.link sid i l secret ⦃ r => bytes r.val = link O (bytes sid.val) i.val l.val (bytes secret.val) ⦄ := by
  unfold label.link
  simp only [lift, bind_tc_ok]
  step as ⟨t, back, et, lt, eb⟩
  step as ⟨a, ha⟩
  have la : a.val.length = 66 := a.property
  step as ⟨t1, et1⟩
  step as ⟨t2, back2, et2, lt2, eb2⟩
  apply spec_bind (label_on_spec hX _ _ _ _ _ _ (lab := "freshet/link") (z := pair (bytes sid.val) i.val l.val ++ bytes secret.val)
    (k := 32) rfl (by decide) (by simp [pair, Array.make, empty_val, le_one]))
  rintro z ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  have lz : t2.length = z.val.deref.length := by rw [lt2]; simp [h1]
  step as ⟨t3, et3⟩
  rw [eb2, eb, et3, et1, link, ← h2, ← ha, ← bytes_append]
  simp [List.setSlice!, la, h1, Array.repeat, List.take_of_length_le la.le, List.take_of_length_le h1.le]
@[step] theorem label_sieve_spec (hX : Runs X O) (hw : Wide) (sid : A64) (i l : U8) (secret : A32) :
    label.sieve sid i l secret ⦃ r => bytes r.val = sieve O (bytes sid.val) i.val l.val (bytes secret.val) ⦄ := by
  unfold label.sieve
  simp only [lift, bind_tc_ok]
  step as ⟨t, back, et, lt, eb⟩
  step as ⟨a, ha⟩
  have la : a.val.length = 66 := a.property
  step as ⟨t1, et1⟩
  step as ⟨t2, back2, et2, lt2, eb2⟩
  apply spec_bind (label_on_spec hX _ _ _ _ _ _ (lab := "freshet/sieve") (z := pair (bytes sid.val) i.val l.val ++ bytes secret.val)
    (k := 32) rfl (by decide) (by simp [pair, Array.make, empty_val, le_one]))
  rintro z ⟨h1, h2⟩
  simp only [zref, bind_tc_ok]
  have lz : t2.length = z.val.deref.length := by rw [lt2]; simp [h1]
  step as ⟨t3, et3⟩
  rw [eb2, eb, et3, et1, sieve, ← h2, ← ha, ← bytes_append]
  simp [List.setSlice!, la, h1, Array.repeat, List.take_of_length_le la.le, List.take_of_length_le h1.le]
@[step] theorem one_time_spec (hX : Runs X O) (seed : Slice U8) (h : seed.val.length = 32) : party.one_time seed ⦃ r =>
    Gives id (fun k => (bytes k.public.val, bytes k.secret.val)) (fun k => k.set = .MlDsa87 ∧ k.public.val.length = 2592) r
      (oneTime O (bytes seed.val)) ⦄ := by
  unfold party.one_time
  apply spec_bind (Refine.Nilas.salt_from_spec seed 0#usize (by simp [h]))
  intro copy hc
  simp only [znew, zref, bind_tc_ok]
  apply spec_bind (Refine.Nilas.from_seed_spec hX.range.nilas mldsa.params.Set.MlDsa87 copy)
  rintro o ⟨ho, hs⟩
  rw [show Refine.Nilas.setNo mldsa.params.Set.MlDsa87 = 87 from rfl, hc,
    show (bytes seed.val).drop (0#usize).val = bytes seed.val from rfl] at ho
  simp only [oneTime, ← ho]
  rcases o with _ | k
  · exact (spec_ok _).2 (by simp [Gives])
  · refine (spec_ok _).2 ⟨rfl, hs k rfl, ?_⟩
    have := hX.range.once _ _ (by rw [← ho]; rfl)
    simpa using this
@[step] theorem links_echo_spec (hX : Runs X O) (hw : Wide) (k : echo.Links) (d : A64) (h : k.out.val.length ≤ 128) :
    k.echo d ⦃ r => bytes r.val = (linksOf k).echo O (bytes d.val) ⦄ := by
  have big := usize_big
  unfold echo.Links.echo echo.Links.echo_loop
  let piece (j : ℕ) : Bytes := if j + 1 = k.me.val then zeros 32 else echoTag O (arrays k.out.val)[j]! (bytes d.val)
  apply spec_bind (index_loop _ (fun j (v : alloc.vec.Vec U8) => v.val.length = 32 * j ∧ bytes v.val = (List.range j).flatMap piece)
    (fun v => bytes v.val = (linksOf k).echo O (bytes d.val)) 0#usize (alloc.vec.Vec.len k.out) _ (by simp) (by simp) ?_ ?_)
  · intro r hr
    apply spec_bind (ct.open_slice_spec _ _)
    intro _ _
    exact (spec_ok _).2 hr
  · rintro j it it' v hj e ⟨hv, hb⟩
    have hj' : j.val < k.out.val.length := by simpa using hj
    unfold echo.Links.echo_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i1, hi1⟩
    split
    · rename_i c
      apply spec_bind (Refine.RangeKeys.aext 32 v _ (by omega))
      rintro t ⟨t1, t2⟩
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [t1, hb, List.range_succ, List.flatMap_append, List.flatMap_singleton, Refine.RangeKeys.bytes_zeros']
      simp only [piece, if_pos (show j.val + 1 = k.me.val by scalar_tac)]
      rfl
    · rename_i c
      step as ⟨o, ho⟩
      step as ⟨a, ha⟩
      apply spec_bind (Refine.RangeKeys.aext 32 v _ (by omega))
      rintro t ⟨t1, t2⟩
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [t1, hb, List.range_succ, List.flatMap_append, List.flatMap_singleton, ha, ho]
      simp only [piece, if_neg (show ¬ j.val + 1 = k.me.val by scalar_tac), Refine.RangeKeys.arrays_get _ _ hj']
  · rintro it it' v e ⟨-, hb⟩
    unfold echo.Links.echo_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hb, Links.echo]; simp only [linksOf, Refine.RangeKeys.arrays_length]; rfl⟩
@[step] theorem links_hold_spec (U : At X O grp g) (k : echo.Links) (d : A64) (tags : Slice U8) {me : ℕ} (h : (linksOf k).Ok g me) :
    k.hold grp d tags ⦃ r => Gives id id (fun _ => True) r ((linksOf k).hold O g (bytes d.val) (bytes tags.val)) ⦄ := by
  obtain ⟨-, -, h4, h5⟩ := h
  simp only [linksOf, Refine.RangeKeys.arrays_length] at h4 h5
  have s2 := U.group.setting.ok.2
  have hn := U.group.setting.n
  have ht := U.group.setting.t
  have hX := U.runs
  have hw := U.wide
  have big := usize_big
  have tl : shape.ECHO_LEN = 32#usize := by unfold shape.ECHO_LEN; rfl
  unfold echo.Links.hold
  simp only [tl]
  step as ⟨i1, hi1⟩
  split
  · exact (spec_ok _).2 (by simp only [Gives, Links.hold, bytes_length]; rw [if_pos (by scalar_tac)]; rfl)
  have c' : tags.val.length = 32 * g.s.n := by scalar_tac
  unfold echo.Links.hold_loop
  let P (j : ℕ) : Bool := j + 1 ≠ k.me.val ∧ k.heard.val[j]! = true ∧
    cut (bytes tags.val) (32 * j) 32 = echoTag O (arrays k.back.val)[j]! (bytes d.val)
  apply spec_bind (index_loop _ (fun j (c : Usize) => c.val = 1 + ((List.range j).filter P).length)
    (fun c => c.val = 1 + ((List.range g.s.n).filter P).length) 0#usize grp.setting.n 1#usize (by simp) (by simp) ?_ ?_)
  · intro count hc
    split
    · exact (spec_ok _).2 ⟨by
        simp only [Links.hold, bytes_length]; rw [if_neg (by omega), if_pos (by show _ ≤ 1 + ((List.range g.s.n).filter P).length; scalar_tac)], trivial⟩
    · exact (spec_ok _).2 (by
        simp only [Gives, Links.hold, bytes_length]; rw [if_neg (by omega), if_neg (by show ¬ _ ≤ 1 + ((List.range g.s.n).filter P).length; scalar_tac)]; rfl)
  · intro j it it' cnt hj e hc
    have hj' : j.val < g.s.n := by rwa [hn] at hj
    have hjb : j.val < k.back.val.length := by omega
    have hle : ((List.range j.val).filter P).length ≤ j.val := (List.length_filter_le _ _).trans (by simp)
    have yes (c : P j.val = true) : ((List.range (j.val + 1)).filter P).length = ((List.range j.val).filter P).length + 1 := by
      simp [List.range_succ, List.filter_append, c]
    have no (c : ¬ P j.val = true) : ((List.range (j.val + 1)).filter P).length = ((List.range j.val).filter P).length := by
      simp [List.range_succ, List.filter_append, c]
    unfold echo.Links.hold_loop.body
    simp only [e, bind_tc_ok, tl, lift]
    step as ⟨a, ha⟩
    step as ⟨v, hv⟩
    step as ⟨i, hi⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [no (by simp only [P, decide_eq_true_eq]; exact fun c => c.1 (by scalar_tac)), hc]⟩
    step as ⟨b0, hb0⟩
    subst hb0
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by rw [no (by simp only [P, decide_eq_true_eq]; exact fun c => ‹¬ _› c.2.1), hc]⟩
    step as ⟨i1', hi1'⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    apply spec_bind (Refine.RangeKeys.srange tags i1' i3 32 (by omega) (by omega))
    rintro s ⟨hs, -⟩
    apply spec_bind (Refine.RangeKeys.equal_spec hX.range _ _)
    intro b hb
    rw [hs, Refine.RangeKeys.bytes_cut, hi1', to_slice_val, hv, ha, ← Refine.RangeKeys.arrays_get _ _ hjb] at hb
    split
    · step as ⟨c1, hc1⟩
      exact ⟨_, rfl, by rw [yes (by simp only [P, decide_eq_true_eq]; exact ⟨by scalar_tac, ‹_›, hb.1 ‹_›⟩), hc1, hc]; rfl⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [no (by simp only [P, decide_eq_true_eq]; exact fun c => ‹¬ b = true› (hb.2 c.2.2)), hc]⟩
  · intro it it' cnt e hc
    unfold echo.Links.hold_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hc⟩

end Refine.Freshet.Prepare
