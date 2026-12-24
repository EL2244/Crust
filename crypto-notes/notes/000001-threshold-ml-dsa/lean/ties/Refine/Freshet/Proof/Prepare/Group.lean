import Refine.Freshet.Statement.Prepare.Claims
import Refine.Freshet.Proof.Table
import Refine.Freshet.Proof.Members.Lists
/-! # shape.rs: the group, and shapes on any values -/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare
open Refine.Nilas (label first field Within modQ modB IsMat Small intVec weights Words WordsK bodyBytes padBytes byteList)
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives Moves Replies A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack packedLen lagrange points numbers blend inner addVals subVals seedBytes SeedsFit)
variable {O : Oracles} {g : Group} {grp : shape.Group} {sh : Shape}
open Refine.RangeKeys (sget vpush push_loop q_val packed_spec)
open Refine.Nilas (branch_ok branch_err residual_eq)

abbrev A98 := Std.Array U8 98#usize
/-- The sizes of a shape that fits, as numbers. -/
theorem Shape.Fits.sizes (h : sh.Fits g) (hs : g.s.Ok) : 1 ≤ sh.views ∧ sh.views ≤ 16384 ∧ 1 ≤ sh.span ∧ sh.span ≤ 1024 ∧
    1 ≤ sh.keys ∧ sh.keys ≤ 16 ∧ sh.keys ≤ sh.keyLots ∧ sh.keyLots ≤ 16384 ∧ 1 ≤ sh.kept g ∧ sh.kept g ≤ 8192 ∧
    sh.lots g < 2 ^ 15 ∧ sh.spares < 2 ^ 15 ∧ sh.keys + sh.spares + sh.kept g = sh.lots g ∧ sh.low g < 2 ^ 21 ∧ sh.high g < 2 ^ 25 ∧
    keyCount g.s sh.first sh.views sh.span = .ok sh.keys := by
  obtain ⟨⟨k, hk⟩, -, -, h1, h2⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := keyCount_ok hk
  have z := hs.sizes
  have ek : sh.keys = k := a5.symm
  have e1 : sh.keyLots = k + k * sh.spareKeys := by rw [Shape.keyLots, ek, Nat.mul_add, Nat.mul_one]
  have b1 : k * sh.spareKeys ≤ 16 * 1023 := Nat.mul_le_mul a7 (by omega)
  have lo : 1 ≤ sh.kept g := by
    rw [Shape.kept, Nat.le_div_iff_mul_le (by omega)]
    have := Nat.mul_le_mul_right (g.s.f + 1) a1
    omega
  have hi : sh.kept g ≤ 8192 := by
    rw [Shape.kept, Nat.div_le_iff_le_mul_add_pred (by omega)]
    have := Nat.mul_le_mul_right (g.s.f + 1) (show sh.views ≤ 16384 by omega)
    omega
  have e2 : sh.lots g = sh.keyLots + sh.kept g + sh.spareNonces := rfl
  have e3 : sh.spares = k * sh.spareKeys + sh.spareNonces := by rw [Shape.spares, ek]
  have e4 : sh.low g = 17 * sh.lots g + 17 * sh.keyLots + 17 + 36 * sh.views + 16 := rfl
  have b2 : g.s.width * sh.lots g ≤ 768 * 25599 := Nat.mul_le_mul (by unfold Setting.width; omega) (by omega)
  have e5 : sh.high g = g.s.width * sh.lots g + 10 := rfl
  refine ⟨a1, by omega, a2, by omega, by omega, by omega, by omega, by omega, lo, hi, by omega, by omega, by omega, by omega,
    by omega, by rw [ek, hk]⟩
theorem Group.sizes (hs : g.s.Ok) : g.scores ≤ 1158 ∧ g.scoresAt ≤ 14464 ∧ g.headerLen < 2 ^ 15 ∧ 256 ≤ g.s.width ∧ g.s.width ≤ 768 := by
  have z := hs.sizes
  have := hs.2
  simp only [Group.scores, Group.scoresAt, Group.headerLen, Group.rootsAt, Setting.width, packedLen]
  omega
theorem Group.followers_mem (hs : g.s.Ok) {i : ℕ} (_hi : i ∈ g.s.parties) :
    (g.followers i).length = g.s.f ∧ (g.followers i).Nodup ∧ g.followers i ⊆ g.s.parties := by
  have z := hs.sizes
  refine ⟨by simp [Group.followers], List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range, fun l hl => ?_⟩
  · rw [List.mem_range] at ha hb
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' i (Nat.succ.inj e)) (by omega) (by omega)
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    have := Nat.mod_lt (i + j) (show 0 < g.s.n by omega)
    exact mem_parties.2 ⟨by omega, by omega⟩

theorem seed_val : shape.SEED.val = 17 := by unfold shape.SEED; rfl
theorem leaf_len : shape.LEAF_LEN.val = 48 := by unfold shape.LEAF_LEN; rfl
theorem low_tests : shape.LOW_TESTS.val = 16 := by unfold shape.LOW_TESTS; rfl
theorem high_tests : shape.HIGH_TESTS.val = 10 := by unfold shape.HIGH_TESTS; rfl
theorem kem_len : shape.KEM_LEN.val = 1568 := by unfold shape.KEM_LEN; rfl
theorem opening_len : shape.OPENING_LEN.val = 48 := by unfold shape.OPENING_LEN; rfl
theorem view_len : shape.VIEW ⦃ n => n.val = 36 ⦄ := by
  have := locks_len
  unfold shape.VIEW
  step*
theorem seal_len : shape.SEAL_LEN ⦃ n => n.val = 7219 ⦄ := by
  unfold shape.SEAL_LEN shape.ONCE_LEN
  step*
theorem body_len (b : U32) (h1 : 1 ≤ b.val) (h : b.val ≤ 23) : nilas.vector.packed_len nilas.suite.K b ⦃ n => n.val = 192 * b.val ⦄ := by
  have big := usize_big
  rw [Refine.Nilas.K_val]
  exact Refine.Nilas.packed_len_spec _ _ h1 (by simp; omega)
theorem key_body_len : shape.KEY_BODY_LEN ⦃ n => n.val = 4416 ⦄ := by
  have hQ : nilas.vector.Q_BITS.val = 23 := by unfold nilas.vector.Q_BITS; rfl
  unfold shape.KEY_BODY_LEN
  exact spec_mono (body_len _ (by omega) (by omega)) fun r hr => by rw [hr, hQ]

@[step] theorem mark_spec (h : GroupIs grp g) : shape.Group.«name» grp ⦃ r => bytes r.val = g.mark ⦄ := by
  have l1 : grp.basis.rho.val.length = 32 := grp.basis.rho.property
  have l2 : grp.members.hash.val.length = 64 := grp.members.hash.property
  unfold shape.Group.«name»
  step*
  have e : (index_mut_back1 s5).val = grp.basis.rho.val ++ grp.members.hash.val := by
    rw [s3_post2, s_post2, s5_post, s4_post, s2_post, s1_post]
    simp [List.setSlice!, l1, l2, List.take_of_length_le l1.le, List.take_of_length_le l2.le]
  rw [e, bytes_append, Group.mark, ← h.rho, ← h.members, ← Refine.Nilas.bytes32]
  rfl
@[step] theorem roots_at_spec (h : GroupIs grp g) : grp.roots_at ⦃ r => r.val = g.rootsAt ⦄ := by
  have := h.setting.ok.2; have := h.setting.n
  unfold shape.Group.roots_at Group.rootsAt
  step*
@[step] theorem scores_at_spec (h : GroupIs grp g) : grp.scores_at ⦃ r => r.val = g.scoresAt ⦄ := by
  have := h.setting.ok.2; have := h.setting.n; have := leaf_len
  have : g.rootsAt = 128 + 64 * g.s.n := rfl
  unfold shape.Group.scores_at Group.scoresAt
  step*
@[step] theorem scores_spec (h : GroupIs grp g) : grp.scores ⦃ r => r.val = g.scores ⦄ := by
  have := h.setting.ok.sizes; have := h.setting.f; have := h.setting.degree; have := low_tests; have := high_tests
  unfold shape.Group.scores Group.scores
  step*
@[step] theorem header_len_spec (h : GroupIs grp g) : grp.header_len ⦃ r => r.val = g.headerLen ⦄ := by
  have := Group.sizes h.setting.ok
  have big := usize_big
  have : g.headerLen = g.scoresAt + packedLen g.scores := rfl
  unfold shape.Group.header_len
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with packed_spec as ⟨c, hc⟩
  rw [hb] at hc
  step*
@[step] theorem width_spec (h : GroupIs grp g) : grp.width ⦃ r => r.val = g.s.width ⦄ := by
  have := h.setting.ok.sizes; have := h.setting.groups
  unfold shape.Group.width Setting.width
  step*
@[step] theorem shown_join_len_spec (h : GroupIs grp g) : grp.shown_join_len ⦃ r => r.val = g.shownJoinLen ⦄ := by
  have := h.setting.ok.2; have := h.setting.n; have := kem_len; have := sig_len
  unfold shape.Group.shown_join_len Group.shownJoinLen
  step*
@[step] theorem rising_spec (h : GroupIs grp g) (S : Slice U8) : grp.rising S ⦃ b => b = true ↔ g.s.Rising (nats S.val) ⦄ := by
  unfold shape.Group.rising shape.Group.rising_loop
  refine index_loop _ (fun k (y : shape.Group × Bool × U8) => y.1 = grp ∧ y.2.2.val = ((nats S.val).take k).getLastD 0 ∧
    (y.2.1 = true ↔ g.s.Rising ((nats S.val).take k))) _ 0#usize S.len _ (by simp)
    (by simp [Setting.Rising, Refine.Nilas.Rising]) ?_ ?_
  · rintro i it it' ⟨y, good, last⟩ hi e ⟨h0, h2, h3⟩
    have hi : i.val < S.val.length := by simpa using hi
    dsimp only at h0 h2 h3
    subst h0
    unfold shape.Group.rising_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, sget S rfl hi, lift]
    rw [Refine.Nilas.nats_take_succ _ _ hi, List.getLastD_concat, Setting.Rising, Refine.Nilas.rising_concat, ← h2,
      ← getElem!_pos S.val i.val hi, ← h.setting.n]
    generalize S.val[i.val]! = c
    rw [Setting.Rising, ← h.setting.n] at h3
    have ec : (UScalar.cast .Usize c).val = c.val := by simp
    rw [← h3]
    split_ifs <;> simp only [bind_tc_ok, uncurry_apply_pair] <;> exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, by simp; scalar_tac⟩
  · rintro it it' ⟨_, good, last⟩ e ⟨rfl, -, h3⟩
    unfold shape.Group.rising_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h3
    exact (spec_ok _).2 ⟨_, rfl, h3⟩
theorem followed_spec (h : GroupIs grp g) (v : alloc.vec.Vec U32) (i : Usize) (hi : i.val ∈ g.s.parties) (hv : Red v.val)
    (hl : v.val.length ≤ 5) : grp.followed v i ⦃ r => Red r.val ∧ nats r.val = nats v.val ++ g.followers i.val ⦄ := by
  have z := h.setting.ok.sizes
  have := h.setting.ok.2
  have hn := h.setting.n
  have hf := h.setting.f
  have big := usize_big
  rw [mem_parties] at hi
  unfold shape.Group.followed shape.Group.followed_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec U32) =>
    Red u.val ∧ nats u.val = nats v.val ++ (List.range k).map (fun j => (i.val + j) % g.s.n + 1)) _ _ _ _ (by simp)
    ⟨hv, by simp⟩ ?_ ?_
  · rintro j it it' u hj e ⟨h2, h1⟩
    have lv : u.val.length = v.val.length + j.val := by simpa using congrArg List.length h1
    simp only [shape.Group.followed_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have : y.val < g.s.n := by rw [hy, hn]; exact Nat.mod_lt _ (by omega)
    step as ⟨z, hz⟩
    step as ⟨c, hc⟩
    have ec : c.val = z.val := by scalar_tac
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hv']
      exact h2.append fun w hw => by rw [List.mem_singleton.1 hw, ec, q_val]; omega
    · rw [hv', nats_append, h1, List.range_succ, List.map_append]
      simp [nats, ec, hz, hy, hx, hn]
  · rintro it it' u e ⟨h1, h2⟩
    simp only [shape.Group.followed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, by rw [h2, hf]; rfl⟩
@[step] theorem low_base_spec (h : GroupIs grp g) (i : Usize) (hi : i.val ∈ g.s.parties) : grp.low_base i ⦃ r =>
    Red r.val ∧ nats r.val = 0 :: g.followers i.val ∧ fq r.val = g.lowBase i.val ∧ r.val.length = g.s.f + 1 ⦄ := by
  unfold shape.Group.low_base
  apply spec_bind (Refine.RangeKeys.vfill _ _ _ rfl)
  intro p hp
  refine spec_mono (followed_spec h p i hi (by simp [hp, Red, q_val]) (by simp [hp])) fun r ⟨h1, h2⟩ => ?_
  have e : nats r.val = 0 :: g.followers i.val := by rw [h2, hp]; rfl
  refine ⟨h1, e, by rw [Refine.RangeKeys.fq_eq_points, e]; simp [Group.lowBase, points], ?_⟩
  simpa [Group.followers] using congrArg List.length e
@[step] theorem high_base_spec (h : GroupIs grp g) (i : Usize) (hi : i.val ∈ g.s.parties) : grp.high_base i ⦃ r =>
    Red r.val ∧ fq r.val = g.highBase i.val ∧ r.val.length = g.s.degree + 1 ⦄ := by
  have z := h.setting.ok.sizes
  have hs := h.setting.slots
  have big := usize_big
  unfold shape.Group.high_base shape.Group.high_base_loop
  apply spec_bind (push_loop _ (fun u (y : U32) => y.val < q ∧ (y.val : Fq) = slot u) grp.setting.slots _ rfl ?_ ?_)
  · rintro p ⟨l1, l2⟩
    refine spec_mono (followed_spec h p i hi (Refine.RangeKeys.red_of_get fun u hu => (l2 u (l1 ▸ hu)).1) (by omega))
      fun r ⟨h1, h2⟩ => ⟨h1, ?_, ?_⟩
    · rw [Refine.RangeKeys.fq_eq_points, h2, points, List.map_append, ← points, ← Refine.RangeKeys.fq_eq_points,
        Refine.RangeKeys.fq_eq_map l1 fun u hu => (l2 u hu).2, hs]
      rfl
    · have := congrArg List.length h2
      simp [Group.followers] at this
      omega
  · intro u it it' v hu e hv
    simp only [shape.Group.high_base_loop.body, e, bind_tc_ok]
    apply spec_bind (slot_spec h.setting u (by omega)); intro y hy
    apply spec_bind (vpush _ _ (by omega)); intro v' hv'
    exact (spec_ok _).2 ⟨y, v', hy, hv'.1, rfl⟩
  · intro it it' v e
    simp only [shape.Group.high_base_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
@[step] theorem streams_spec (h : GroupIs grp g) (i l : Usize) (hi : i.val ∈ g.s.parties) (hl : l.val ∈ g.s.parties) :
    grp.streams i l ⦃ b => b = true ↔ g.Streams i.val l.val ⦄ := by
  have := h.setting.ok
  have hn := h.setting.n
  have hf := h.setting.f
  have big := usize_big
  unfold Setting.Ok at this
  rw [mem_parties] at hi hl
  unfold shape.Group.streams Group.Streams
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [← hn, ← hf, ← hx, ← hy, ← hz]
  split <;> exact (spec_ok _).2 (by simp; scalar_tac)
@[step] theorem shape_terms_spec (x : shape.Shape) (keys : alloc.vec.Vec U8) :
    x.terms keys ⦃ τ => termsOf τ = (shapeOf x).terms (bytes keys.val) ∧ τ.note = x.note ∧ τ.keys = keys ⦄ := by
  unfold shape.Shape.terms
  rw [vec_clone, bind_tc_ok]
  exact (spec_ok _).2 ⟨rfl, rfl, rfl⟩
@[step] theorem shape_encode_spec (hw : Wide) (x : shape.Shape) (h : Short x.note.val) :
    x.encode ⦃ r => bytes r.val = (shapeOf x).bytes ∧ r.val.length = 20 + x.note.val.length ⦄ := by
  have w := max_eq hw
  unfold shape.Shape.encode
  simp only [lift, bind_tc_ok]
  step as ⟨τ, t1, t2, t3⟩
  step with terms_encode_spec hw τ (t2 ▸ h) (by rw [t3]; simp [Short]) as ⟨o, ho, lo⟩
  rw [t2, t3, Refine.RangeKeys.new_val, List.length_nil] at lo
  unfold Short at h
  step with put_array as ⟨o1, ho1, lo1⟩
  step with put_array as ⟨o2, ho2, lo2⟩
  step with vpush as ⟨o3, ho3, lo3⟩
  have c1 : (UScalar.cast .U16 x.spare_nonces).val = x.spare_nonces.val % 256 ^ 2 := by simp
  have c2 : (UScalar.cast .U16 x.spare_keys).val = x.spare_keys.val % 256 ^ 2 := by simp
  refine ⟨?_, by omega⟩
  rw [ho3, bytes_append, ho2, ho1, ho, t1, u16_to_be, u16_to_be, c1, c2, be_mod, be_mod, bytes_cons, bytes_nil, ← le_one]
  rfl
theorem On.at {X : Ext} {O : Oracles} (U : On X O grp g) : At X O grp g := ⟨U.wide, U.runs, U.group⟩
@[step] theorem shape_fits_spec (hw : Wide) (h : GroupIs grp g) (x : shape.Shape) :
    x.fits grp ⦃ r => r = if g.m.Fit g.s ∧ (shapeOf x).Fits g then .Ok () else .Err .Malformed ⦄ := by
  unfold shape.Shape.fits Shape.Fits
  step with count_spec hw h.setting as ⟨r, hr⟩
  simp only [shapeOf, bytes_length, fit_eq h.setting, h.members]
  rcases r with k | k
  · have hk : keyCount g.s x.first.val x.views.val x.span.val = .ok k.val := hr.1
    have e : bytes x.note.val ≠ [] ↔ x.note.val ≠ [] := by simp [bytes]
    simp only [branch_ok, bind_tc_ok, Refine.RangeKeys.vempty, e, hk, Except.ok.injEq, exists_eq', true_and, decide_eq_true_eq]
    by_cases fit : g.m.Fit g.s
    swap
    · rw [if_neg fit]; exact (spec_ok _).2 (if_neg fun c => fit c.1).symm
    simp only [fit, if_true, true_and]
    split
    · exact (spec_ok _).2 (if_neg fun c => c.1 ‹_›).symm
    split
    · exact (spec_ok _).2 (if_neg fun c => by scalar_tac).symm
    split
    · exact (spec_ok _).2 (if_neg fun c => by scalar_tac).symm
    split
    · exact (spec_ok _).2 (if_neg fun c => by scalar_tac).symm
    exact (spec_ok _).2 (if_pos ⟨‹_›, by scalar_tac, by scalar_tac, by scalar_tac⟩).symm
  · have hk : keyCount g.s x.first.val x.views.val x.span.val = .error k := hr
    have : k = .Malformed := by
      unfold keyCount at hk
      split at hk <;> cases hk
      rfl
    simp only [branch_err, bind_tc_ok, residual_eq, hk, this]
    exact (spec_ok _).2 (if_neg fun ⟨_, ⟨_, c⟩, _⟩ => nomatch c).symm
@[step] theorem shape_clone_spec (x : shape.Shape) : shape.Shape.Insts.CoreCloneClone.clone x ⦃ r => r = x ⦄ := by
  unfold shape.Shape.Insts.CoreCloneClone.clone
  simp only [vec_clone, lift, bind_tc_ok]
  exact (spec_ok _).2 rfl

end Refine.Freshet.Prepare
