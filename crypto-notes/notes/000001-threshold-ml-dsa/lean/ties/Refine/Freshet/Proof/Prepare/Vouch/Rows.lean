import Refine.Freshet.Proof.Prepare.Vouch.Sift
import Refine.Freshet.Proof.Prepare.Label
import Refine.Freshet.Proof.Prepare.Values
/-! # The rows of a party outside the base -/
noncomputable section
namespace Refine.Freshet.Prepare.Vouch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical freshet.prepare ControlFlow
open Refine.RangeKeys (fq Red AllRed rowsOf arrays Wide Gives A32 A64 Strings)
open Refine.RangeKeys.Spec (Vals cut pack unpack lagrange points inner subVals)
open Refine.RangeKeys (sidx vidx srange vrange sto vto sfrom vfrom vpush vmut vfill vempty zmut zref znew less times uadd umul
  add_q sub_q fq_get fq_cut fq_drop fq_take fq_length nats_get cut_get rowsOf_row party_loop upto_succ upto_get mem_upto)
variable {O : Oracles} {g : Group} {grp : shape.Group}

theorem wipe_words (v : alloc.vec.Vec U32) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (freshet.zeroize.Zeroize.Blanket freshet.U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  Refine.Nilas.wipe_vec _ (fun _ => ⟨_, rfl⟩) v
theorem words_clone (v : alloc.vec.Vec U32) : alloc.vec.CloneVec.clone core.clone.CloneU32 v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem arrays_at {n : Usize} (l : List (Std.Array U8 n)) {p : ℕ} (h : p < l.length) : (arrays l)[p]! = bytes (l[p]!).val := by
  simp [arrays, h]

variable [X : Ext]
theorem uncover_spec (hX : Runs X O) (hw : Wide) (x : party.Opened) (l : Usize) (c : Slice U8) (h1 : 1 ≤ l.val)
    (hl : l.val ≤ x.links.back.val.length) (hv : x.session.shape.views.val ≤ 16384) (hc : Short c.val) :
    x.uncover l c ⦃ r => Red r.val ∧ (r.val = [] ∨ r.val.length = 36 * x.session.shape.views.val) ∧
      fq r.val = (openedOf x).uncover O l.val (bytes c.val) ⦄ := by
  have big := usize_big
  obtain ⟨i, ei, hi⟩ := less l (k := l.val - 1) (by omega)
  obtain ⟨n, en, hn⟩ := times 36#usize 36 x.session.shape.views (by omega)
  have he := sat_sub c.len 32#usize
  unfold party.Opened.uncover Opened.uncover
  simp only [lift, bind_tc_ok, ei, view_eq, en, Refine.RangeKeys.vget x.links.back hi (by omega)]
  generalize core.num.Usize.saturating_sub c.len 32#usize = e at he ⊢
  have he : e.val = c.val.length - 32 := by simpa using he
  have ek : (openedOf x).links.back[l.val - 1]! = bytes (x.links.back.val[l.val - 1]!).val := arrays_at _ (by omega)
  obtain ⟨b, eb, b1, b2⟩ := spec_imp_exists (sto c e (by omega))
  rw [ek, bytes_length, ← he, ← bytes_take, ← bytes_drop, ← b1, show (openedOf x).session.shape.views = x.session.shape.views.val from rfl, ← hn]
  apply spec_bind (sfrom c e (by omega)); rintro a ⟨a1, -⟩
  simp only [eb, bind_tc_ok]
  apply spec_bind (label_stamp_spec hX hw _ b (by unfold Short at hc ⊢; omega)); intro t ht
  apply spec_bind (Refine.RangeKeys.equal_spec (X := X.toRangeKeys) hX.range a t.to_slice); intro m hm
  rw [to_slice_val, ht, a1] at hm
  rcases m with _ | _
  · rw [if_neg nofun, if_pos (fun c => nomatch hm.2 c)]
    exact (spec_ok _).2 ⟨by simp, .inl rfl, rfl⟩
  rw [if_pos rfl, if_neg (not_not.2 (hm.1 rfl))]
  apply spec_bind (Refine.RangeKeys.get_values_spec b n (by omega))
  rintro (v | k) hv <;> dsimp only at hv ⊢
  · obtain ⟨v1, v2, v3⟩ := hv
    rw [readVals, v1]
    apply spec_bind (label_column_spec hX hw _ v.len); rintro p ⟨p1, p2, p3⟩
    simp only [alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    apply spec_bind (Refine.RangeKeys.sub_values_spec _ p.deref v2 (by simpa using p1) (by rw [deref_val]; exact p2.ge)); rintro s ⟨s1, s2, s3⟩
    apply spec_bind (wipe_words p); intro _ _
    refine (spec_ok _).2 ⟨s1, .inr (s2.trans v3), s3.trans ?_⟩
    rw [deref_val, p3, show v.len.val = (fq v.val).length by simp]
    rfl
  · rw [readVals, hv]
    exact (spec_ok _).2 ⟨by simp, .inl rfl, rfl⟩

/-- What party l counts as having sent. -/
def sentBy (O : Oracles) (x : Opened) (columns : List Bytes) (l : ℕ) : Vals :=
  if l = x.session.me then x.rows[0]! else
    if l ≤ columns.length ∧ x.links.heard[l - 1]! = true then x.uncover O l columns[l - 1]! else []
omit X in
theorem red_set {l : List (alloc.vec.Vec U32)} (h : AllRed l) (i : ℕ) {v : alloc.vec.Vec U32} (hv : Red v.val) : AllRed (l.set i v) :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) (· ▸ hv)
omit X in
theorem set_same {α : Type} [Inhabited α] {l : List α} {k : ℕ} {a : α} (hk : k < l.length) (h : l[k]! = a) : l = l.set k a := by
  rw [← h, getElem!_pos l k hk, List.set_getElem_self]
omit X in
theorem get_set {α : Type} [Inhabited α] (l : List α) {k j : ℕ} (a : α) (hk : k < l.length) :
    (l.set k a)[j]! = if j = k then a else l[j]! := by
  split_ifs with c
  · simp [c, hk]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]

theorem sent_spec (U : On X O grp g) (x : party.Opened) (columns : Strings) (hk : (linksOf x.links).Ok g x.session.me.val)
    (hv : x.session.shape.views.val ≤ 16384) (hr : AllRed x.rows.val.val) (h1 : 1 ≤ x.rows.val.val.length)
    (hl : (rowsOf x.rows.val.val)[0]!.length = 36 * x.session.shape.views.val) (hc : ∀ c ∈ columns.val, Short c.val)
    (e : Usize) (he : e.val = g.s.n + 1) (v : alloc.vec.Vec (alloc.vec.Vec U32))
    (h0 : v.val = .replicate g.s.n (alloc.vec.Vec.new U32)) :
    party.Opened.decode_rows_loop0 x ⟨1#usize, e⟩ x.session.group x.session.me x.session.shape.note x.session.shape.first
      x.session.shape.views x.session.shape.span x.session.shape.spare_nonces x.session.shape.spare_keys x.session.shape.attempt
      x.session.sid x.links x.digests x.sorted x.base x.plan x.digest x.keys x.nonces x.columns x.rows columns ⟨v⟩
      (alloc.vec.Vec.new U32) ⦃ z S => AllRed z.val.val ∧ z.val.val.length = g.s.n ∧
        (∀ j < g.s.n, (rowsOf z.val.val)[j]! = sentBy O (openedOf x) (owned columns.val) (j + 1) ∧
          ((rowsOf z.val.val)[j]! = [] ∨ (rowsOf z.val.val)[j]!.length = 36 * x.session.shape.views.val)) ∧
        nats S.val = g.s.parties.filter (sentBy O (openedOf x) (owned columns.val) · ≠ []) ⦄ := by
  have big := usize_big
  have hn := U.group.setting.ok.2
  obtain ⟨-, -, k1, k2⟩ := hk
  have k1 : x.links.back.val.length = g.s.n := by simpa [linksOf, arrays] using k1
  have k2 : x.links.heard.val.length = g.s.n := k2
  unfold party.Opened.decode_rows_loop0
  generalize hF : sentBy O (openedOf x) (owned columns.val) = F
  refine party_loop _ (fun k (y : echo.Links × zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32)) × alloc.vec.Vec U32) =>
    y.1 = x.links ∧ AllRed y.2.1.val.val ∧ y.2.1.val.val.length = g.s.n ∧
    (∀ j < g.s.n, (rowsOf y.2.1.val.val)[j]! = (if j < k then F (j + 1) else []) ∧
      ((rowsOf y.2.1.val.val)[j]! = [] ∨ (rowsOf y.2.1.val.val)[j]!.length = 36 * x.session.shape.views.val)) ∧
    y.2.2.val.length ≤ k ∧ nats y.2.2.val = (List.range' 1 k).filter (F · ≠ [])) _ g.s.n e _ he ?_ ?_ ?_
  · have : ∀ j < g.s.n, (rowsOf v.val)[j]! = [] := fun j hj => by simp [h0, rowsOf, hj]
    exact ⟨rfl, fun y hy => by rw [List.eq_of_mem_replicate (show y ∈ List.replicate _ _ from h0 ▸ hy)]; simp, by simp [h0],
      fun j hj => ⟨this j hj, .inl (this j hj)⟩, le_rfl, rfl⟩
  · rintro l k it it' ⟨_, z, S⟩ hl' hk e' ⟨rfl, z1, z2, z3, s1, s2⟩
    dsimp only at z1 z2 z3 s1 s2
    obtain ⟨i, ei, hi⟩ := less l hl'
    have z4 : (rowsOf z.val.val).length = g.s.n := by simpa [rowsOf] using z2
    have z5 : (rowsOf z.val.val)[k]! = [] := by rw [(z3 k hk).1, if_neg (lt_irrefl _)]
    unfold party.Opened.decode_rows_loop0.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, zref, zmut, ei]
    refine spec_bind (Pₘ := fun y => y.1 = x.links ∧ y.2.2 = it' ∧ AllRed y.2.1.val.val ∧
      rowsOf y.2.1.val.val = (rowsOf z.val.val).set k (F (k + 1)) ∧
      (F (k + 1) = [] ∨ (F (k + 1)).length = 36 * x.session.shape.views.val)) ?_ ?_
    · have put : ∀ u : alloc.vec.Vec U32, Red u.val → fq u.val = F (k + 1) → alloc.vec.Vec.index_mut
          (core.slice.index.SliceIndexUsizeSlice _) z.val i ⦃ _ back => AllRed (back u).val ∧
            rowsOf (back u).val = (rowsOf z.val.val).set k (F (k + 1)) ⦄ := fun u u1 u2 =>
        spec_mono (vmut z.val i (by omega)) fun ⟨_, back⟩ ⟨_, hb⟩ => by
          show AllRed (back u).val ∧ rowsOf (back u).val = _
          rw [hb, hi, rowsOf, List.map_set, u2]
          exact ⟨red_set z1 _ u1, rfl⟩
      by_cases c : l = x.session.me
      · have eF : F (k + 1) = (rowsOf x.rows.val.val)[0]! := by rw [← hF, sentBy, if_pos (by rw [← hl', c]; rfl)]; rfl
        rw [if_pos c, Refine.RangeKeys.vget x.rows.val (k := 0) rfl h1]
        simp only [bind_tc_ok, words_clone]
        apply spec_bind (put _ (hr.row 0) (by rw [eF, rowsOf_row])); rintro ⟨_, back⟩ ⟨b1, b2⟩
        exact (spec_ok _).2 ⟨rfl, rfl, b1, b2, .inr (eF ▸ hl)⟩
      have c' : k + 1 ≠ (openedOf x).session.me := fun e => c (UScalar.eq_of_val_eq (hl'.trans e))
      rw [if_neg c]
      have lc : (owned columns.val).length = columns.val.length := by simp [owned]
      by_cases d : k + 1 ≤ columns.val.length ∧ x.links.heard.val[k]! = true
      · have eF : F (k + 1) = (openedOf x).uncover O l.val (bytes (columns.val[k]!).val) := by
          rw [← hF, sentBy, if_neg c', if_pos (by rw [lc]; exact d), Refine.RangeKeys.owned_get, hl']; rfl
        rw [if_pos (by scalar_tac), Refine.RangeKeys.vget x.links.heard hi (by omega), bind_tc_ok, if_pos d.2,
          Refine.RangeKeys.sget columns hi (by omega), bind_tc_ok, LawfulMonad.bind_assoc]
        apply spec_bind (uncover_spec U.runs U.wide x l _ (by omega) (by omega) hv
          (by rw [deref_val]; exact hc _ (Refine.QuorumLock.get_mem (by omega))))
        rintro u ⟨u1, u2, u3⟩
        rw [deref_val, ← eF] at u3
        rw [LawfulMonad.bind_assoc]
        apply spec_bind (put u u1 u3); rintro ⟨_, back⟩ ⟨b1, b2⟩
        simp only [uncurry_apply_pair, bind_tc_ok]
        exact (spec_ok _).2 ⟨rfl, rfl, b1, b2, u2.imp (fun e => by rw [← u3, e]; rfl) fun e => by rw [← u3, fq_length, e]⟩
      have eF : F (k + 1) = [] := by rw [← hF, sentBy, if_neg c', if_neg (by rw [lc]; exact d)]
      have fin := (spec_ok (x := (x.links, z, it')) (p := fun y => y.1 = x.links ∧ y.2.2 = it' ∧ AllRed y.2.1.val.val ∧
        rowsOf y.2.1.val.val = (rowsOf z.val.val).set k (F (k + 1)) ∧
        (F (k + 1) = [] ∨ (F (k + 1)).length = 36 * x.session.shape.views.val))).2
          ⟨rfl, rfl, z1, set_same (by omega) (z5.trans eF.symm), .inl eF⟩
      split_ifs with b
      · rw [Refine.RangeKeys.vget x.links.heard hi (by omega), bind_tc_ok, if_neg fun h => d ⟨by scalar_tac, h⟩, bind_tc_ok]
        exact fin
      · exact fin
    rintro ⟨_, y, _⟩ ⟨rfl, rfl, y1, y2, y3⟩
    dsimp only at y1 y2
    have ly : y.val.val.length = g.s.n := by simpa [rowsOf, z2] using congrArg List.length y2
    have ey : y.val.val[k]!.val = [] ↔ F (k + 1) = [] := by
      rw [← show (rowsOf y.val.val)[k]! = F (k + 1) by rw [y2, get_set _ _ (by omega), if_pos rfl], rowsOf_row]
      simp [fq]
    have inv : ∀ j < g.s.n, (rowsOf y.val.val)[j]! = (if j < k + 1 then F (j + 1) else []) ∧
        ((rowsOf y.val.val)[j]! = [] ∨ (rowsOf y.val.val)[j]!.length = 36 * x.session.shape.views.val) := fun j hj => by
      rw [y2, get_set _ _ (by omega)]
      by_cases c : j = k
      · rw [if_pos c, if_pos (by omega), c]; exact ⟨rfl, y3⟩
      · rw [if_neg c]; exact ⟨by rw [(z3 j hj).1]; exact if_congr (by omega) rfl rfl, (z3 j hj).2⟩
    simp only [uncurry_apply_pair, Refine.RangeKeys.vget y.val hi (by omega), bind_tc_ok, vempty, lift, ey, decide_eq_true_eq]
    rw [upto_succ, List.filter_append, ← s2]
    split_ifs with c
    · exact (spec_ok _).2 ⟨_, rfl, rfl, y1, ly, inv, by dsimp only; omega, by
        rw [Refine.RangeKeys.one_no (by simpa using c), List.append_nil]⟩
    · apply spec_bind (vpush _ _ (by omega)); rintro u ⟨u1, u2⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, y1, ly, inv, by dsimp only; omega, ?_⟩
      rw [Refine.RangeKeys.one_yes (by simpa using c), u1, ← hl', ← show (UScalar.cast .U32 l).val = l.val by scalar_tac]
      simp [nats]
  · rintro it it' ⟨_, z, S⟩ e' ⟨-, z1, z2, z3, -, s2⟩
    unfold party.Opened.decode_rows_loop0.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, z1, z2, fun j hj => by simpa [hj] using z3 j hj, s2⟩

omit X in
theorem rounds_spec (h : GroupIs grp g) (len : Usize) (z : alloc.vec.Vec (alloc.vec.Vec U32)) (S w : alloc.vec.Vec U32) (F : ℕ → Vals)
    (hr : AllRed z.val) (hw : Red w.val) (h36 : 36 ∣ len.val) (hl : w.val.length = 2 * len.val) (hn : (nats S.val).Nodup)
    (hP : nats S.val ⊆ g.s.parties)
    (hS : ∀ l ∈ nats S.val, 1 ≤ l ∧ l ≤ z.val.length ∧ (rowsOf z.val)[l - 1]!.length = len.val ∧ (rowsOf z.val)[l - 1]! = F l) :
    party.Opened.decode_rows_loop1 grp ⟨0#usize, 2#usize⟩ grp.setting.n grp.setting.f grp.setting.t grp.setting.slots
      grp.setting.degree grp.setting.groups grp.setting.bits grp.setting.span grp.setting.nonce_second grp.setting.inverses
      grp.members grp.basis len ⟨z⟩ S ⟨w⟩ ⦃ r => nats r.val = [0, 1].foldl (fun S r => if 2 * g.s.f < S.length then
        sift g S fun l => inner (F l) ((fq w.val).drop (len.val * r)) else S) (nats S.val) ∧ (nats r.val).Sublist (nats S.val) ⦄ := by
  have big := usize_big
  have hs := h.setting.ok.sizes
  have ef := h.setting.f
  have hm := w.property
  obtain ⟨d, ed, hd⟩ := times 2#usize 2 grp.setting.f (by omega)
  unfold party.Opened.decode_rows_loop1
  refine fold_loop _ (fun y : alloc.vec.Vec U32 => nats y.val) _ (fun _ y => (nats y.val).Sublist (nats S.val)) 0#usize 2#usize S
    (by simp) (.refl _) ?_ ?_
  · intro r it it' y _ h2 e hy
    have h2 : r.val < 2 := h2
    have ly : (nats y.val).length = y.val.length := by simp
    unfold party.Opened.decode_rows_loop1.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ed, zref]
    by_cases c : 2 * g.s.f < (nats y.val).length
    swap
    · rw [if_neg (by scalar_tac), if_neg c]
      exact (spec_ok _).2 ⟨y, rfl, rfl, hy⟩
    rw [if_pos (by scalar_tac), if_pos c]
    have : len.val * r.val ≤ len.val * 1 := Nat.mul_le_mul_left _ (by omega)
    apply spec_bind (umul len r (by omega)); intro a ha
    apply spec_bind (vfrom w a (by omega)); rintro s ⟨s1, s2⟩
    apply spec_bind (sift_spec h z.deref y.deref s (len := len.val) (by simpa using hr) (s1 ▸ hw.drop _) h36 (by omega)
      (by simpa using hn.sublist hy) (by simpa using List.Subset.trans hy.subset hP) (by rw [deref_val]; omega)
      (by simp only [deref_val]; exact fun l hl => (hS l (hy.subset hl)).imp_right (.imp_right And.left)))
    intro u hu
    simp only [deref_val] at hu
    refine (spec_ok _).2 ⟨u, rfl, ?_, hu ▸ (sift_sublist _ _).trans hy⟩
    rw [hu, s1, fq_drop, ha]
    exact sift_congr fun l hl => by rw [(hS l (hy.subset hl)).2.2.2]
  · intro it it' y e
    unfold party.Opened.decode_rows_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 rfl

theorem decode_rows_spec (U : On X O grp g) (x : party.Opened) (columns : Strings) (seed : A32)
    (hk : (linksOf x.links).Ok g x.session.me.val) (hv : x.session.shape.views.val ≤ 16384) (hr : AllRed x.rows.val.val)
    (hl : Sized (rowsOf x.rows.val.val) 1 (36 * x.session.shape.views.val)) (hc : ∀ c ∈ columns.val, Short c.val) :
    x.decode_rows grp columns seed ⦃ r => Gives id (fun z => rowsOf z.val.val)
      (fun z => AllRed z.val.val ∧ Sized (rowsOf z.val.val) (g.s.f + 1) (36 * x.session.shape.views.val)) r
      ((openedOf x).decodeRows O g (owned columns.val) (bytes seed.val)) ⦄ := by
  have big := usize_big
  have hs := U.group.setting.ok.sizes
  have h2 := U.group.setting.ok.2
  have ef := U.group.setting.f
  have en := U.group.setting.n
  obtain ⟨len, e1, h1⟩ := times 36#usize 36 x.session.shape.views (by omega)
  obtain ⟨e, e2, he⟩ := Refine.RangeKeys.more grp.setting.n (by omega)
  obtain ⟨m, e3, hm⟩ := times 2#usize 2 len (by omega)
  obtain ⟨d, e4, hd⟩ := times 2#usize 2 grp.setting.f (by omega)
  obtain ⟨c, e5, hc'⟩ := Refine.RangeKeys.more grp.setting.f (by omega)
  unfold party.Opened.decode_rows
  simp only [view_eq, e1, e2, e3, e4, e5, znew, bind_tc_ok, lift]
  apply spec_bind (vfill _ _ _ (words_clone _)); intro v h0
  apply spec_bind (sent_spec U x columns hk hv hr (by simpa [rowsOf] using hl.1.ge)
    (hl.2 _ (Refine.QuorumLock.get_mem (by rw [hl.1]; decide))) hc e (by omega) v (en ▸ h0))
  rintro ⟨⟨z⟩, S⟩ ⟨z1, z2, z3, z4⟩
  dsimp only at z1 z2 z3 z4
  have hP : nats S.val ⊆ g.s.parties := z4 ▸ List.filter_sublist.subset
  have hS : ∀ l ∈ nats S.val, 1 ≤ l ∧ l ≤ z.val.length ∧ (rowsOf z.val)[l - 1]!.length = len.val ∧
      (rowsOf z.val)[l - 1]! = sentBy O (openedOf x) (owned columns.val) l := fun l hl => by
    obtain ⟨a, b⟩ := mem_parties.1 (hP hl)
    obtain ⟨p1, p2⟩ := z3 (l - 1) (by omega)
    rw [Nat.sub_add_cancel a] at p1
    rw [z4, List.mem_filter, decide_eq_true_eq, ← p1] at hl
    exact ⟨a, by omega, h1 ▸ p2.resolve_left hl.2, p1⟩
  apply spec_bind (label_coins_spec U.runs U.wide _ m); rintro w ⟨w1, w2, w3⟩
  apply spec_bind (rounds_spec U.group len z S w _ z1 w1 (by omega) (by omega) (z4 ▸ List.Nodup.filter _ List.nodup_range') hP hS)
  rintro T ⟨t1, t2⟩
  have eT : (openedOf x).decodeRows O g (owned columns.val) (bytes seed.val) = if (nats T.val).length ≤ 2 * g.s.f then .error .Columns else
      .ok (coefficients (((nats T.val).take (g.s.f + 1)).map (sentBy O (openedOf x) (owned columns.val)))
        (points ((nats T.val).take (g.s.f + 1))) 0 len.val) := by
    rw [t1, w3, z4, hm, h1, to_slice_val]; rfl
  have lT : (nats T.val).length = T.val.length := by simp
  rw [eT]
  by_cases b : (nats T.val).length ≤ 2 * g.s.f
  · rw [if_pos (by scalar_tac), if_pos b]
    exact (spec_ok _).2 rfl
  rw [if_neg (by scalar_tac), if_neg b]
  obtain ⟨s, es, s1, s2⟩ := spec_imp_exists (vto T c (by omega))
  have ns : nats s.val = (nats T.val).take (g.s.f + 1) := by rw [s1, nats, nats, List.map_take, hc', ef]
  have sub : nats s.val ⊆ nats S.val := ns ▸ List.Subset.trans (List.take_subset _ _) t2.subset
  simp only [zref, es, bind_tc_ok]
  apply spec_bind (coefficients_spec z.deref s s 0#usize len (by simpa using z1)
    (fun a ha => party_lt U.group.setting (hP (sub (List.mem_map.2 ⟨a, ha, rfl⟩)))) rfl (by omega) (by omega)
    (by simp only [deref_val]; exact fun l hl => (hS l (sub hl)).imp_right (.imp_right fun p => by rw [p.1]; simp)))
  rintro r ⟨r1, r2, r3⟩
  refine (spec_ok _).2 ⟨?_, r1, by rwa [s2, hc', ef, h1] at r2⟩
  dsimp only
  rw [r3, deref_val, Refine.RangeKeys.fq_eq_points, ← ns, rowsAt, List.map_congr_left fun l hl => (hS l (sub hl)).2.2.2]
  rfl

end Refine.Freshet.Prepare.Vouch
