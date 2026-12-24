import Refine.Nilas.Statement.Calls
import Rust.Std.Spec
/-! # Commitments, key identifiers and rotations (commit.rs) -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

/-! ## Labels -/

theorem isLabel_of {N : Usize} {l : Slice U8} {a : Std.Array U8 N} (e : l.val = a.val) (h : 0 < N.val ∧ N.val ≤ 64) :
    IsLabel l := by
  have : l.val.length = N.val := e ▸ a.property
  exact ⟨fun c => by rw [c] at this; simp at this; omega, by omega⟩
theorem isLabel_array {N : Usize} (a : Std.Array U8 N) (h : 0 < N.val ∧ N.val ≤ 64) : IsLabel a.to_slice :=
  isLabel_of (to_slice_val a) h
theorem isLabel_bytes {l : Slice U8} {x : Bytes} (e : bytes l.val = x) (h : 0 < x.length ∧ x.length ≤ 64) : IsLabel l := by
  have : l.val.length = x.length := by rw [← e, bytes_length]
  exact ⟨fun c => by rw [c, List.length_nil] at this; omega, by omega⟩

/-! ## Wiping returns -/

theorem each_returns {Z : Type} (f : Z → Result Z) (hf : ∀ x, ∃ y, f x = ok y) (l : List Z) :
    ∃ m, zeroize.each f l = ok m := by
  induction l with
  | nil => exact ⟨_, rfl⟩
  | cons a l ih =>
    obtain ⟨y, hy⟩ := hf a
    obtain ⟨m, hm⟩ := ih
    simp only [zeroize.each, hy, hm, bind_tc_ok]
    exact ⟨_, rfl⟩

theorem wipe_vec {Z : Type} (inst : zeroize.Zeroize Z) (h : ∀ x, ∃ y, inst.zeroize x = ok y) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := each_returns inst.zeroize h v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

theorem wipe_array {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (h : ∀ x, ∃ y, inst.zeroize x = ok y)
    (a : Std.Array Z N) : Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := each_returns inst.zeroize h a.val
  simp [Array.Insts.ZeroizeZeroize.zeroize, hm]

@[step] theorem wipe_bytes (v : alloc.vec.Vec U8) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
    (nilas.zeroize.Zeroize.Blanket nilas.U8.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipe_vec _ (fun _ => ⟨_, rfl⟩) v

/-! ## Slices of bytes and the stream of G -/

@[simp] theorem first_length (s : ℕ → Fin 256) (n : ℕ) : (first s n).length = n := by simp [first]

theorem g_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l x : Slice U8) (n : Usize)
    (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @nilas.hash.g X l x n ⦃ v => v.val.length = n.val ∧ bytes v.val = first (O.g (bytes l.val) (bytes x.val)) n.val ⦄ := by
  obtain ⟨v, e, hv⟩ := h.1 l x n hlab
  have : v.val.length = n.val := by simpa using congrArg List.length hv
  simp only [nilas.hash.g, e, spec_ok]
  exact ⟨this, hv⟩

theorem fix_take (n : ℕ) (x : Bytes) : fix n (x.take n) = fix n x := by
  funext i
  simp [fix, List.getD_eq_getElem?_getD]

@[step] theorem digest_from_spec (x : Slice U8) (a : Usize) (h : a.val + 64 ≤ x.val.length) :
    nilas.commit.digest_from x a ⦃ r => Rust.fixed 64 r.val = fix 64 ((bytes x.val).drop a.val) ⦄ := by
  unfold nilas.commit.digest_from
  step*
  have hl : s1.val.length = 64 := by scalar_tac
  have hv : (to_slice_mut_back s2).val = s1.val := by
    subst_vars; exact Array.from_slice_val _ _ (by simpa using hl)
  rw [Rust.fixed, hv, s1_post, List.slice, i_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop, fix_take]

@[step] theorem opening_from_spec (x : Slice U8) (a : Usize) (h : a.val + 48 ≤ x.val.length) :
    nilas.commit.opening_from x a ⦃ r => Rust.fixed 48 r.val = fix 48 ((bytes x.val).drop a.val) ⦄ := by
  unfold nilas.commit.opening_from
  step*
  have hl : s1.val.length = 48 := by scalar_tac
  have hv : (to_slice_mut_back s2).val = s1.val := by
    subst_vars; exact Array.from_slice_val _ _ (by simpa using hl)
  rw [Rust.fixed, hv, s1_post, List.slice, i_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop, fix_take]

@[step] theorem salt_from_spec (x : Slice U8) (a : Usize) (h : a.val + 32 ≤ x.val.length) :
    nilas.commit.salt_from x a ⦃ r => Rust.fixed 32 r.val = fix 32 ((bytes x.val).drop a.val) ⦄ := by
  unfold nilas.commit.salt_from
  step*
  have hl : s1.val.length = 32 := by scalar_tac
  have hv : (to_slice_mut_back s2).val = s1.val := by
    subst_vars; exact Array.from_slice_val _ _ (by simpa using hl)
  rw [Rust.fixed, hv, s1_post, List.slice, i_post, Nat.add_sub_cancel_left, bytes_take, bytes_drop, fix_take]


theorem le_one' (x : U8) : Nilas.le 1 x.val = [byte x] := by
  simp only [Nilas.le, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, pow_zero, Nat.div_one, List.cons.injEq, and_true]
  exact Fin.ext (Nat.mod_eq_of_lt (byte x).isLt)

@[step] theorem stem_spec (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8) (h : 65 + op.val.length ≤ Usize.max) :
    nilas.commit.stem scope i op ⦃ r => bytes r.val = bytes scope.val ++ Nilas.le 1 i.val ++ bytes op.val ⦄ := by
  have := scope.property
  unfold nilas.commit.stem
  step*
  all_goals simp_all [le_one', alloc.vec.Vec.with_capacity]
  all_goals omega

theorem pad_mod_q_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l : Slice U8)
    (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8) (hl : 65 + op.val.length ≤ Usize.max)
    (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @nilas.commit.pad_mod_q X l scope i op ⦃ r =>
      let y := O.gq (bytes l.val) (bytes scope.val ++ Nilas.le 1 i.val ++ bytes op.val)
      Rust.fixed 64 r.1.val = y.1 ∧ Within q 6 r.2.val ∧ modQ 6 r.2.val = y.2 ⦄ := by
  unfold nilas.commit.pad_mod_q
  apply spec_bind (stem_spec scope i op hl)
  intro v hv
  obtain ⟨d, w, e, h1, h2, h3⟩ := h.2.1 l (alloc.vec.Vec.deref v) hlab
  simp only [nilas.hash.g_mod_q, e, bind_tc_ok]
  apply spec_bind (wipe_bytes v)
  intro _ _
  rw [deref_val, hv] at h1 h3
  exact (spec_ok _).2 ⟨h1, h2, h3⟩

/-- The first 64 bytes of G. -/
theorem g_digest {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l x : Slice U8) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    (do let v ← @nilas.hash.g X l x 64#usize
        nilas.commit.digest_from (alloc.vec.Vec.deref v) 0#usize) ⦃ r =>
      Rust.fixed 64 r.val = fix 64 (first (O.g (bytes l.val) (bytes x.val)) 64) ⦄ := by
  apply spec_bind (g_spec h l x 64#usize)
  rintro v ⟨hl, hv⟩
  refine spec_mono (digest_from_spec _ _ (by simp [hl])) fun r hr => ?_
  simpa [hv] using hr

theorem key_id_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l : Slice U8)
    (g : Std.Array U8 64#usize) (S ds : Slice U8) (salt : Std.Array U8 32#usize) (τ : Slice U8)
    (hl : 64 + 1 + S.val.length + ds.val.length + 32 + τ.val.length ≤ Usize.max) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @nilas.commit.key_id X l g S ds salt τ ⦃ r => Rust.fixed 64 r.val = fix 64 (first (O.g (bytes l.val)
      (bytes g.val ++ Nilas.le 1 S.val.length ++ bytes S.val ++ bytes ds.val ++ bytes salt.val ++ bytes τ.val)) 64) ⦄ := by
  have := g.property
  have := salt.property
  unfold nilas.commit.key_id
  step*
  iterate 4 (simp_all; omega)
  have hi : byte i1 = Fin.ofNat 256 S.val.length := by
    apply Fin.ext
    simp only [byte_val, i1_post, UScalar.cast_val_eq, Slice.len_val, Fin.val_ofNat]
    rfl
  have hb : bytes input5.val =
      bytes g.val ++ Nilas.le 1 S.val.length ++ bytes S.val ++ bytes ds.val ++ bytes salt.val ++ bytes τ.val := by
    simp [input5_post, input4_post, input3_post, input2_post, input1_post, input_post, s_post, s1_post, hi, Nilas.le]
  refine spec_mono (g_digest h l _) fun r hr => ?_
  rw [hr, deref_val, hb]

@[step] theorem digest_at_spec (x : Slice U8) (a : Usize) (d : Std.Array U8 64#usize) (h : a.val + 64 ≤ x.val.length) :
    commit.digest_at x a d ⦃ r => r = true ↔ fix 64 ((bytes x.val).drop a.val) = Rust.fixed 64 d.val ⦄ := by
  unfold commit.digest_at
  apply spec_bind (digest_from_spec x a h)
  intro y hy
  rw [array_eq, spec_ok, ← hy, fixed_inj (by simp) (by simp)]
  simp [Array.eq_iff]

theorem exponents_spec {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l x : Slice U8) (n : Usize) (hn : n.val ≤ 128)
    (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.exponents X l x n ⦃ r => r.val.length = n.val ∧ ∀ j < n.val, (r.val[j]!).val < 512 ∧
      ((r.val[j]!).val : ZMod 512) = words (O.g (bytes l.val) (bytes x.val)) (Fin.ofNat 128 j) ⦄ := by
  have big := usize_big
  unfold commit.exponents
  step as ⟨m, hm⟩
  apply spec_bind (g_spec h l x m)
  rintro v ⟨hl, hv⟩
  have at_ (i : ℕ) (hi : i < 2 * n.val) : (v.val[i]!).val = (O.g (bytes l.val) (bytes x.val) i).val := by
    have hi' : i < v.val.length := by omega
    rw [getElem!_pos v.val i hi', ← bytes_getD hi', hv]
    simp [first, List.getD_eq_getElem?_getD, show i < m.val by omega]
  unfold commit.exponents_loop
  refine index_loop _ (fun k (out : alloc.vec.Vec U16) => out.val.length = k ∧ ∀ j < k, (out.val[j]!).val < 512 ∧
      ((out.val[j]!).val : ZMod 512) = words (O.g (bytes l.val) (bytes x.val)) (Fin.ofNat 128 j)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro k it it' out hi e ⟨h1, h2⟩
    dsimp only
    unfold commit.exponents_loop.body
    simp only [e, bind_tc_ok]
    step*
    refine ⟨_, rfl, by simp [out1_post, h1], fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · rw [out1_post, List.getElem!_append_left _ _ _ (by omega)]
      exact h2 j c
    · have e9 : (out1.val[k.val]!) = i9 := by simp [out1_post, ← h1]
      have a1 : i2.val = (O.g (bytes l.val) (bytes x.val) (2 * k.val)).val := by
        rw [← at_ _ (by omega), ← i_post, getElem!_pos _ _ (by omega), ← i1_post, i2_post]; scalar_tac
      have a2 : i6.val = (O.g (bytes l.val) (bytes x.val) (2 * k.val + 1)).val := by
        rw [← at_ _ (by omega), ← i3_post, ← i4_post, getElem!_pos _ _ (by omega), ← i5_post, i6_post]; scalar_tac
      rw [e9, i9_post, i8_post, i7_post, a1, a2]
      refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
      rw [words, Fin.val_ofNat, Nat.mod_eq_of_lt (show k.val < 128 by omega)]
      exact ZMod.natCast_mod _ 512
  · rintro it it' out e hI
    dsimp only
    unfold commit.exponents_loop.body
    simp only [e, bind_tc_ok]
    exact ⟨_, rfl, hI⟩

theorem fix_first (s : ℕ → Fin 256) {n m : ℕ} (h : n ≤ m) : fix n (first s m) = fix n (first s n) := by
  funext i
  have := i.isLt
  simp [fix, first, List.getD_eq_getElem?_getD, show i.val < m by omega]

theorem pad_bits_spec (hv : Vectors) {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l : Slice U8)
    (scope : Std.Array U8 64#usize) (i : U8) (op : Slice U8) (b : U32) (hl : 65 + op.val.length ≤ Usize.max)
    (h1 : 1 ≤ b.val) (h2 : b.val ≤ 23) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.pad_bits X l scope i op b ⦃ r =>
      let s := O.g (bytes l.val) (bytes scope.val ++ Nilas.le 1 i.val ++ bytes op.val)
      Rust.fixed 64 r.1.val = fix 64 (first s 64) ∧ Within (2 ^ b.val) 6 r.2.val ∧ modB b.val 6 r.2.val = padOf b.val s ⦄ := by
  have big := usize_big
  obtain ⟨-, -, -, -, -, -, -, hlen, -, -, hget, -⟩ := hv
  have hK : suite.K.val = 6 := by simp [suite.K]
  unfold commit.pad_bits
  apply spec_bind (stem_spec scope i op hl)
  intro v hv
  apply spec_bind (hlen suite.K b h1 (by rw [hK]; omega))
  intro n hn
  rw [hK] at hn
  step as ⟨m, hm⟩
  apply spec_bind (g_spec h l _ m)
  rintro w ⟨hw, hb⟩
  rw [deref_val, hv, show m.val = 64 + 192 * b.val by omega] at hb
  apply spec_bind (wipe_bytes v)
  intro _ _
  apply spec_bind (digest_from_spec _ _ (by simp; omega))
  intro d hd
  apply spec_bind (hget _ 64#usize b h1 h2 (by simp; omega))
  rintro a ⟨ha, ha'⟩
  apply spec_bind (wipe_bytes w)
  intro _ _
  simp only [spec_ok]
  refine ⟨?_, ha, funext fun j => ?_⟩
  · rw [hd, deref_val, hb]; exact fix_first _ (by omega)
  · rw [modB, ha' j (by have := j.isLt; omega), deref_val, hb]; rfl

theorem rot_negated {n : ℕ} {S : Type} [CommRing S] (g : ℕ) (hg : g < 512) (v : Vec n S) :
    rot (((g + 256) % 512 : ℕ) : ZMod 512) v = -rot (g : ZMod 512) v := by
  funext i
  have e (k : Fin 256) : ((if (((g + 256) % 512 : ℕ) : ZMod 512).val = k then 1
      else if (((g + 256) % 512 : ℕ) : ZMod 512).val = k + 256 then -1 else 0 : ℤ) : S) =
      -((if (g : ZMod 512).val = k then 1 else if (g : ZMod 512).val = k + 256 then -1 else 0 : ℤ) : S) := by
    have := k.isLt
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_mod, Nat.mod_eq_of_lt hg]
    split_ifs <;> first | omega | simp
  simp only [rot, scale, ringMul, Pi.neg_apply, e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem open_sum_spec (hv : Vectors) {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l S ds ops : Slice U8)
    (scope : Std.Array U8 64#usize) (g : Slice U16) (sum : WordsK) (hd : ds.val.length = 64 * S.val.length)
    (ho : ops.val.length = 48 * S.val.length) (hg : g.val.length = S.val.length) (hx : ∀ x ∈ g.val, x.val < 512)
    (hs : Within q 6 sum.val) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.open_sum X l scope S ds ops g sum ⦃ r =>
      let y := fun j => O.gq (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
      (r.isSome ↔ ∀ j < S.val.length, (y j).1 = fix 64 ((bytes ds.val).drop (64 * j))) ∧
      ∀ v ∈ r, Within q 6 v.val ∧
        modQ 6 v.val = modQ 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => (y j).2) ⦄ := by
  have big := usize_big
  have hdl := ds.property
  have hv' := hv
  obtain ⟨hneg, -, -, -, hadd, -, haddb, -⟩ := hv'
  let y := fun j => O.gq (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
  have loop_ : @commit.open_sum_loop X ⟨0#usize, S.len⟩ l scope S ds ops g sum true ⦃ r =>
      (r.2 = true ↔ ∀ j < S.val.length, (y j).1 = fix 64 ((bytes ds.val).drop (64 * j))) ∧ Within q 6 r.1.val ∧
        modQ 6 r.1.val = modQ 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => (y j).2) ⦄ := by
    unfold commit.open_sum_loop
    refine index_loop _ (fun k (x : WordsK × Bool) =>
      (x.2 = true ↔ ∀ j < k, (y j).1 = fix 64 ((bytes ds.val).drop (64 * j))) ∧ Within q 6 x.1.val ∧
        modQ 6 x.1.val = modQ 6 sum.val - turnedBy k (fun j => (nats g.val)[j]!) (fun j => (y j).2)) _ _ _ _ (by simp)
      ⟨by simp, hs, by simp [turnedBy]⟩ ?_ ?_
    · rintro k it it' ⟨out, good⟩ hk e ⟨I1, I2, I3⟩
      replace hk : k.val < S.val.length := by simpa using hk
      dsimp only at I1 I2 I3 ⊢
      unfold commit.open_sum_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨op, hop, hop'⟩
      have hb : bytes scope.val ++ Nilas.le 1 p.val ++ bytes op.val =
          stemOf (bytes scope.val) (nats S.val)[k.val]! (((bytes ops.val).drop (48 * k.val)).take 48) := by
        rw [stemOf, hop, List.slice, ha3, ha2, ha1, Nat.add_sub_cancel_left, bytes_take, bytes_drop, hp]
        simp [nats, hk]
      apply spec_bind (pad_mod_q_spec h l scope p op (by scalar_tac))
      rintro ⟨dg, pad⟩ ⟨p1, p2, p3⟩
      rw [hb] at p1 p3
      dsimp only at p1 p2 p3 ⊢
      have hgood : (if good = true then do
            let i4 ← 64#usize * k
            commit.digest_at ds i4 dg
          else ok false) ⦃ c => c = true ↔ ∀ j < k.val + 1, (y j).1 = fix 64 ((bytes ds.val).drop (64 * j)) ⦄ := by
        split
        · rename_i hc
          step as ⟨a4, ha4⟩
          refine spec_mono (digest_at_spec ds a4 dg (by omega)) fun c hc' => ?_
          rw [hc', ha4, p1, Nat.forall_lt_succ_right]
          exact ⟨fun x => ⟨I1.1 hc, x.symm⟩, fun x => x.2.symm⟩
        · rename_i hc
          simp only [spec_ok, Bool.false_eq_true, false_iff]
          exact fun x => hc (I1.2 fun j hj => x j (by omega))
      apply spec_bind hgood
      intro c hc
      step as ⟨r, hr⟩
      have hr' : r.val < 512 := hx r (by rw [hr]; exact List.getElem_mem _)
      apply spec_bind (hneg r hr')
      intro r' hr2
      apply spec_bind (hadd out pad r' I2 p2 (by omega))
      rintro o ⟨o1, o2⟩
      simp only [spec_ok]
      refine ⟨_, rfl, hc, o1, ?_⟩
      have hn : (nats g.val)[k.val]! = r.val := by rw [hr]; simp [nats, show k.val < g.val.length by omega]
      rw [o2, I3, hr2, rot_negated _ hr', p3, turnedBy, turnedBy, Finset.sum_range_succ, hn]
      abel
    · rintro it it' ⟨out, good⟩ e hI
      dsimp only
      unfold commit.open_sum_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hI⟩
  unfold commit.open_sum
  apply spec_bind loop_
  rintro ⟨out, good⟩ ⟨r1, r2, r3⟩
  dsimp only at r1 r2 r3 ⊢
  show (if good = true then ok (some out) else ok none) ⦃ _ ⦄
  split
  · rename_i hc
    simp only [spec_ok]
    exact ⟨iff_of_true rfl (r1.1 hc), by rintro v ⟨⟩; exact ⟨r2, r3⟩⟩
  · rename_i hc
    simp only [spec_ok]
    exact ⟨iff_of_false (by simp) fun x => hc (r1.2 x), by rintro v ⟨⟩⟩

theorem open_sum_bits_spec (hv : Vectors) {X : nilas.Ext} {O : Oracles} (h : Runs X O) (l S ds ops : Slice U8)
    (scope : Std.Array U8 64#usize) (g : Slice U16) (sum : WordsK) (b : U32) (hd : ds.val.length = 64 * S.val.length)
    (ho : ops.val.length = 48 * S.val.length) (hg : g.val.length = S.val.length) (hx : ∀ x ∈ g.val, x.val < 512)
    (h1 : 1 ≤ b.val) (h2 : b.val ≤ 23) (hs : Within (2 ^ b.val) 6 sum.val) (hlab : IsLabel l := by
      first | assumption | exact Refine.Nilas.isLabel_array _ (by decide) | (subst_vars; exact Refine.Nilas.isLabel_array _ (by decide))) :
    @commit.open_sum_bits X l scope S ds ops g sum b ⦃ r =>
      let s := fun j => O.g (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
      (r.isSome ↔ ∀ j < S.val.length, fix 64 (first (s j) 64) = fix 64 ((bytes ds.val).drop (64 * j))) ∧
      ∀ v ∈ r, Within (2 ^ b.val) 6 v.val ∧
        modB b.val 6 v.val = modB b.val 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => padOf b.val (s j)) ⦄ := by
  have big := usize_big
  have hdl := ds.property
  have hv' := hv
  obtain ⟨hneg, -, -, -, hadd, -, haddb, -⟩ := hv'
  let s := fun j => O.g (bytes l.val) (stemOf (bytes scope.val) (nats S.val)[j]! (((bytes ops.val).drop (48 * j)).take 48))
  have loop_ : @commit.open_sum_bits_loop X ⟨0#usize, S.len⟩ l scope S ds ops g b sum true ⦃ r =>
      (r.2 = true ↔ ∀ j < S.val.length, fix 64 (first (s j) 64) = fix 64 ((bytes ds.val).drop (64 * j))) ∧ Within (2 ^ b.val) 6 r.1.val ∧
        modB b.val 6 r.1.val = modB b.val 6 sum.val - turnedBy S.val.length (fun j => (nats g.val)[j]!) (fun j => padOf b.val (s j)) ⦄ := by
    unfold commit.open_sum_bits_loop
    refine index_loop _ (fun k (x : WordsK × Bool) =>
      (x.2 = true ↔ ∀ j < k, fix 64 (first (s j) 64) = fix 64 ((bytes ds.val).drop (64 * j))) ∧ Within (2 ^ b.val) 6 x.1.val ∧
        modB b.val 6 x.1.val = modB b.val 6 sum.val - turnedBy k (fun j => (nats g.val)[j]!) (fun j => padOf b.val (s j))) _ _ _ _ (by simp)
      ⟨by simp, hs, by simp [turnedBy]⟩ ?_ ?_
    · rintro k it it' ⟨out, good⟩ hk e ⟨I1, I2, I3⟩
      replace hk : k.val < S.val.length := by simpa using hk
      dsimp only at I1 I2 I3 ⊢
      unfold commit.open_sum_bits_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step as ⟨a3, ha3⟩
      step as ⟨op, hop, hop'⟩
      have hb : bytes scope.val ++ Nilas.le 1 p.val ++ bytes op.val =
          stemOf (bytes scope.val) (nats S.val)[k.val]! (((bytes ops.val).drop (48 * k.val)).take 48) := by
        rw [stemOf, hop, List.slice, ha3, ha2, ha1, Nat.add_sub_cancel_left, bytes_take, bytes_drop, hp]
        simp [nats, hk]
      apply spec_bind (pad_bits_spec hv h l scope p op b (by scalar_tac) h1 h2)
      rintro ⟨dg, pad⟩ ⟨p1, p2, p3⟩
      rw [hb] at p1 p3
      dsimp only at p1 p2 p3 ⊢
      have hgood : (if good = true then do
            let i4 ← 64#usize * k
            commit.digest_at ds i4 dg
          else ok false) ⦃ c => c = true ↔ ∀ j < k.val + 1, fix 64 (first (s j) 64) = fix 64 ((bytes ds.val).drop (64 * j)) ⦄ := by
        split
        · rename_i hc
          step as ⟨a4, ha4⟩
          refine spec_mono (digest_at_spec ds a4 dg (by omega)) fun c hc' => ?_
          rw [hc', ha4, p1, Nat.forall_lt_succ_right]
          exact ⟨fun x => ⟨I1.1 hc, x.symm⟩, fun x => x.2.symm⟩
        · rename_i hc
          simp only [spec_ok, Bool.false_eq_true, false_iff]
          exact fun x => hc (I1.2 fun j hj => x j (by omega))
      apply spec_bind hgood
      intro c hc
      step as ⟨r, hr⟩
      have hr' : r.val < 512 := hx r (by rw [hr]; exact List.getElem_mem _)
      apply spec_bind (hneg r hr')
      intro r' hr2
      apply spec_bind (haddb out pad r' b h1 h2 p2 (by omega))
      rintro o ⟨o1, o2⟩
      simp only [spec_ok]
      refine ⟨_, rfl, hc, o1, ?_⟩
      have hn : (nats g.val)[k.val]! = r.val := by rw [hr]; simp [nats, show k.val < g.val.length by omega]
      rw [o2, I3, hr2, rot_negated _ hr', p3, turnedBy, turnedBy, Finset.sum_range_succ, hn]
      abel
    · rintro it it' ⟨out, good⟩ e hI
      dsimp only
      unfold commit.open_sum_bits_loop.body
      simp only [e, bind_tc_ok]
      exact ⟨_, rfl, by simpa using hI⟩
  unfold commit.open_sum_bits
  apply spec_bind loop_
  rintro ⟨out, good⟩ ⟨r1, r2, r3⟩
  dsimp only at r1 r2 r3 ⊢
  show (if good = true then ok (some out) else ok none) ⦃ _ ⦄
  split
  · rename_i hc
    simp only [spec_ok]
    exact ⟨iff_of_true rfl (r1.1 hc), by rintro v ⟨⟩; exact ⟨r2, r3⟩⟩
  · rename_i hc
    simp only [spec_ok]
    exact ⟨iff_of_false (by simp) fun x => hc (r1.2 x), by rintro v ⟨⟩⟩

/-- The claims on commit.rs, from those on vector.rs. -/
theorem commitments (hv : Vectors) (O : Oracles) : Commitments O := by
  refine ⟨digest_from_spec, opening_from_spec, salt_from_spec, digest_at_spec, stem_spec,
    fun X l scope i op h _ hl => pad_mod_q_spec h l scope i op hl,
    fun X l scope i op b h _ hl h1 h2 => pad_bits_spec hv h l scope i op b hl h1 h2,
    fun X l x n h _ hn => spec_mono (exponents_spec h l x n hn) fun r hr => ⟨hr.1, fun j => ?_⟩,
    fun X l g S ds salt τ h _ _ hl => spec_mono (key_id_spec h l g S ds salt τ hl) fun r hr => ?_,
    fun X l S ds ops scope g sum h _ hd ho hg hx hs => open_sum_spec hv h l S ds ops scope g sum hd ho hg hx hs, ?_⟩
  · have e : Fin.ofNat 128 j.val = ⟨j.val, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    exact e ▸ hr.2 j j.isLt
  · rw [hr, ofFn_fix _ _ (first_length ..)]
  · exact fun X l S ds ops scope g sum b h _ hd ho hg hx h1 h2 hs =>
      open_sum_bits_spec hv h l S ds ops scope g sum b hd ho hg hx h1 h2 hs

end Refine.Nilas
