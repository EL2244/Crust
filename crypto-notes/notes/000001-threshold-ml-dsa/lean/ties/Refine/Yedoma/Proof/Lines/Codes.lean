import Refine.Yedoma.Proof.Lines.Rows
import Refine.Yedoma.Proof.Basics
/-! # The calls on codes and the constants -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Result Aeneas.Std.WP Rust yedoma

/-- What the code needs of a circulant code of the table. -/
structure Circle.Small (c : Circle) : Prop where
  (size : 0 < c.size ∧ c.size ≤ 25) (shift : c.shift < c.size) (third : ∀ r ∈ c.third, r < c.size)
  (factors : c.factors ≠ [] ∧ c.factors.length ≤ 3 ∧ ∀ e ∈ c.factors, e.1 < c.size)
theorem Code.Known.cases {k : Code} (h : k.Known) : k ∈ [.leaders 1, .leaders 2, .leaders 3,
    .circulant ⟨9, 8, none, [(6, false), (2, false)]⟩, .circulant ⟨11, 1, none, [(1, false), (1, false), (3, false)]⟩,
    .circulant ⟨13, 2, none, [(1, false), (1, false), (3, false)]⟩, .circulant ⟨15, 2, some 3, [(1, false), (2, true)]⟩,
    .circulant ⟨17, 15, some 16, [(4, true), (6, true)]⟩, .circulant ⟨25, 23, none, [(5, false), (18, true), (6, true)]⟩,
    .circulant ⟨25, 15, some 10, [(23, false), (16, false), (22, false)]⟩,
    .circulant ⟨11, 5, none, [(1, false), (1, false), (7, false)]⟩, .circulant ⟨13, 2, none, [(4, false), (9, false), (6, false)]⟩,
    .circulant ⟨21, 8, none, [(1, true), (5, true), (9, false)]⟩, .circulant ⟨23, 13, none, [(21, true), (17, true), (13, false)]⟩] := by
  obtain ⟨f, m, h⟩ | h := h
  swap
  · exact List.mem_append_right [_, _, _, _, _, _, _, _, _, _] h
  unfold Code.of at h
  split at h
  · obtain rfl := Option.some.inj h
    have : f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases this with rfl | rfl | rfl <;> simp
  · split at h <;> cases h <;> first | (split <;> simp) | simp
theorem Code.Known.leaders {f : ℕ} (h : (Code.leaders f).Known) : 1 ≤ f ∧ f ≤ 3 := by
  have := h.cases
  simp at this; omega
theorem Code.Known.small {c : Circle} (h : (Code.circulant c).Known) : c.Small := by
  have := h.cases
  simp only [List.mem_cons, reduceCtorEq, Code.circulant.injEq, false_or, List.not_mem_nil, or_false] at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩

@[step] theorem length_spec (x : U64) : lines.length x ⦃ r => r.val = x.val.size ⦄ := by
  have hs : Nat.size x.val ≤ 64 := Nat.size_le.2 x.bv.isLt
  have lead : (core.num.U64.leading_zeros x).val = 64 - Nat.size x.val := by
    show (BitVec.ofNat 32 (BitVec.leadingZeros x.bv)).toNat = _
    rw [BitVec.toNat_ofNat, BitVec.leadingZeros]
    split
    · next h => rw [show x.val = 0 from congrArg BitVec.toNat h]; rfl
    · next h =>
      have h0 : x.val ≠ 0 := fun e => h (BitVec.eq_of_toNat_eq e)
      have e : Nat.size x.val = Nat.log 2 x.val + 1 := le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _))
        (Nat.lt_size.2 (Nat.pow_log_le_self 2 h0))
      show (64 - Nat.log 2 x.val - 1) % 2 ^ 32 = _
      omega
  unfold lines.length
  simp only [lift, bind_tc_ok]
  have : (UScalar.cast .Usize (core.num.U64.leading_zeros x)).val = 64 - x.val.size := by
    rw [UScalar.cast_val_eq, lead]; exact Nat.mod_eq_of_lt (by scalar_tac)
  step as ⟨r, hr⟩
  omega

theorem offset_spec {c k} (h : IsCode c k) (w : Usize) (hw : w.val ≤ 32) :
    lines.offset c w ⦃ r => r.val = k.offset w.val ∧ r.val < 2 ^ 40 ⦄ := by
  cases c with
  | Leaders f => cases h; simp [lines.offset, Code.offset]
  | Circulant c =>
    obtain ⟨h3, rfl⟩ := h
    unfold lines.offset lines.offset_loop
    have p : 2 ^ w.val ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hw
    have p0 : 0 < 2 ^ w.val := Nat.two_pow_pos _
    step as ⟨i, hi⟩
    have hi : i.val = 2 ^ w.val := by rw [hi, Nat.shiftLeft_eq, U64.size_eq]; simp; omega
    step as ⟨j, hj⟩
    simp only [lift, bind_tc_ok]
    have hb : (UScalar.cast_fromBool .Usize c.third.isSome).val = (c.third.map (·.val)).isSome.toNat := by
      cases c.third <;> simp
    have hb' : (c.third.map (·.val)).isSome.toNat ≤ 1 := Bool.toNat_le _
    step as ⟨t, ht⟩
    have p1 : 2 ^ (c.third.map (·.val)).isSome.toNat ≤ 2 := by simpa using Nat.pow_le_pow_right (n := 2) (by decide) hb'
    have bound : (2 ^ w.val - 1) * 2 ^ (c.third.map (·.val)).isSome.toNat < 2 ^ 33 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ p1) (by omega)
    have ht : t.val = (2 ^ w.val - 1) * 2 ^ (c.third.map (·.val)).isSome.toNat := by
      rw [ht, hb, Nat.shiftLeft_eq, U64.size_eq, hj, hi]; exact Nat.mod_eq_of_lt (by omega)
    let L := c.factors.val.map fun e => (e.1.val, e.2)
    refine index_loop _ (fun n (s : U64 × U64) => (s.1.val, s.2.val) = (L.take n).foldl Code.grown (t.val, 0) ∧ s.1.val < 2 ^ (33 + 2 * n) ∧
      s.2.val < 2 ^ (33 + 2 * n)) _ _ _ _ (by simp) ⟨by simp, by simpa [ht] using bound, by simp⟩ ?_ ?_
    · rintro n it it' ⟨top, off⟩ hn e ⟨h1, h2, h4⟩
      have hn : n.val < 3 := by scalar_tac
      have big : 2 ^ (33 + 2 * n.val) ≤ 2 ^ 37 := Nat.pow_le_pow_right (by decide) (by omega)
      have next : 2 ^ (33 + 2 * (n.val + 1)) = 4 * 2 ^ (33 + 2 * n.val) := by ring
      have sz : top.val.size ≤ 33 + 2 * n.val := Nat.size_le.2 h2
      have sz' : 2 ^ top.val.size ≤ 2 ^ (33 + 2 * n.val) := Nat.pow_le_pow_right (by decide) sz
      have sz0 : 0 < 2 ^ top.val.size := Nat.two_pow_pos _
      have tk : L.take (n.val + 1) = L.take n.val ++ [((c.factors.val[n.val]'(by simpa using hn)).1.val, (c.factors.val[n.val]'(by simpa using hn)).2)] := by
        rw [List.take_add_one]; simp [L, hn]
      simp only [lines.offset_loop.body, e, bind_tc_ok] at h2 h4 ⊢
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hb : b.val = 2 ^ top.val.size := by rw [hb, ha, Nat.shiftLeft_eq, U64.size_eq]; simp; omega
      step as ⟨full, hf⟩
      step as ⟨y, z, hz⟩
      have hz : (c.factors.val[n.val]'(by simpa using hn)).2 = z := by rw [← hz]
      rw [tk, List.foldl_append, ← h1, hz]
      cases z
      · simp only [Bool.false_eq_true, if_false]
        step as ⟨t1, h5⟩
        step as ⟨o1, h6⟩
        exact ⟨_, rfl, by simp [Code.grown, h5, h6], by simp only [h5]; omega, by simp only [h6]; omega⟩
      · simp only [if_true]
        step as ⟨t1, h5⟩
        exact ⟨_, rfl, by simp [Code.grown, h5, hf, hb], by simp only [h5]; omega, by dsimp only; omega⟩
    · rintro it it' ⟨top, off⟩ e ⟨h1, -, h4⟩
      have big : 2 ^ (33 + 2 * c.count.val) ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [lines.offset_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_, by simp at h4; omega⟩
      have := congrArg Prod.snd h1
      simp only [L, ← List.map_take, ht] at this
      exact this

theorem is_first {c k} (h : IsCode c k) :
    profile.Code.Insts.CoreCmpPartialEqCode.eq c (.Leaders 1#usize) ⦃ b => b = decide (k = .leaders 1) ⦄ := by
  cases c with
  | Leaders f =>
    cases h
    have : read_discriminant (profile.Code.Leaders f) = read_discriminant (profile.Code.Leaders 1#usize) := rfl
    simp only [profile.Code.Insts.CoreCmpPartialEqCode.eq, this, if_true, lift, spec_ok, core.cmp.impls.PartialEqUsize.eq, Code.leaders.injEq, decide_eq_decide]
    scalar_tac
  | Circulant c =>
    obtain ⟨-, rfl⟩ := h
    have : ¬ read_discriminant (profile.Code.Circulant c) = read_discriminant (profile.Code.Leaders 1#usize) := by
      simp [read_discriminant, profile.Code.read_discriminant]
    simp [profile.Code.Insts.CoreCmpPartialEqCode.eq, this]

theorem of_spec (f m : Usize) : profile.Code.of f m ⦃ o => Option.Rel IsCode o (Code.of f.val m.val) ⦄ := by
  unfold profile.Code.of Code.of
  have lt : (m < 25#usize) = (m.val < 25) := by simp
  by_cases a : 1 ≤ f.val ∧ f.val ≤ 3
  · rw [if_pos (by scalar_tac), if_pos (by scalar_tac), if_pos a]
    simp [IsCode]
  · rw [if_neg a]
    by_cases b : 1 ≤ f.val
    · rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]
      generalize f.val = v
      split <;> (try split) <;> simp_all [IsCode]
    · rw [if_neg (by scalar_tac), show f.val = 0 by omega]
      simp

theorem words_spec {c k} (h : IsCode c k) (known : k.Known) : profile.Code.words c ⦃ r => r.val = k.words ⦄ := by
  cases c with
  | Leaders f =>
    cases h
    have := known.leaders
    simp only [profile.Code.words, SharedUsize.Insts.CoreOpsArithAddUsizeUsize.add]
    step as ⟨r, hr⟩
    simpa [Code.words] using hr
  | Circulant c =>
    obtain ⟨-, rfl⟩ := h
    simp only [profile.Code.words, lift, bind_tc_ok]
    have hb : (UScalar.cast_fromBool .Usize c.third.isSome).val = (c.third.map (·.val)).isSome.toNat := by
      cases c.third <;> simp
    have hb' : (c.third.map (·.val)).isSome.toNat ≤ 1 := Bool.toNat_le _
    step as ⟨r, hr⟩
    simpa [Code.words, hb] using hr

theorem cast32 (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem q64 : (UScalar.cast .U64 mldsa.ring.Q).val = 8380417 := by simp [mldsa.ring.Q]

theorem Proof.onCodes : OnCodes := by
  refine ⟨of_spec, fun kind => ?_, fun c k h known => ⟨words_spec h known, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩⟩
  · cases kind <;> simp [lines.mask_constant, profile.Kind.Insts.CoreCmpPartialEqKind.eq, maskConstant, read_discriminant,
      profile.Kind.read_discriminant]
  · cases c <;> [cases h; obtain ⟨-, rfl⟩ := h] <;> simp [profile.Code.lines, Code.lines]
  · cases c <;> [cases h; obtain ⟨-, rfl⟩ := h] <;> simp [profile.Code.leaders, Code.leadersOf]
  · cases c <;> [cases h; obtain ⟨-, rfl⟩ := h] <;> simp [profile.Code.dealers, Code.dealers]
  · unfold lines.nonce_constant
    cases c with
    | Leaders f =>
      cases h
      have := known.leaders
      have g : lines.GAP.val = 8191 := by simp [lines.GAP]
      have e : (UScalar.cast .U32 f).val = f.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
      simp only [lift, bind_tc_ok]
      step as ⟨i, hi⟩
      step as ⟨r, hr⟩
      simp only [Code.nonceConstant, Code.offset, Code.gap, Common.q]; omega
    | Circulant c =>
      have g : (UScalar.cast .U64 lines.GAP).val = 8191 := by simp [lines.GAP]
      have := q64
      simp only [lift, bind_tc_ok]
      step with offset_spec h as ⟨i, hi, hb⟩
      step as ⟨j, hj⟩
      step as ⟨r, hr⟩
      obtain ⟨-, rfl⟩ := h
      rw [q64] at hr
      rw [cast32 _ (by omega), hr, hj, hi, g]; rfl
  · have := q64
    unfold lines.rounding_constant
    simp only [lift, bind_tc_ok]
    step with offset_spec h as ⟨i, hi, hb⟩
    step as ⟨r, hr⟩
    rw [q64] at hr
    rw [cast32 _ (by omega), hr, hi]; rfl
  · have p : (UScalar.cast .U64 seed_engine.fp.MOD).val = 1021 := by simp [seed_engine.fp.MOD]
    unfold lines.short_constant
    simp only [lift, bind_tc_ok]
    step with offset_spec h as ⟨i, hi, hb⟩
    step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    rw [p] at hr
    rw [cast32 _ (by omega), hr, hj, hi]; rfl
  · have := q64
    have g : lines.GAP.val = 8191 := by simp [lines.GAP]
    have q : mldsa.ring.Q.val = 8380417 := by simp [mldsa.ring.Q]
    unfold lines.key_constant
    simp only [lift, bind_tc_ok]
    step with offset_spec h as ⟨i, hi, hb⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb : b.val = 2 ^ 20 := by rw [hb]; simp [U32.size_eq]
    step as ⟨d, hd⟩
    have e : (UScalar.cast .U64 d).val = 8191 + 8380417 - 2 ^ 20 := by rw [UScalar.cast_val_eq]; simp; omega
    step as ⟨j, hj⟩
    step as ⟨r, hr⟩
    rw [q64] at hr
    rw [cast32 _ (by omega), hr, hj, hi, e]; rfl
  · unfold lines.last_word Code.lastWord
    step with is_first h as ⟨b, hb⟩
    have g : lines.GAP.val = 8191 := by simp [lines.GAP]
    by_cases e : k = .leaders 1
    · simp only [hb, e, decide_true, if_true, spec_ok, core.num.U32.wrapping_add_val_eq, g, Scalar.size_eq]
      exact Nat.mod_eq_of_lt (by simp only [Common.q] at hx; show _ < 2 ^ 32; omega)
    · simp [hb, e]

end Refine.Yedoma
