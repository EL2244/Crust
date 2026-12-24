import Refine.NunatakCores.Proof.Sign.Base
import Refine.SeedEngine.Proof.Roots.Base
/-! # Words modulo a power of two, and their pads -/
noncomputable section
namespace Refine.NunatakCores.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Fips204
open Refine.SeedEngine.Batch (listed)
open Common (Bytes)
open Refine.Mldsa (read rq Gives AllRed vq)
open Refine.SeedEngine.Proof.Roots (vget sget vmut set_same set_other)

/-- A loop that writes place i of a vector at turn i, from the value that stood there. -/
theorem each_place {β : Type} (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) β))
    (fin : alloc.vec.Vec U32 → β) (P : ℕ → U32 → Prop) (n : Usize) (s : alloc.vec.Vec U32) (hn : s.val.length = n.val)
    (hs : ∀ (i : Usize) it it' (x : alloc.vec.Vec U32), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = n.val →
      x.val[i.val]! = s.val[i.val]! → body (it, x) ⦃ r => ∃ v, P i.val v ∧ r = .cont (it', x.set i v) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done (fin x) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ y : alloc.vec.Vec U32, r = fin y ∧ y.val.length = n.val ∧ ∀ i < n.val, P i y.val[i]! ⦄ := by
  refine index_loop body (fun k x => x.val.length = n.val ∧ (∀ j < k, P j x.val[j]!) ∧ ∀ j, k ≤ j → x.val[j]! = s.val[j]!) _ _ n s
    (by simp) ⟨hn, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h0, h1, h2⟩
    refine spec_mono (hs i it it' x hi e h0 (h2 _ le_rfl)) ?_
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨_, rfl, by simp [h0], fun j hj => ?_, fun j hj => ?_⟩
    · rw [alloc.vec.Vec.set_val_eq]
      by_cases c : j = i.val
      · rw [c, set_same (by omega)]; exact hv
      · rw [set_other _ (Ne.symm c)]; exact h1 j (by omega)
    · rw [alloc.vec.Vec.set_val_eq, set_other _ (by omega)]; exact h2 j (by omega)
  · rintro it it' x e ⟨h0, h1, -⟩
    exact spec_mono (hd it it' x e) fun _ h => ⟨_, h, x, rfl, h0, h1⟩

theorem nonce_val : profile.NONCE.val = 1280 := by unfold profile.NONCE; rfl
theorem size32 : UScalar.size .U32 = 2 ^ 32 := Scalar.size_eq

/-- The words agree with the integers x modulo 2^32. -/
def Agree (w : List U32) (x : ℕ → ℤ) : Prop := w.length = 1280 ∧ ∀ i < 1280, ((w[i]!).val : ℤ) ≡ x i [ZMOD 2 ^ 32]

theorem add_word (a b : U32) : ((core.num.U32.wrapping_add a b).val : ℤ) ≡ a.val + b.val [ZMOD 2 ^ 32] := by
  rw [core.num.U32.wrapping_add_val_eq, size32]; push_cast; exact Int.mod_modEq _ _

theorem first_loop (a : items.Attempt) (u : Slice U8) (v : alloc.vec.Vec U32) (hm : a.mask.val.length = 1280) (hu : u.val.length = 1280)
    (hv : v.val.length = 1280) : sign.Step.release_loop0 ⟨0#usize, profile.NONCE⟩ a u v
      ⦃ a' r => a' = a ∧ Agree r.val fun i => 8 * (a.mask.val[i]!).val + (u.val[i]!).val ⦄ := by
  unfold sign.Step.release_loop0
  refine spec_mono (each_place _ (fun y => (a, y)) (fun i x => (x.val : ℤ) ≡ 8 * (a.mask.val[i]!).val + (u.val[i]!).val [ZMOD 2 ^ 32]) _ v
    (hv.trans nonce_val.symm) ?_ ?_) ?_
  · intro i it it' x hi e hx _
    rw [nonce_val] at hi hx
    simp only [sign.Step.release_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    rw [vget a.mask i (by omega), bind_tc_ok, sget u i (by omega), bind_tc_ok, vmut x i (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, ?_, rfl⟩
    refine (add_word _ _).trans (Int.ModEq.add ?_ ?_)
    · rw [core.num.U32.wrapping_mul_val_eq, size32]
      have := IScalar.hcast_val_eq .U32 a.mask.val[i.val]!
      simp only [UScalarTy.numBits] at this
      push_cast
      refine (Int.mod_modEq _ _).trans ?_
      rw [mul_comm]
      refine Int.ModEq.mul (by rfl) ?_
      rw [this, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      exact Int.mod_modEq _ _
    · rw [show (UScalar.cast .U32 u.val[i.val]!).val = (u.val[i.val]!).val by simp]
  · intro it it' x e
    simp only [sign.Step.release_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨y, rfl, h1, h2⟩
    rw [nonce_val] at h1 h2
    exact ⟨rfl, h1, h2⟩

theorem last_loop (v : alloc.vec.Vec U32) (w : Usize) (hw : w.val ≤ 31) (hv : v.val.length = 1280) :
    sign.Step.release_loop3 ⟨0#usize, profile.NONCE⟩ v w
      ⦃ r => r.val.length = 1280 ∧ ∀ i < 1280, (r.val[i]!).val = (v.val[i]!).val % 2 ^ w.val ⦄ := by
  unfold sign.Step.release_loop3
  refine spec_mono (each_place _ id (fun i x => x.val = (v.val[i]!).val % 2 ^ w.val) _ v (hv.trans nonce_val.symm) ?_ ?_) ?_
  · intro i it it' x hi e hx hx'
    rw [nonce_val] at hi hx
    simp only [sign.Step.release_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Deal.one_shl w (by omega)) fun o ho => ?_
    have := Nat.one_le_two_pow (n := w.val)
    step as ⟨m, hm⟩
    rw [Roots.vmut' x i (by omega), bind_tc_ok]
    simp only [lift, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, ?_, rfl⟩
    rw [hx', Scalar.and_low (k := w.val) (by rw [hm, ho])]
  · intro it it' x e
    simp only [sign.Step.release_loop3.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨y, rfl, h1, h2⟩
    rw [nonce_val] at h1 h2
    exact ⟨h1, h2⟩

theorem joint_loop (a : items.Attempt) (v : alloc.vec.Vec U32) (weight : U32) {w : SeedEngine.Fq} {x : ℕ → SeedEngine.Fq}
    (hw : IsQ weight w) (hj : a.joint.val.length = 1280 ∧ Red a.joint.val) (hv : v.val.length = 1280)
    (hx : ∀ i < 1280, IsQ v.val[i]! (x i)) : sign.Step.release_loop1 ⟨0#usize, profile.NONCE⟩ a v weight
      ⦃ r => r.val.length = 1280 ∧ ∀ i < 1280, IsQ r.val[i]! (x i + w * res a.joint.val[i]!) ⦄ := by
  unfold sign.Step.release_loop1
  refine spec_mono (each_place _ id (fun i y => IsQ y (x i + w * res a.joint.val[i]!)) _ v (hv.trans nonce_val.symm) ?_ ?_) ?_
  · intro i it it' y hi e hy hy'
    rw [nonce_val] at hi hy
    simp only [sign.Step.release_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [vget y i (by omega), bind_tc_ok, vget a.joint i (by omega), bind_tc_ok, hy']
    refine spec_bind (mulQ_spec _ _ hw ⟨Residue.red_get hj.2 _, rfl⟩) fun p hp => ?_
    refine spec_bind (addQ_spec _ _ (hx _ hi) hp) fun s hs => ?_
    rw [vmut y i (by omega), bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, hs, rfl⟩
  · intro it it' x e
    simp only [sign.Step.release_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro _ ⟨y, rfl, h1, h2⟩
    rw [nonce_val] at h1 h2
    exact ⟨h1, h2⟩

/-- One polynomial of pads. -/
theorem shift_part (v : Slice U32) (add : Bool) (p : Usize) (part : Mldsa.Poly) {x : ℕ → ℤ} (hp : p.val < 5) (hv : Agree v.val x) :
    sign.shift_words_loop0_loop0 ⟨0#usize, 256#usize⟩ v add p part ⦃ r => Agree r.val fun i =>
      x i + if 256 * p.val ≤ i ∧ i < 256 * p.val + 256 then (if add then 1 else -1) * ((part.val[i - 256 * p.val]!).val : ℤ) else 0 ⦄ := by
  unfold sign.shift_words_loop0_loop0
  refine index_loop _ (fun k (r : Slice U32) => Agree r.val fun i =>
    x i + if 256 * p.val ≤ i ∧ i < 256 * p.val + k then (if add then 1 else -1) * ((part.val[i - 256 * p.val]!).val : ℤ) else 0)
    _ _ _ _ (by simp) ⟨hv.1, fun i hi => by simpa [show ¬ (256 * p.val ≤ i ∧ i < 256 * p.val) by omega] using hv.2 i hi⟩ ?_ ?_
  · rintro j it it' r hj e ⟨h1, h2⟩
    have hj : j.val < 256 := hj
    simp only [sign.shift_words_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    apply spec_bind (Pₘ := fun y : U32 => (y.val : ℤ) ≡ (if add then 1 else -1) * ((part.val[j.val]!).val : ℤ) [ZMOD 2 ^ 32])
    · cases add
      · simp only [Bool.false_eq_true, if_false]
        refine spec_bind (Residue.at_spec part j hj) fun y hy => spec_mono (core.num.U32.wrapping_neg_spec y) fun z hz => ?_
        have : y.val ≤ 2 ^ 32 := y.hBounds.le
        rw [hz, ← hy, Int.natCast_mod, Nat.cast_sub this]; push_cast
        refine (Int.mod_modEq _ _).trans ?_
        rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
      · simp only [if_true, one_mul]
        exact spec_mono (Residue.at_spec part j hj) fun y hy => by rw [hy]
    intro y hy
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    rw [sget r i1 (by omega), bind_tc_ok]
    simp only [lift, bind_tc_ok]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨s, hs⟩
    refine ⟨_, rfl, by simp [hs, h1], fun t ht => ?_⟩
    rw [hs, Slice.set_val_eq]
    by_cases c : t = i5.val
    · have := h2 t ht
      dsimp only at this ⊢
      rw [if_neg (show ¬ (256 * p.val ≤ t ∧ t < 256 * p.val + j.val) by omega), add_zero] at this
      rw [c, set_same (by omega), if_pos (show 256 * p.val ≤ i5.val ∧ i5.val < 256 * p.val + (j.val + 1) by omega), show i5.val - 256 * p.val = j.val by omega, show i1.val = i5.val by omega, ← c]
      exact (add_word _ _).trans (this.add hy)
    · rw [set_other _ (Ne.symm c)]
      refine (h2 t ht).trans ?_
      dsimp only
      rw [if_congr (show 256 * p.val ≤ t ∧ t < 256 * p.val + j.val ↔ 256 * p.val ≤ t ∧ t < 256 * p.val + (j.val + 1) by omega) rfl rfl]
  · intro it it' r e h
    simp only [sign.shift_words_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨r, rfl, h⟩

theorem read_part (t : Tape) (a n N : ℕ) (h : a + n ≤ N) : read t a n = ((read t 0 N).drop a).take n := by
  refine List.ext_getElem (by simp [Mldsa.read]; omega) fun i h1 h2 => ?_
  simp [Mldsa.read]
/-- A value of a packed vector, read from the part that holds it. -/
theorem digit_part (t : Tape) (w p j : ℕ) (hp : p < 5) (hj : j < 256) :
    number (read t (32 * w * p) (32 * w)) / 2 ^ (w * j) % 2 ^ w = number (read t 0 (160 * w)) / 2 ^ (w * (256 * p + j)) % 2 ^ w := by
  rw [read_part t _ _ (160 * w) (by nlinarith), Take.number_take, Take.number_drop, show (256 : ℕ) = 2 ^ 8 by norm_num, ← pow_mul, ← pow_mul]
  refine Nat.eq_of_testBit_eq fun b => ?_
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases c : b < w
  · have : b + w * j < 8 * (32 * w) := by nlinarith
    simp only [c, this, decide_true, Bool.true_and]
    congr 1; ring
  · simp [c]

theorem wiped {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (hf : ∀ x, ∃ y, inst.zeroize x = ok y) (a : Std.Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := Mldsa.array_zeroize_returns inst hf a
  rw [hb]; exact (spec_ok _).2 trivial

theorem shift_words_spec (v : Slice U32) (s : mldsa.keccak.Stream) (pad : Slice U8) (w : Usize) (add : Bool) {t : Tape} {x : ℕ → ℤ}
    (h1 : 1 ≤ w.val) (h2 : w.val ≤ 31) (hs : Gives s t 0) (hpad : pad.val.length = 32 * w.val) (hv : Agree v.val x) :
    sign.shift_words v s pad w add ⦃ r _ pad' => pad'.val.length = 32 * w.val ∧ Agree r.val fun i =>
      x i + (if add then 1 else -1) * (number (read t 0 (160 * w.val)) / 2 ^ (w.val * i) % 2 ^ w.val : ℕ) ⦄ := by
  unfold sign.shift_words sign.shift_words_loop0
  refine index_loop _ (fun k (z : Slice U32 × mldsa.keccak.Stream × Slice U8) => Gives z.2.1 t (32 * w.val * k) ∧
    z.2.2.val.length = 32 * w.val ∧ Agree z.1.val fun i => x i + if i < 256 * k then
      (if add then 1 else -1 : ℤ) * (number (read t 0 (160 * w.val)) / 2 ^ (w.val * i) % 2 ^ w.val : ℕ) else 0)
    _ _ _ _ (by simp) ⟨by simpa using hs, hpad, by simpa using hv⟩ ?_ ?_
  · rintro p it it' ⟨r, st, b⟩ hp e ⟨g, l, hr⟩
    have hp : p.val < 5 := hp
    dsimp only at g l hr
    simp only [sign.shift_words_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Mldsa.squeeze_spec st b g) ?_
    rintro ⟨st', b'⟩ ⟨l', eb, g'⟩
    simp only [uncurry_apply_pair] at l' eb g' ⊢
    have ew : (UScalar.cast .U32 w).val = w.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    simp only [lift, bind_tc_ok]
    refine spec_bind (Mldsa.unpack_spec b' 0#usize _ (by omega) (by omega) (by simp [ew]; omega)) fun part ⟨_, hpart⟩ => ?_
    refine spec_bind (shift_part r add p part hp hr) fun r' hr' => ?_
    refine spec_bind (wiped _ (fun _ => ⟨_, rfl⟩) part) fun _ _ => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [mul_add, mul_one]; exact l ▸ g', by rw [l', l], hr'.1, fun i hi => (hr'.2 i hi).trans ?_⟩
    dsimp only
    by_cases c : 256 * p.val ≤ i ∧ i < 256 * p.val + 256
    · have e1 := Mldsa.ri_getElem part (i - 256 * p.val) (by omega)
      have e2 := simpleBitUnpack_get (bytes b'.val) (2 ^ w.val - 1) ⟨i - 256 * p.val, by omega⟩
      rw [ew, show Fips204.part (bytes b'.val) (0#usize).val (32 * w.val) = bytes b'.val by
        simp only [Fips204.part]; rw [show (0#usize).val = 0 from rfl, List.drop_zero, List.take_of_length_le (by simp; omega)]] at hpart
      rw [← hpart, Mldsa.bitlen_mask, eb, l] at e2
      have e3 := digit_part t w.val p.val (i - 256 * p.val) hp (by omega)
      rw [show 256 * p.val + (i - 256 * p.val) = i by omega] at e3
      rw [if_pos c, if_neg (show ¬ i < 256 * p.val by omega), if_pos (show i < 256 * (p.val + 1) by omega), add_zero, ← e1, ← e3]
      have e4 : (Mldsa.ri part)[i - 256 * p.val]'(by omega) = (number (read t (32 * w.val * p.val) (32 * w.val)) / 2 ^ (w.val * (i - 256 * p.val)) % 2 ^ w.val : ℕ) := e2
      rw [e4]
    · rw [if_neg c, add_zero, if_congr (show i < 256 * p.val ↔ i < 256 * (p.val + 1) by omega) rfl rfl]
  · rintro it it' ⟨r, st, b⟩ e ⟨g, l, hr⟩
    simp only [sign.shift_words_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, l, hr.1, fun i hi => (hr.2 i hi).trans ?_⟩
    dsimp only
    rw [if_pos (show i < 256 * (5#usize).val by simpa using hi)]

end Refine.NunatakCores.Proof.Sign
