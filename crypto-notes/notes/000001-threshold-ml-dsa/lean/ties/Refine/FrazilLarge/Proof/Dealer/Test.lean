import Refine.FrazilLarge.Statement.Dealer
import Refine.FrazilLarge.Proof.Keys.Share
/-! The small values of a key and the key test. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Share Vectors)
open large_engine.base (Ring Planes)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix Gives used matrixOf read)
open Refine.SeedEngine.Proof Calls
open Refine.Frazil (publicKey)
open Refine.Frazil.Proof.Keys (publicKey_length publicKey_take matrix_eq reds t_length nats_flat pack_length pack_inj unpackQ_some
  unpackQ_pack flat_inj flat_length flattened flattened_mut nats_inj nats_lt full_slice split_length split_lt pack_split grown)
open Refine.LargeEngine.Calls
namespace Proof.Dealer

theorem exact_word {z : ℤ} (h : |z| < 2 ^ 63) : z.bmod (2 ^ 64) = z := by
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by omega) (by omega)
theorem wadd (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact exact_word h
theorem wsub (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [core.num.I64.wrapping_sub_val_eq]; exact exact_word h
theorem wmul (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact exact_word h
theorem set_get {α : Type} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) (v : α) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split
  · subst j; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_self h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

theorem narrow (x : I64) (h : |x.val| ≤ 4) : (IScalar.cast .I32 x).val = x.val := by
  rw [abs_le] at h
  rw [IScalar.cast_val_eq, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
/-- The words hold the small values s. -/
def IsKey (l : List I64) (s : ℕ → ℤ) : Prop := l.length = 2816 ∧ ∀ i < 2816, (l[i]!).val = s i ∧ |s i| ≤ 4
theorem IsKey.at {l : Slice I64} {s : ℕ → ℤ} (h : IsKey l.val s) (i : Usize) (hi : i.val < 2816) :
    Slice.index_usize l i ⦃ x => x.val = s i.val ∧ |x.val| ≤ 4 ⦄ := by
  have := h.1
  step as ⟨x, hx⟩
  have := h.2 _ hi
  rw [getElem!_pos l.val _ (by omega), ← hx] at this
  exact ⟨this.1, this.1 ▸ this.2⟩

theorem small_spec (t : Tape) (i : ℕ) (h : ∃ k, (t (i + k)).val % 16 < 9) (st : mldsa.keccak.Stream) (hs : Gives st t i) :
    dealer.small st ⦃ v st' => v.val = 4 - ((t (i + Nat.find h)).val % 16 : ℕ) ∧ Gives st' t (i + Nat.find h + 1) ⦄ := by
  have low : ∀ b : U8, (b &&& 15#u8).val = b.val % 16 := fun b => by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have run : dealer.small_loop st (Array.make 1#usize [15#u8]) ⦃ st' b => (b.val[0]!).val = (t (i + Nat.find h)).val ∧
      Gives st' t (i + Nat.find h + 1) ⦄ := by
    unfold dealer.small_loop
    refine ghost_loop _ (fun m x => ∃ n, n + m = Nat.find h + 1 ∧ Gives x.1 t (i + n) ∧
      (x.2.val[0]!).val = if n = 0 then 15 else (t (i + (n - 1))).val) _ ?_ (Nat.find h + 1) _ ⟨0, by simp, hs, rfl⟩
    rintro m ⟨s, b⟩ ⟨n, e, hs, hb⟩
    dsimp only at hs hb
    simp only [dealer.small_loop.body, lift, ct.open, bind_tc_ok, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨x, hx⟩
    rw [getElem!_pos b.val 0 (by simp), ← hx] at hb
    split <;> rename_i c
    · have c : x.val % 16 < 9 := by rw [← low]; simpa using c
      have n0 : n ≠ 0 := fun z => by rw [if_pos z] at hb; omega
      rw [if_neg n0] at hb
      have := Nat.find_min' h (m := n - 1) (hb ▸ c)
      obtain rfl : n = Nat.find h + 1 := by omega
      exact (spec_ok _).2 (.inr ⟨_, rfl, by rw [getElem!_pos b.val 0 (by simp), ← hx, hb]; rfl, hs⟩)
    · have c : ¬ x.val % 16 < 9 := by rw [← low]; simpa using c
      have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by
        rw [if_neg (by omega), show n - 1 = Nat.find h by omega] at hb
        exact c (hb ▸ Nat.find_spec h)
      step with squeeze_array s b hs as ⟨s', y, hy, hs'⟩
      refine .inl ⟨_, m - 1, rfl, by omega, n + 1, by omega, hs', ?_⟩
      have := congrArg (fun l => (l.getD 0 0).val) hy
      rw [bytes_getD (by simp)] at this
      rw [if_neg (by omega), getElem!_pos _ 0 (by simp), this]
      simp [Mldsa.read]
  unfold dealer.small
  step with run as ⟨s, b, hb, hs⟩
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok, spec_ok, uncurry_apply_pair]
  rw [getElem!_pos b.val 0 (by simp), ← hx] at hb
  have e : (UScalar.hcast .I64 (x &&& 15#u8)).val = (x.val % 16 : ℕ) := by
    rw [UScalar.hcast_val_eq, low, Int.bmod_eq_of_le] <;> simp [IScalarTy.numBits] <;> omega
  exact ⟨by rw [wsub _ _ (by rw [e, abs_lt]; simp; omega), e, hb]; rfl, hs⟩
theorem smalls_succ {t : Tape} {n i : ℕ} {x : List ℤ × ℕ} (e : smalls t (n + 1) i = some x) : ∃ h : ∃ k, (t (i + k)).val % 16 < 9,
    x.1.getD 0 0 = 4 - ((t (i + Nat.find h)).val % 16 : ℕ) ∧ smalls t n (i + Nat.find h + 1) = some (x.1.drop 1, x.2) := by
  unfold smalls at e
  split at e
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨‹_›, rfl, hy⟩
  · cases e
/-- The residues of the values, in polynomials. -/
def InParts (a : Array Mldsa.Poly 11#usize) (s : ℕ → ℤ) (n : ℕ) : Prop := ∀ i < n, (((a.val[i / 256]!).val[i % 256]!).val : ℤ) = s i % q
theorem draw_spec (t : Tape) (x : List ℤ × ℕ) (e : smalls t 2816 0 = some x) (st : mldsa.keccak.Stream) (hs : Gives st t 0)
    (key : zeroize.Zeroizing (alloc.vec.Vec I64)) (hk : key.val.val.length = 2816) (parts : zeroize.Zeroizing (Array Mldsa.Poly 11#usize)) :
    dealer.dealt_loop0 ⟨0#usize, profile.BOTH⟩ st key parts ⦃ st' key' parts' => Gives st' t x.2 ∧ IsKey key'.val.val (x.1.getD · 0) ∧
      InParts parts'.val (x.1.getD · 0) 2816 ⦄ := by
  unfold dealer.dealt_loop0
  refine index_loop _ (fun k (s : _ × zeroize.Zeroizing (alloc.vec.Vec I64) × zeroize.Zeroizing (Array Mldsa.Poly 11#usize)) =>
    (∃ i, Gives s.1 t i ∧ smalls t (2816 - k) i = some (x.1.drop k, x.2)) ∧ s.2.1.val.val.length = 2816 ∧
      (∀ i < k, (s.2.1.val.val[i]!).val = x.1.getD i 0 ∧ |x.1.getD i 0| ≤ 4) ∧ InParts s.2.2.val (x.1.getD · 0) k)
    _ _ _ _ (by simp) ⟨⟨0, hs, e⟩, hk, nofun, nofun⟩ ?_ ?_
  · rintro k it it' ⟨s, key, parts⟩ hk e ⟨⟨i, hs, hi⟩, h1, h2, h3⟩
    dsimp only at hs h1 h2 h3
    rw [BOTH_val] at hk
    rw [show 2816 - k.val = 2816 - (k.val + 1) + 1 by omega] at hi
    obtain ⟨h, e1, e2⟩ := smalls_succ hi
    have e1 : x.1.getD k.val 0 = 4 - ((t (i + Nat.find h)).val % 16 : ℕ) := by simpa [List.getD_eq_getElem?_getD] using e1
    have := Nat.find_spec h
    have small : |x.1.getD k.val 0| ≤ 4 := by rw [e1, abs_le]; omega
    simp only [dealer.dealt_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step with small_spec t i h s hs as ⟨v, s', hv, hs'⟩
    rw [← e1] at hv
    step as ⟨_, back, _, hb⟩
    have : (back v).val.length = 2816 := by simp [hb, h1]
    step as ⟨w, hw⟩
    have ew : w = v := by simp [hw, hb]
    have ec : (IScalar.cast .I32 w).val = v.val := by rw [ew, narrow v (hv ▸ small)]
    step with Mldsa.from_signed_spec _ (by rw [ec, hv]; rw [abs_le] at small; show _ < 8380417; omega) as ⟨r, hr⟩
    step as ⟨a, ha⟩
    step as ⟨b, hb'⟩
    step as ⟨c, back1, hc, hb1⟩
    step as ⟨d, hd⟩
    refine ⟨_, rfl, ⟨_, hs', by simpa using e2⟩, by simp [hb, h1], fun j hj => ?_, fun j hj => ?_⟩
    · dsimp only
      rw [hb, alloc.vec.Vec.set_val_eq, set_get _ (by omega)]
      split
      · subst j; exact ⟨hv, small⟩
      · exact h2 j (by omega)
    · dsimp only
      rw [hb1, Array.set_val_eq, set_get _ (by simp; omega)]
      split
      · rename_i same
        rw [hd, Array.set_val_eq, set_get _ (by simp; omega)]
        split
        · rw [show j = k.val by omega, hr, ec, hv]
        · rw [hc, ← getElem!_pos parts.val.val a.val (by simp; omega), ← same]; exact h3 j (by omega)
      · exact h3 j (by omega)
  · rintro it it' ⟨s, key, parts⟩ e ⟨⟨i, hs, hi⟩, h1, h2, h3⟩
    simp only [dealer.dealt_loop0.body, e, bind_tc_ok]
    rw [BOTH_val] at hi h2 h3
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    exact (spec_ok _).2 ⟨_, rfl, hs, ⟨h1, h2⟩, h3⟩

/-- Term a of Γ_i. -/
def termAt (s : ℕ → ℤ) (i a : ℕ) : ℤ :=
  (if a % 256 + i < 256 then 1 else -1) * (if a < 1280 then 1 else 12) * s a * s (a - a % 256 + (a % 256 + i) % 256)
theorem row_spec (key : Slice I64) (s : ℕ → ℤ) (h : IsKey key.val s) (out : Array I64 128#usize) (i : Usize) (hi : i.val < 128)
    (z : (out.val[i.val]!).val = 0) : dealer.correlation_loop0_loop0 ⟨0#usize, profile.BOTH⟩ key out i ⦃ r =>
      (r.val[i.val]!).val = gammaAt s i.val ∧ |gammaAt s i.val| ≤ 2 ^ 20 ∧ ∀ j ≠ i.val, r.val[j]! = out.val[j]! ⦄ := by
  unfold dealer.correlation_loop0_loop0
  refine index_loop _ (fun k (x : Array I64 128#usize) => (x.val[i.val]!).val = ∑ a ∈ Finset.range k, termAt s i.val a ∧
    |(x.val[i.val]!).val| ≤ 192 * k ∧ ∀ j ≠ i.val, x.val[j]! = out.val[j]!) _ _ _ _ (by simp) ⟨z, by rw [z]; simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2, h3⟩
    rw [BOTH_val] at hk
    simp only [dealer.correlation_loop0_loop0.body, e, bind_tc_ok, lift, PLACES_zero]
    step as ⟨b, hb⟩
    apply spec_bind (Pₘ := fun w : I64 => w.val = if k.val < 1280 then 1 else 12)
    · split <;> rw [spec_ok] <;> split <;> first | rfl | scalar_tac
    intro w hw
    step with IsKey.at h as ⟨u, hu, bu⟩
    step as ⟨i3, h3'⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step with IsKey.at h as ⟨v, hv, bv⟩
    step as ⟨o, ho⟩
    step as ⟨i9, h9⟩
    apply spec_bind (Pₘ := fun y : I64 => y.val = (if k.val % 256 + i.val < 256 then 1 else -1) * w.val)
    · split
      · rw [spec_ok, if_pos (by scalar_tac), one_mul]
      · step as ⟨y, hy⟩
        · split at hw <;> scalar_tac
        rw [if_neg (by scalar_tac), hy]; simp
    intro y hy
    step as ⟨a, ha⟩
    have by' : |y.val| ≤ 12 := by rw [hy, hw]; split <;> split <;> simp
    have b1 : |u.val * v.val| ≤ 4 * 4 := by rw [abs_mul]; exact mul_le_mul bu bv (abs_nonneg _) (by norm_num)
    have b2 : |u.val * v.val * y.val| ≤ 4 * 4 * 12 := by rw [abs_mul]; exact mul_le_mul b1 by' (abs_nonneg _) (by norm_num)
    rw [getElem!_pos x.val i.val (by simpa using hi), ← ho] at h1 h2
    have b3 := abs_add_le o.val (u.val * v.val * y.val)
    have m1 := wmul u v (by omega)
    have m2 := wmul (core.num.I64.wrapping_mul u v) y (by rw [m1]; omega)
    have m3 := wadd o (core.num.I64.wrapping_mul (core.num.I64.wrapping_mul u v) y) (by rw [m2, m1]; omega)
    rw [m2, m1] at m3
    refine ⟨_, rfl, ?_, ?_, fun j hj => ?_⟩ <;> rw [ha, Array.set_val_eq, set_get _ (by simpa using hi)]
    · rw [if_pos rfl, m3, Finset.sum_range_succ, ← h1, termAt, hy, hw, hu, hv, h6, h5, h4, h3', hb]; ring
    · rw [if_pos rfl, m3]; push_cast; omega
    · rw [if_neg hj, h3 j hj]
  · rintro it it' x e ⟨h1, h2, h3⟩
    simp only [dealer.correlation_loop0_loop0.body, e, bind_tc_ok]
    rw [BOTH_val] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, (h1 ▸ h2 :).trans (by norm_num), h3⟩
/-- The words hold Γ. -/
def IsGamma (a : Array I64 128#usize) (s : ℕ → ℤ) (n : ℕ) : Prop := ∀ i < n, (a.val[i]!).val = gammaAt s i ∧ |gammaAt s i| ≤ 2 ^ 20
theorem correlation_spec (key : Slice I64) (s : ℕ → ℤ) (h : IsKey key.val s) : dealer.correlation key ⦃ r => IsGamma r s 128 ⦄ := by
  unfold dealer.correlation dealer.correlation_loop0
  refine index_loop _ (fun k (x : Array I64 128#usize) => IsGamma x s k ∧ ∀ j < 128, k ≤ j → (x.val[j]!).val = 0) _ _ _ _ (by simp)
    ⟨nofun, fun j hj _ => by rw [getElem!_pos _ j (by simpa using hj)]; simp only [Array.repeat_val, List.getElem_replicate]; rfl⟩ ?_ ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    rw [GAMMA_val] at hk
    simp only [dealer.correlation_loop0.body, e, bind_tc_ok]
    step with row_spec key s h x k hk (h2 _ hk le_rfl) as ⟨r, r1, r2, r3⟩
    refine ⟨_, rfl, fun j hj => ?_, fun j hj hj' => by rw [r3 j (by omega), h2 j hj (by omega)]⟩
    by_cases c : j = k.val
    · exact c ▸ ⟨r1, r2⟩
    · rw [r3 j c]; exact h1 j (by omega)
  · rintro it it' x e ⟨h1, -⟩
    simp only [dealer.correlation_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, GAMMA_val ▸ h1⟩
theorem or_neg (a b : I64) : (a ||| b).val < 0 ↔ a.val < 0 ∨ b.val < 0 := by
  have e : ∀ x : I64, x.val < 0 ↔ x.bv.msb = true := fun x => by rw [BitVec.msb_eq_toInt, decide_eq_true_iff]; rfl
  rw [e, e, e, ← Bool.or_eq_true, ← BitVec.msb_or]; rfl
theorem meets_spec (a : Array I64 128#usize) (s : ℕ → ℤ) (h : IsGamma a s 128) : dealer.meets a ⦃ r => (r = true ↔ Passes s) ⦄ := by
  have get : ∀ i : Usize, i.val < 128 → Array.index_usize a i ⦃ x => x.val = gammaAt s i.val ∧ |x.val| ≤ 2 ^ 20 ⦄ := fun i hi => by
    step as ⟨x, hx⟩
    have := h _ hi
    rw [getElem!_pos a.val _ (by simpa using hi), ← hx] at this
    exact ⟨this.1, this.1 ▸ this.2⟩
  have run : dealer.meets_loop ⟨1#usize, profile.GAMMA⟩ a 0#i64 ⦃ r => r.val = ∑ i ∈ Finset.Ico 1 128, gammaAt s i ^ 2 ∧ |r.val| ≤ 2 ^ 47 ⦄ := by
    unfold dealer.meets_loop
    refine index_loop _ (fun k (x : I64) => 1 ≤ k ∧ x.val = ∑ i ∈ Finset.Ico 1 k, gammaAt s i ^ 2 ∧ |x.val| ≤ 2 ^ 40 * k) _ _ _ _ (by simp)
      ⟨le_rfl, by simp, by simp⟩ ?_ ?_
    · rintro k it it' x hk e ⟨h0, h1, h2⟩
      rw [GAMMA_val] at hk
      simp only [dealer.meets_loop.body, e, bind_tc_ok, lift]
      step with get as ⟨u, hu, bu⟩
      step with get as ⟨v, hv, bv⟩
      have b1 : |u.val * v.val| ≤ 2 ^ 20 * 2 ^ 20 := by rw [abs_mul]; exact mul_le_mul bu bv (abs_nonneg _) (by norm_num)
      have b3 := abs_add_le x.val (u.val * v.val)
      have m1 := wmul u v (by omega)
      have m3 := wadd x (core.num.I64.wrapping_mul u v) (by rw [m1]; omega)
      rw [m1] at m3
      exact ⟨_, rfl, by omega, by rw [m3, Finset.sum_Ico_succ_top h0, ← h1, hu, hv, sq], by rw [m3]; push_cast; omega⟩
    · rintro it it' x e ⟨-, h1, h2⟩
      simp only [dealer.meets_loop.body, e, bind_tc_ok]
      rw [GAMMA_val] at h1 h2
      exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans (by norm_num)⟩
  have c0 : Array.index_usize key.CAPS 0#usize = .ok 138100#u64 := by simp [Array.index_usize, key.CAPS]
  have c1 : Array.index_usize key.CAPS 1#usize = .ok 1912958658#u64 := by simp [Array.index_usize, key.CAPS]
  unfold dealer.meets Passes
  step with run as ⟨r, hr, br⟩
  simp only [c0, c1, bind_tc_ok, lift]
  step with get as ⟨g, hg, bg⟩
  step as ⟨z, hz⟩
  have e0 : (UScalar.hcast .I64 138100#u64).val = 138100 := rfl
  have e1 : (UScalar.hcast .I64 1912958658#u64).val = 1912958658 := rfl
  rw [abs_le] at br bg
  have m0 := wsub (UScalar.hcast .I64 138100#u64) g (by rw [e0, abs_lt]; omega)
  have m1 := wsub (UScalar.hcast .I64 1912958658#u64) r (by rw [e1, abs_lt]; omega)
  rw [decide_eq_true_iff, IScalar.eq_equiv, hz, Scalar.shr_sign _ (by rfl), ← hr, ← show g.val = gammaAt s 0 from hg]
  simp only [or_neg, m0, m1, e0, e1]
  split <;> simp <;> omega

end Proof.Dealer
end Refine.FrazilLarge
