import Mathlib.Tactic
import Sylvanite.Proof.Impl.FpRing
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ} {c : fp.FpCtx L} {a b : fp.Fp L} {x y : ZMod p}

theorem ofDigits_drop_le (B : ℕ) (hB : 0 < B) (l : List ℕ) (i : ℕ) :
    Nat.ofDigits B (l.drop i) ≤ Nat.ofDigits B l := by
  induction l generalizing i with
  | nil => simp
  | cons d l ih =>
    cases i with
    | zero => simp
    | succ i =>
      rw [List.drop_succ_cons, Nat.ofDigits_cons]
      exact (ih i).trans ((Nat.le_mul_of_pos_left _ hB).trans (Nat.le_add_left _ _))

theorem wordsVal_drop (w : List U64) {i : ℕ} (h : i < w.length) :
    wordsVal (w.drop i) = w[i].val + 2 ^ 64 * wordsVal (w.drop (i + 1)) := by
  unfold wordsVal; rw [List.drop_eq_getElem_cons h, List.map_cons, Nat.ofDigits_cons]

theorem bytesVal_drop (w : List U8) {i : ℕ} (h : i < w.length) :
    bytesVal (w.drop i) = w[i].val + 256 * bytesVal (w.drop (i + 1)) := by
  unfold bytesVal; rw [List.drop_eq_getElem_cons h, List.map_cons, Nat.ofDigits_cons]

theorem wordsVal_drop_le (w : List U64) (i : ℕ) : wordsVal (w.drop i) ≤ wordsVal w := by
  unfold wordsVal; rw [List.map_drop]; exact ofDigits_drop_le _ (by positivity) _ _

theorem bytesVal_drop_le (w : List U8) (i : ℕ) : bytesVal (w.drop i) ≤ bytesVal w := by
  unfold bytesVal; rw [List.map_drop]; exact ofDigits_drop_le _ (by positivity) _ _

theorem bytesVal_lt (w : List U8) : bytesVal w < 256 ^ w.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := w.map (·.val)) (by omega) (by
    intro d hd
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hd
    exact u.hBounds)
  simpa [bytesVal] using this

theorem fp_word_spec (v : Array U32 L) (w : U64) (hv : Norm v)
    (h : lv v * 2 ^ 64 + w.val < 2 ^ (29 * L.val)) :
    fp.word v w ⦃ r => Norm r ∧ lv r = lv v * 2 ^ 64 + w.val ⦄ := by
  unfold fp.word
  have hw := u64_lt w
  step as ⟨i, hi⟩
  have ei : i.val = 2 ^ 32 := by rw [hi]; simp [U64.size, U64.numBits]
  step with shr_spec 32 as ⟨j, hj⟩
  have b1 : lv v * i.val + j.val ≤ lv v * 2 ^ 64 + w.val := by rw [ei]; clear h; omega
  step with mul_add_spec v i j hv (by omega) (by omega) (b1.trans_lt h) as ⟨s, s1, s2⟩
  step as ⟨k, hk⟩
  have ek : k.val = w.val % 2 ^ 32 := by
    rw [hk]; exact Nat.and_two_pow_sub_one_eq_mod w.val 32
  rw [ei] at s2
  have b2 : lv s * i.val + k.val = lv v * 2 ^ 64 + w.val := by rw [ei]; clear h b1; omega
  apply WP.spec_mono (mul_add_spec s i k s1 (by omega) (by omega) (b2 ▸ h))
  rintro r ⟨r1, r2⟩
  exact ⟨r1, r2.trans b2⟩

theorem from_words_raw_spec (w : Slice U64) (h : wordsVal w.val < 2 ^ (29 * L.val)) :
    fp.from_words_raw L w ⦃ r => Norm r ∧ lv r = wordsVal w.val ⦄ := by
  unfold fp.from_words_raw fp.from_words_raw_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => s.2.val)
    (fun s => s.2.val ≤ w.val.length ∧ Norm s.1 ∧ lv s.1 = wordsVal (w.val.drop s.2.val))
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp.from_words_raw_loop.body
    split
    · step as ⟨j, hj⟩
      have hi : i.val = j.val + 1 := by scalar_tac
      step as ⟨u, hu⟩
      have e := wordsVal_drop w.val (i := j.val) (by omega)
      have := wordsVal_drop_le w.val j.val
      rw [← hu, ← hi, ← h3] at e
      step with fp_word_spec r u h2 (by omega) as ⟨r1, a1, a2⟩
      exact ⟨by omega, a1, by omega, by omega⟩
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2, by simpa [this] using h3⟩
  · exact ⟨by simp, norm_zero, by simp [lv_zero, wordsVal]⟩

theorem from_bytes_raw_spec (w : Slice U8) (h : bytesVal w.val < 2 ^ (29 * L.val)) :
    fp.from_bytes_raw L w ⦃ r => Norm r ∧ lv r = bytesVal w.val ⦄ := by
  unfold fp.from_bytes_raw fp.from_bytes_raw_loop
  apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => s.2.val)
    (fun s => s.2.val ≤ w.val.length ∧ Norm s.1 ∧ lv s.1 = bytesVal (w.val.drop s.2.val))
  · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold fp.from_bytes_raw_loop.body
    split
    · step as ⟨j, hj⟩
      have hi : i.val = j.val + 1 := by scalar_tac
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      have ev : v.val = u.val := by
        rw [hv, UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)]
      have e := bytesVal_drop w.val (i := j.val) (by omega)
      have := bytesVal_drop_le w.val j.val
      rw [← hu, ← hi, ← h3] at e
      have : u.val < 256 := u.hBounds
      have e256 : (256#u64).val = 256 := rfl
      step with mul_add_spec r 256#u64 v h2 (by omega) (by omega) (by rw [e256]; omega) as ⟨r1, a1, a2⟩
      exact ⟨by omega, a1, by omega, by omega⟩
    · have : i.val = 0 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨h2, by simpa [this] using h3⟩
  · exact ⟨by simp, norm_zero, by simp [lv_zero, bytesVal]⟩

@[step] theorem from_wide_spec (hc : FpCtx.WF c p) (w : Slice U64) :
    c.from_wide w ⦃ r => Fp.Rep p r (wordsVal w.val) ⦄ := by
  have hl : fp.FpCtx.from_wide_loop c w (Array.repeat L 0#u32) w.len ⦃ c' r =>
      c' = c ∧ Norm r ∧ (lv r : ZMod p) = wordsVal w.val ⦄ := by
    unfold fp.FpCtx.from_wide_loop
    have := hc.mont.ok.gt; have := hc.mont.ok.lt
    apply loop.spec_decr_nat (fun (s : Array U32 L × Usize) => s.2.val)
      (fun s => s.2.val ≤ w.val.length ∧ Norm s.1 ∧ (lv s.1 : ZMod p) = wordsVal (w.val.drop s.2.val))
    · rintro ⟨r, i⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      unfold fp.FpCtx.from_wide_loop.body
      split
      · step as ⟨j, hj⟩
        have hi : i.val = j.val + 1 := by scalar_tac
        step with mont_spec hc.mont r c.c64.v h2 hc.c64.norm hc.c64.lt as ⟨m, m1, m2, m3⟩
        step as ⟨u, hu⟩
        have := u64_lt u
        step with fp_word_spec (Array.repeat L 0#u32) u norm_zero (by rw [lv_zero]; omega) as ⟨v, v1, v2⟩
        rw [lv_zero, zero_mul, zero_add] at v2
        step with add_limbs_spec m v m1 v1 (by omega) as ⟨s, s1, s2⟩
        step with csub_mod hc.mont.norm hc.mont.eq s s1 (by omega) as ⟨t, t1, t2, t3⟩
        refine ⟨by omega, t1, ?_, by omega⟩
        have em : (lv m : ZMod p) = lv r * 2 ^ 64 :=
          hc.mont.ok.cancel (29 * L.val) (by rw [m3, hc.c64.eq]; ring)
        rw [t3, s2, v2, wordsVal_drop w.val (i := j.val) (by omega), ← hu, ← hi]
        push_cast; rw [em, h3]; ring
      · have : i.val = 0 := by scalar_tac
        simp only [WP.spec_ok]
        exact ⟨rfl, h2, by simpa [this] using h3⟩
    · exact ⟨by simp, norm_zero, by simp [lv_zero, wordsVal]⟩
  unfold fp.FpCtx.from_wide
  step with hl as ⟨c', r, h1, h2, h3⟩
  subst h1
  step with to_mont hc r h2 as ⟨m, hm⟩
  exact h3 ▸ hm

@[step] theorem from_bytes_spec (hc : FpCtx.WF c p) (s : Slice U8) :
    c.from_bytes s ⦃ r => if s.val.length = c.nbytes.val ∧ bytesVal s.val < p
      then ∃ a, r = some a ∧ Fp.Rep p a (bytesVal s.val) else r = none ⦄ := by
  unfold fp.FpCtx.from_bytes
  dsimp only
  split
  · have : s.val.length ≠ c.nbytes.val := by scalar_tac
    simp [this]
  · have hl : s.val.length = c.nbytes.val := by scalar_tac
    have hb : bytesVal s.val < 2 ^ (29 * L.val) := by
      refine (bytesVal_lt _).trans_le ?_
      rw [hl, show 256 = 2 ^ 8 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) hc.nbytes_hi
    step with from_bytes_raw_spec s hb as ⟨v, v1, v2⟩
    step with sub_borrow_spec v c.p v1 hc.mont.norm as ⟨d, k, h1, h2, h3⟩
    rw [hc.mont.eq, v2] at h2
    simp only [sylvanite_ct.public_bool, bind_tc_ok, decide_eq_true_eq]
    split
    · have : k.val = 0 := by scalar_tac
      have : ¬ bytesVal s.val < p := fun h => by rw [if_pos h] at h2; omega
      simp [this]
    · have : k.val ≠ 0 := by scalar_tac
      have : bytesVal s.val < p := by
        by_contra h; rw [if_neg h] at h2; omega
      step with to_mont hc v v1 as ⟨m, hm⟩
      rw [if_pos ⟨hl, this⟩]
      exact ⟨_, rfl, v2 ▸ hm⟩

theorem bytesVal_of_digits (l : List U8) (X : ℕ) (h : ∀ j (hj : j < l.length), l[j].val = X / 256 ^ j % 256) :
    bytesVal l = X % 256 ^ l.length := by
  induction l generalizing X with
  | nil => simp [bytesVal, Nat.mod_one]
  | cons d l ih =>
    have h0 := h 0 (by simp)
    have := ih (X / 256) fun j hj => by
      have := h (j + 1) (by simpa using hj)
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact this
    unfold bytesVal at *
    rw [List.map_cons, Nat.ofDigits_cons, this, List.length_cons, pow_succ', Nat.mod_mul]
    simpa using h0

@[step] theorem to_bytes_spec (hc : FpCtx.WF c p) (ha : Fp.Rep p a x) :
    c.to_bytes a ⦃ r => r.val.length = c.nbytes.val ∧ bytesVal r.val = x.val ⦄ := by
  unfold fp.FpCtx.to_bytes
  step with fp_plain_spec hc ha as ⟨v, v1, v2⟩
  step as ⟨r0, hr0⟩
  unfold fp.FpCtx.to_bytes_loop
  have := hc.mont.ok.lo; have := hc.mont.ok.neZero
  apply loop.spec_decr_nat
    (fun (s : Array U32 L × alloc.vec.Vec U8 × Usize) => c.nbytes.val - s.2.2.val)
    (fun s => Norm s.1 ∧ lv s.1 = x.val / 256 ^ s.2.2.val ∧ s.2.1.val.length = c.nbytes.val ∧
      ∀ j < s.2.2.val, (hj : j < s.2.1.val.length) → s.2.1.val[j].val = x.val / 256 ^ j % 256)
  · rintro ⟨u, r, i⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp.FpCtx.to_bytes_loop.body
    split
    · have hi : i.val < c.nbytes.val := by scalar_tac
      step as ⟨l, hl⟩
      step as ⟨m, hm⟩
      step as ⟨o, back, ho, hback⟩
      step as ⟨d, hd⟩
      step with shr8_spec u h1 as ⟨u1, a1, a2⟩
      step as ⟨i1, hi1⟩
      have el : l.val = lv u % 2 ^ 29 := by
        rw [lv_mod h1 (by omega), hl, g32, getElem!_pos]
      have em : m.val = l.val % 2 ^ 8 := by
        rw [hm]; exact Nat.and_two_pow_sub_one_eq_mod l.val 8
      have ed : d.val = lv u % 256 := by
        rw [hd, UScalar.cast_val_eq, em, el]; simp
      subst hback
      refine ⟨a1, by rw [a2, h2, hi1, Nat.div_div_eq_div_mul, pow_succ], by simpa using h3, ?_, by omega⟩
      intro j hj hj'
      simp only [alloc.vec.Vec.set_val_eq, List.getElem_set]
      split_ifs with e
      · rw [ed, h2, e]
      · exact h4 j (by omega) _
    · have hi : c.nbytes.val ≤ i.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨h3, ?_⟩
      rw [bytesVal_of_digits r.val x.val fun j hj => h4 j (by omega) hj, h3]
      exact Nat.mod_eq_of_lt ((ZMod.val_lt x).trans_le hc.nbytes_lo)
  · exact ⟨v1, by simpa using v2, by simp [hr0], by simp⟩

end Sylvanite.Impl
