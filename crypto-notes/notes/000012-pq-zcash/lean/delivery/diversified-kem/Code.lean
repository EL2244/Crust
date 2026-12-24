/- Decoding: the decoder inverts the encoder under the four-sum premise. -/
import Defs
set_option linter.deprecated false
namespace DiversifiedKem

theorem len_succ (k : ℕ) : len (k + 1) = len k + len k := by unfold len; rw [pow_succ]; omega
theorem len_ge (k : ℕ) : 4 ≤ len k := by
  unfold len; have : 0 < 2 ^ k := Nat.pos_of_ne_zero (by positivity); omega
theorem len6 : len 6 = 256 := by decide
theorem pos6 : pos 6 = 247 := by decide

theorem xr_congr {f g : ℕ → Bool} : ∀ n, (∀ i, i < n → f i = g i) → xr f n = xr g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [xr]; rw [xr_congr n (fun i hi => h i (by omega)), h n (by omega)]

theorem xr_one {f g : ℕ → Bool} {m : ℕ} (hm : f m = !(g m)) :
    ∀ n, m < n → (∀ i, i < n → i ≠ m → f i = g i) → xr f n = !(xr g n)
  | 0, h, _ => by omega
  | n + 1, h, hi => by
    simp only [xr]
    by_cases e : m = n
    · subst e
      rw [xr_congr m (fun i hi' => hi i (by omega) (by omega)), hm]
      cases xr g m <;> cases g m <;> rfl
    · rw [xr_one hm n (by omega) (fun i a b => hi i (by omega) b), hi n (by omega) (fun a => e a.symm)]
      cases xr g n <;> cases g n <;> rfl

/-- the appended block has even weight -/
theorem gEnc_even (mu : ℕ → Bool) (k : ℕ) : xr (gEnc mu k) (len k) = false := by
  obtain ⟨m, hm⟩ : ∃ m, len k = m + 1 := ⟨len k - 1, by have := len_ge k; omega⟩
  have h1 : xr (gEnc mu k) m = xr (fun j => mu (pos k + j)) m :=
    xr_congr m (fun i hi => by unfold gEnc; rw [if_pos (by omega)])
  have h2 : gEnc mu k m = xr (fun j => mu (pos k + j)) m := by
    unfold gEnc; rw [if_neg (by omega), hm]; rfl
  rw [hm]; simp only [xr]; rw [h1, h2]; simp

/-- argmin is the least index of least size -/
theorem argmin_spec (y : ℕ → ℤ) : ∀ m, argmin y m ≤ m ∧ (∀ i, i ≤ m → |y (argmin y m)| ≤ |y i|) ∧
    (∀ i, i < argmin y m → |y (argmin y m)| < |y i|)
  | 0 => ⟨le_rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                 exact le_rfl, fun i hi => by simp [argmin] at hi⟩
  | m + 1 => by
    obtain ⟨a, b, c⟩ := argmin_spec y m
    simp only [argmin]
    split_ifs with h
    · refine ⟨le_rfl, fun i hi => ?_, fun i hi => lt_of_lt_of_le h (b i (by omega))⟩
      by_cases e : i = m + 1
      · rw [e]
      · exact le_trans h.le (b i (by omega))
    · refine ⟨by omega, fun i hi => ?_, c⟩
      by_cases e : i = m + 1
      · rw [e]; exact not_lt.mp h
      · exact b i (by omega)

/-- a value going down is at least the smaller signed parent -/
theorem down_ge (n : ℕ) (L : ℕ → ℤ) (i : ℕ) (a b : Bool) :
    sg (xor a b) (L i) ≤ sg a (down n L i) ∨ sg b (L (n + i)) ≤ sg a (down n L i) := by
  unfold down sg
  simp only [abs_eq_max_neg]
  generalize L i = x; generalize L (n + i) = y
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> cases a <;> cases b <;> simp only [hx, hy] <;>
    simp only [decide_true, decide_false, Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_true, if_false] <;> omega

theorem up_eq (a b : Bool) (x y : ℤ) : sg b (y + sg a x) = sg (xor a b) x + sg b y := by
  cases a <;> cases b <;> simp [sg] <;> ring

theorem sg_pos {b : Bool} {x : ℤ} (h : 0 < sg b x) : decide (x < 0) = b := by
  cases b <;> simp [sg] at h ⊢ <;> omega
theorem sg_abs (b : Bool) (x : ℤ) : |sg b x| = |x| := by cases b <;> simp [sg]

/-- the parity step: any two signed values sum above 0, b has even weight -/
theorem parity_step (n : ℕ) (y : ℕ → ℤ) (b : ℕ → Bool) (hb : xr b n = false)
    (h : ∀ i j, i < n → j < n → i ≠ j → 0 < sg (b i) (y i) + sg (b j) (y j)) (i : ℕ) (hi : i < n) :
    (if xr (fun i => decide (y i < 0)) n = true ∧ i = argmin y (n - 1) then !(decide (y i < 0))
      else decide (y i < 0)) = b i := by
  by_cases hall : ∀ j, j < n → decide (y j < 0) = b j
  · rw [xr_congr n hall, hb, if_neg (by simp)]; exact hall i hi
  · push Not at hall
    obtain ⟨m, hm, hne⟩ := hall
    have hm0 : sg (b m) (y m) ≤ 0 := not_lt.mp (fun c => hne (sg_pos c))
    have hoth : ∀ j, j < n → j ≠ m → decide (y j < 0) = b j := fun j hj e =>
      sg_pos (by have := h j m hj hm e; omega)
    have hflip : decide (y m < 0) = !(b m) := by
      revert hne; cases decide (y m < 0) <;> cases b m <;> simp
    have hpar : xr (fun i => decide (y i < 0)) n = true := by
      rw [xr_one (f := fun i => decide (y i < 0)) (g := b) hflip n hm hoth, hb]; rfl
    have harg : argmin y (n - 1) = m := by
      by_contra e
      obtain ⟨a, c, -⟩ := argmin_spec y (n - 1)
      have h1 := c m (by omega)
      have h2 := h _ m (by omega) hm e
      rw [← sg_abs (b m) (y m), ← sg_abs (b (argmin y (n - 1))) (y (argmin y (n - 1))),
        abs_eq_max_neg, abs_eq_max_neg] at h1
      omega
    rw [hpar, harg]
    by_cases e : i = m
    · subst e; rw [if_pos ⟨rfl, rfl⟩, hflip]; simp
    · rw [if_neg (fun c => e c.2)]; exact hoth i hi e

theorem C_lo (mu : ℕ → Bool) (k i : ℕ) (h : i < len k) :
    C mu (k + 1) i = xor (C mu k i) (gEnc mu k i) := by simp only [C, step, if_pos h]
theorem C_hi (mu : ℕ → Bool) (k i : ℕ) : C mu (k + 1) (len k + i) = gEnc mu k i := by
  simp only [C, step]; rw [if_neg (by omega)]; congr 1; omega

/-- If any four distinct inputs, signed by their true code bits, sum above 0, the decoder
returns the seed bits (others 0) and the codeword. -/
theorem dec_correct (mu : ℕ → Bool) : ∀ (k : ℕ) (L : ℕ → ℤ),
    Pos4 (len k) (fun i => sg (C mu k i) (L i)) →
    (∀ j, (dec k L).1 j = if j < pos k then mu j else false) ∧
      (∀ i, i < len k → (dec k L).2 i = C mu k i)
  | 0, L, h => by
    have h0 := h 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hb : decide (L 0 + L 1 + L 2 + L 3 < 0) = mu 0 := by
      apply sg_pos; revert h0; simp only [C]; cases mu 0 <;> simp [sg] <;> omega
    refine ⟨fun j => ?_, fun i _ => hb⟩
    have hp : pos 0 = 1 := rfl
    simp only [dec, hb]
    by_cases e : j = 0
    · rw [if_pos e, if_pos (by omega), e]
    · rw [if_neg e, if_neg (by omega)]
  | k + 1, L, h => by
    have hl := len_succ k
    have h4 := len_ge k
    -- each value going down has a parent that it dominates
    have hpar : ∀ i, i < len k → ∃ p, (p = i ∨ p = len k + i) ∧
        sg (C mu (k + 1) p) (L p) ≤ sg (C mu k i) (down (len k) L i) := fun i hi => by
      rcases down_ge (len k) L i (C mu k i) (gEnc mu k i) with c | c
      · exact ⟨i, Or.inl rfl, by rw [C_lo mu k i hi]; exact c⟩
      · exact ⟨len k + i, Or.inr rfl, by rw [C_hi]; exact c⟩
    have hd : Pos4 (len k) (fun i => sg (C mu k i) (down (len k) L i)) := by
      intro a b c d ha hb hc hd _ _ _ _ _ _
      obtain ⟨a', a1, a2⟩ := hpar a ha
      obtain ⟨b', b1, b2⟩ := hpar b hb
      obtain ⟨c', c1, c2⟩ := hpar c hc
      obtain ⟨d', d1, d2⟩ := hpar d hd
      have := h a' b' c' d' (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      simp only at this ⊢
      omega
    obtain ⟨ih1, ih2⟩ := dec_correct mu k _ hd
    have hg := parity_step (len k)
      (fun i => L (len k + i) + sg ((dec k (down (len k) L)).2 i) (L i)) (gEnc mu k) (gEnc_even mu k)
      (fun i j hi hj e => by
        have := h i (len k + i) j (len k + j) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        simp only [C_hi, C_lo mu k i hi, C_lo mu k j hj] at this
        simp only [ih2 i hi, ih2 j hj, up_eq]
        omega)
    refine ⟨fun j => ?_, fun i hi => ?_⟩
    · have hp : pos (k + 1) = pos k + len k - 1 := rfl
      simp only [dec]
      by_cases e : pos k ≤ j ∧ j < pos k + len k - 1
      · rw [if_pos e, hg (j - pos k) (by omega), if_pos (by omega)]
        unfold gEnc; rw [if_pos (by omega)]; congr 1; omega
      · rw [if_neg e, ih1 j]
        by_cases e2 : j < pos k
        · rw [if_pos e2, if_pos (by omega)]
        · rw [if_neg e2, if_neg (by omega)]
    · simp only [dec, C, step]
      by_cases e : i < len k
      · rw [if_pos e, if_pos e, hg i e, ih2 i e]
      · rw [if_neg e, if_neg e, hg (i - len k) (by omega)]

/-- inp is the floor -/
theorem inp_floor (z : ℤ) : 2 ^ 10 * inp z ≤ 2 ^ 30 - |z| ∧ 2 ^ 30 - |z| < 2 ^ 10 * (inp z + 1) := by
  unfold inp; omega
theorem cen_spec (x : ℤ) : -2 ^ 31 ≤ cen x ∧ cen x < 2 ^ 31 ∧ (cen x - x) % 2 ^ 32 = 0 := by
  unfold cen; omega

/-- one signed input; N is any integer, so wrap-around and z = -2^31 are covered -/
theorem inp_ge (c : Bool) (z N : ℤ) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31)
    (h3 : (z - (2 ^ 31 * bit c + N)) % 2 ^ 32 = 0) : 2 ^ 30 - |N| - 1023 ≤ 2 ^ 10 * sg c (inp z) := by
  unfold inp sg
  simp only [abs_eq_max_neg]
  cases c <;> simp only [bit, Bool.false_eq_true, if_true, if_false] at h3 ⊢ <;> omega

/-- With the least slack that works, 4093 ≤ 2^12 -/
theorem noise_pos4 (n : ℕ) (c : ℕ → Bool) (z N : ℕ → ℤ) (B : ℤ) (hB : B ≤ 2 ^ 32 - 4093)
    (hz : ∀ i, i < n → -2 ^ 31 ≤ z i ∧ z i < 2 ^ 31 ∧ (z i - (2 ^ 31 * bit (c i) + N i)) % 2 ^ 32 = 0)
    (hN : Small4 n B N) : Pos4 n (fun i => sg (c i) (inp (z i))) := by
  intro a b d e ha hb hd he h1 h2 h3 h4 h5 h6
  have := hN a b d e ha hb hd he h1 h2 h3 h4 h5 h6
  have a1 := inp_ge _ _ _ (hz a ha).1 (hz a ha).2.1 (hz a ha).2.2
  have a2 := inp_ge _ _ _ (hz b hb).1 (hz b hb).2.1 (hz b hb).2.2
  have a3 := inp_ge _ _ _ (hz d hd).1 (hz d hd).2.1 (hz d hd).2.2
  have a4 := inp_ge _ _ _ (hz e he).1 (hz e he).2.1 (hz e he).2.2
  simp only
  omega

theorem dec_noise (mu : ℕ → Bool) (k : ℕ) (z N : ℕ → ℤ)
    (hz : ∀ i, i < len k →
      -2 ^ 31 ≤ z i ∧ z i < 2 ^ 31 ∧ (z i - (2 ^ 31 * bit (C mu k i) + N i)) % 2 ^ 32 = 0)
    (hN : Small4 (len k) (2 ^ 32 - 2 ^ 12) N) (j : ℕ) :
    (dec k (fun i => inp (z i))).1 j = if j < pos k then mu j else false :=
  (dec_correct mu k _ (noise_pos4 _ _ z N _ (by norm_num) hz hN)).1 j

/-- Good coins decode at length 256, for any slack s ≥ 4093 (the scheme takes 2^12 = 4096) -/
theorem good_decodes (s : ℤ) (hs : 4093 ≤ s) (mu : ℕ → Bool) (hmu : ∀ j, 247 ≤ j → mu j = false)
    (N : ℕ → ℤ) (hN : Small4 256 (2 ^ 32 - s) N) :
    (dec 6 (fun i => inp (cen (2 ^ 31 * bit (C mu 6 i) + N i)))).1 = mu := by
  funext j
  rw [(dec_correct mu 6 _ (noise_pos4 _ _ _ N _ (by omega) (fun i _ => cen_spec _) hN)).1 j, pos6]
  split_ifs with h
  · rfl
  · exact (hmu j (by omega)).symm

#print axioms dec_correct
#print axioms argmin_spec
#print axioms noise_pos4
#print axioms dec_noise
#print axioms good_decodes
end DiversifiedKem
