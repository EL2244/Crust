/- The encoding and decoding loops at length 256, their equality with the recursive forms, and the distance of the code. -/
import Code
set_option linter.deprecated false
namespace DiversifiedKem

/-- C(mu), the encoding loop with state (p, w) -/
def loopC (mu : ℕ → Bool) : ℕ → Bool :=
  ([4, 8, 16, 32, 64, 128].foldl (fun (s : ℕ × (ℕ → Bool)) n =>
    let g := fun i => if i < n - 1 then mu (s.1 + i) else xr (fun j => mu (s.1 + j)) (n - 1)
    (s.1 + n - 1, step n s.2 g)) (1, fun _ => mu 0)).2
theorem loopC_eq (mu : ℕ → Bool) : loopC mu = C mu 6 := rfl

/-- g after the parity flip -/
def gDec (n : ℕ) (L : ℕ → ℤ) (w : ℕ → Bool) : ℕ → Bool :=
  let y := fun i => L (n + i) + sg (w i) (L i)
  fun i => if xr (fun i => decide (y i < 0)) n = true ∧ i = argmin y (n - 1) then !(decide (y i < 0))
    else decide (y i < 0)
/-- one step going up, state (p, bits, w), reading L_2n -/
def up (s : ℕ × (ℕ → Bool) × (ℕ → Bool)) (x : ℕ × (ℕ → ℤ)) : ℕ × (ℕ → Bool) × (ℕ → Bool) :=
  let g := gDec x.1 x.2 s.2.2
  (s.1 + x.1 - 1, fun j => if s.1 ≤ j ∧ j < s.1 + x.1 - 1 then g (j - s.1) else s.2.1 j, step x.1 s.2.2 g)
/-- the decoder, as two loops -/
def loopDec (L256 : ℕ → ℤ) : ℕ → Bool :=
  let L128 := down 128 L256
  let L64 := down 64 L128
  let L32 := down 32 L64
  let L16 := down 16 L32
  let L8 := down 8 L16
  let L4 := down 4 L8
  let b := decide (L4 0 + L4 1 + L4 2 + L4 3 < 0)
  ([(4, L8), (8, L16), (16, L32), (32, L64), (64, L128), (128, L256)].foldl up
    (1, fun j => if j = 0 then b else false, fun _ => b)).2.1
theorem dec_succ (k : ℕ) (L : ℕ → ℤ) :
    (pos (k + 1), dec (k + 1) L) = up (pos k, dec k (down (len k) L)) (len k, L) := rfl
theorem loopDec_eq (L : ℕ → ℤ) : loopDec L = (dec 6 L).1 := by
  change _ = (pos 6, dec 6 L).2.1
  rw [dec_succ 5, dec_succ 4, dec_succ 3, dec_succ 2, dec_succ 1, dec_succ 0]
  rfl

/-- Decoding, on the two loops of the decoder -/
theorem loop_good_decodes (mu : ℕ → Bool) (hmu : ∀ j, 247 ≤ j → mu j = false)
    (N : ℕ → ℤ) (hN : Small4 256 (2 ^ 32 - 2 ^ 12) N) :
    loopDec (fun i => inp (cen (2 ^ 31 * bit (loopC mu i) + N i))) = mu := by
  rw [loopDec_eq, loopC_eq]; exact good_decodes _ (by norm_num) mu hmu N hN

theorem pos_mono (k : ℕ) : pos k ≤ pos (k + 1) := by
  have := len_ge k; have hp : pos (k + 1) = pos k + len k - 1 := rfl
  omega
theorem C_congr {mu nu : ℕ → Bool} : ∀ k, (∀ j, j < pos k → mu j = nu j) → C mu k = C nu k
  | 0, h => by funext i; exact h 0 (by decide)
  | k + 1, h => by
    have hp : pos (k + 1) = pos k + len k - 1 := rfl
    have h4 := len_ge k
    have : gEnc mu k = gEnc nu k := by
      funext i; unfold gEnc
      split_ifs with e
      · exact h _ (by omega)
      · exact xr_congr _ (fun j hj => h _ (by omega))
    simp only [C]; rw [this, C_congr k (fun j hj => h j (by omega))]
theorem gDec_even (n : ℕ) (hn : 0 < n) (L : ℕ → ℤ) (w : ℕ → Bool) : xr (gDec n L w) n = false := by
  cases e : xr (fun i => decide (L (n + i) + sg (w i) (L i) < 0)) n
  · rw [← e]; exact xr_congr n (fun i _ => by unfold gDec; simp only [e]; simp)
  · have hm := (argmin_spec (fun i => L (n + i) + sg (w i) (L i)) (n - 1)).1
    rw [xr_one (g := fun i => decide (L (n + i) + sg (w i) (L i) < 0))
      (m := argmin (fun i => L (n + i) + sg (w i) (L i)) (n - 1))
      (by unfold gDec; simp only [e]; simp) n (by omega)
      (fun i _ hi => by unfold gDec; simp only [e]; simp [hi]), e]
    rfl
/-- On every input: w is the codeword of the bits, and unwritten bits are 0. -/
theorem dec_w : ∀ (k : ℕ) (L : ℕ → ℤ), (∀ i, i < len k → (dec k L).2 i = C (dec k L).1 k i) ∧
    (∀ j, pos k ≤ j → (dec k L).1 j = false)
  | 0, L => ⟨fun _ _ => rfl, fun j hj => by
      have hp : pos 0 = 1 := rfl
      simp only [dec]; rw [if_neg (by omega)]⟩
  | k + 1, L => by
    obtain ⟨ih1, ih2⟩ := dec_w k (down (len k) L)
    have hp : pos (k + 1) = pos k + len k - 1 := rfl
    have h4 := len_ge k
    have hl := len_succ k
    have h1 : ∀ j, (dec (k + 1) L).1 j = if pos k ≤ j ∧ j < pos k + len k - 1 then
        gDec (len k) L (dec k (down (len k) L)).2 (j - pos k) else (dec k (down (len k) L)).1 j :=
      fun _ => rfl
    have h2 : (dec (k + 1) L).2 =
        step (len k) (dec k (down (len k) L)).2 (gDec (len k) L (dec k (down (len k) L)).2) := rfl
    have hlo : ∀ i, i < len k - 1 →
        (dec (k + 1) L).1 (pos k + i) = gDec (len k) L (dec k (down (len k) L)).2 i := fun i hi => by
      rw [h1, if_pos (by omega)]; congr 1; omega
    have hg : ∀ i, i < len k →
        gDec (len k) L (dec k (down (len k) L)).2 i = gEnc (dec (k + 1) L).1 k i := fun i hi => by
      unfold gEnc
      split_ifs with e
      · exact (hlo i e).symm
      · rw [xr_congr _ hlo]
        have ev := gDec_even (len k) (by omega) L (dec k (down (len k) L)).2
        generalize gDec (len k) L (dec k (down (len k) L)).2 = g at ev ⊢
        obtain ⟨m, hm⟩ : ∃ m, len k = m + 1 := ⟨len k - 1, by omega⟩
        obtain rfl : i = m := by omega
        rw [hm] at ev ⊢
        simp only [xr, Nat.add_sub_cancel] at ev ⊢
        revert ev; cases xr g i <;> cases g i <;> simp
    have hC : C (dec (k + 1) L).1 k = C (dec k (down (len k) L)).1 k :=
      C_congr k (fun j hj => by rw [h1, if_neg (by omega)])
    refine ⟨fun i hi => ?_, fun j hj => by rw [h1, if_neg (by omega)]; exact ih2 j (by omega)⟩
    rw [h2]; simp only [C, step]
    by_cases e : i < len k
    · rw [if_pos e, if_pos e, hg i e, ih1 i e, hC]
    · rw [if_neg e, if_neg e, hg _ (by omega)]

/-- distance at least 4: codewords that agree outside three places have equal seeds -/
theorem dist4 (mu nu : ℕ → Bool) (k a b c : ℕ)
    (h : ∀ i, i < len k → i ≠ a → i ≠ b → i ≠ c → C mu k i = C nu k i) (j : ℕ) (hj : j < pos k) :
    mu j = nu j := by
  let L : ℕ → ℤ := fun i => if i = a ∨ i = b ∨ i = c then 0 else sg (C mu k i) 1
  have key : ∀ x : ℕ → Bool, (∀ i, i < len k → i ≠ a → i ≠ b → i ≠ c → C mu k i = C x k i) →
      (dec k L).1 j = x j := fun x hx => by
    have v : ∀ i, i < len k → 0 ≤ sg (C x k i) (L i) ∧
        (i = a ∨ i = b ∨ i = c ∨ 0 < sg (C x k i) (L i)) := fun i hi => by
      by_cases e : i = a ∨ i = b ∨ i = c
      · simp only [L]; rw [if_pos e]; refine ⟨by cases C x k i <;> simp [sg], by omega⟩
      · simp only [L]; rw [if_neg e, hx i hi (by omega) (by omega) (by omega)]
        cases C x k i <;> simp [sg]
    rw [(dec_correct x k L (fun p q r s hp hq hr hs _ _ _ _ _ _ => by
      have := v p hp; have := v q hq; have := v r hr; have := v s hs
      simp only; omega)).1 j, if_pos hj]
  rw [← key mu (fun _ _ _ _ _ => rfl), key nu h]

#print axioms loop_good_decodes
#print axioms dec_w
#print axioms dist4
end DiversifiedKem
