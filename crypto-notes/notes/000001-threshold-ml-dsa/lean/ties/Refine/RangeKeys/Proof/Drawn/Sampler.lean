import Refine.RangeKeys.Proof.Drawn.Values
import Refine.Nilas.Witness.SignsParts
/-! # The table sampler on cSHAKE256, in pieces that the kernel runs -/
noncomputable section
namespace Refine.RangeKeys.Drawn
open Common Rust Fips204.Keccak Fips204.Twin Fips204.Pack
open Refine.Nilas (label first drawnVec used base thresholds word128)

/-- The state after absorbing x. -/
def opening (x : Bytes) : ℕ := now (num x) fun S => now (len x) fun n =>
  soakN 136 (n / 136 + 1) (S + 256 ^ n * ((4 : Fin 256) + 128 * 256 ^ (136 - n % 136 - 1))) 0
/-- The number N holds the state from which block b of the output on x is read. -/
def At (x : Bytes) (b N : ℕ) : Prop := Rep N (keccakF^[b] (absorb 136 (pad 136 4 x)))
theorem at_opening (x : Bytes) : At x 0 (opening x) := by
  obtain ⟨a, b⟩ := number_pad 136 (by omega) 4 (by decide) x
  rw [opening, now_eq, now_eq, len_eq, num_eq, ← a, ← b, soakN_eq]
  exact rep_zero.soak 136 (by omega) _ _
/-- Passes m + 1 blocks and the last state to k. -/
def squeeze (m : ℕ) : ℕ → (ℕ → ℕ → Bool) → Bool := m.rec (fun n k => k n n) fun _ f n k =>
  now (kf n) fun n' => f n' fun T e => now (n % 256 ^ 136 + 256 ^ 136 * T) fun T' => k T' e
theorem squeeze_eq (m n : ℕ) (k) : squeeze m n k = k (out 136 m n) (kf^[m] n) := by
  induction m generalizing n k with
  | zero => rfl
  | succ m ih =>
    show now (kf n) (fun n' => squeeze m n' fun T e => now (n % 256 ^ 136 + 256 ^ 136 * T) fun T' => k T' e) =
      k (n % 256 ^ 136 + 256 ^ 136 * now (kf n) (out 136 m)) _
    rw [now_eq, now_eq, ih, now_eq]; rfl
theorem At.next {x b N} (h : At x b N) (m : ℕ) : At x (b + m) (kf^[m] N) := by
  induction m with
  | zero => exact h
  | succ m ih => rw [At, ← Nat.add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.kf
theorem At.word {x b N} (h : At x b N) {m a n : ℕ} (ha : a + 16 ≤ 136 * (m + 1)) (hn : 136 * b + a + 16 ≤ n) :
    word128 (first (sponge 136 4 x) n) (136 * b + a) = piece (out 136 m N) a 16 := by
  rw [Refine.Nilas.Signs.word_first _ hn, piece, show Nat.shiftRight (out 136 m N) (8 * a) = out 136 m N / 256 ^ a by
    rw [pow256 a]; exact Nat.shiftRight_eq_div_pow .., ← Rust.number_le]
  refine congrArg Rust.number (List.ext_getElem (by simp [le]) fun j h1 _ => Fin.ext ?_)
  have hj : j < 16 := by simpa using h1
  have := Rep.out 136 (by omega) m h (a + j) (by omega)
  rw [← Function.iterate_add_apply, pow_add, ← Nat.div_div_eq_div_mul] at this
  simp only [le, List.getElem_ofFn, List.getElem_map, List.getElem_range, Fin.val_ofNat, sponge, ← this]
  rw [show (136 * b + a + j) / 136 = (a + j) / 136 + b by omega, show (136 * b + a + j) % 136 = (a + j) % 136 by omega]

/-- The number of leading entries above v. -/
def above (L : List ℕ) (v : ℕ) : ℕ := L.rec 0 fun c _ r => cond (Nat.blt v c) (Nat.succ r) 0
theorem above_eq {L : List ℕ} (h : L.Pairwise (· ≥ ·)) (v : ℕ) : above L v = (L.filter fun c => decide (v < c)).length := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    show cond (Nat.blt v c) (Nat.succ (above L v)) 0 = _
    rw [Bool.cond_eq_ite, List.filter_cons]
    by_cases e : v < c
    · rw [if_pos (Nat.blt_eq.mpr e), if_pos (decide_eq_true e), ih h2]; rfl
    · rw [if_neg (fun c => e (Nat.blt_eq.mp c)), if_neg (by simpa using e),
        List.filter_eq_nil_iff.2 fun d hd => by have := h1 d hd; simp only [decide_eq_true_eq]; omega]; rfl
theorem sorted : thresholds.Pairwise (· ≥ ·) := by decide +kernel
/-- The layers of one coefficient add to p where they are positive and to n where they are negative, and the two meet. -/
def layers (L : List ℕ) (T : ℕ) (u : List ℕ) : ℕ → ℕ → ℕ → Bool := u.rec (fun _ p n => Nat.beq p n) fun w _ r a p n =>
  now (piece T a 16) fun x => now (Nat.mul w (above L (Nat.div x 2))) fun d =>
    cond (Nat.beq (Nat.mod x 2) 1) (r (Nat.add a 4096) p (Nat.add n d)) (r (Nat.add a 4096) (Nat.add p d) n)
theorem layers_spec (T : ℕ) (u : List ℕ) (a p n : ℕ) (h : layers thresholds T u a p n = true) :
    ∑ m ∈ Finset.range u.length, (u.getD m 0 : ℤ) * base (piece T (a + 4096 * m) 16) = n - p := by
  induction u generalizing a p n with
  | nil => rw [show p = n from Nat.eq_of_beq_eq_true h]; simp
  | cons w u ih =>
    have h : cond (Nat.beq (piece T a 16 % 2) 1) (layers thresholds T u (a + 4096) p (n + w * above thresholds (piece T a 16 / 2)))
        (layers thresholds T u (a + 4096) (p + w * above thresholds (piece T a 16 / 2)) n) = true := by
      rw [← h]; simp only [layers, now_eq]; rfl
    have e (m : ℕ) : a + 4096 * (m + 1) = a + 4096 + 4096 * m := by omega
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, e, Nat.mul_zero, Nat.add_zero]
    rw [Bool.cond_eq_ite, above_eq sorted] at h
    rw [base]
    split at h
    · next c => rw [ih _ _ _ h, if_pos (Nat.eq_of_beq_eq_true c)]; push_cast; ring
    · next c => rw [ih _ _ _ h, if_neg fun d => c (Nat.beq_eq.mpr d)]; push_cast; ring
/-- From the state N, m permutations give the state E, and the n polynomials from byte o on are those from place j of D. -/
def chunk (N m o : ℕ) (u : List ℕ) (n y c : ℕ) (D : List ℕ) (j E : ℕ) : Bool := force thresholds fun L => now N fun N =>
  squeeze m N fun T e => Nat.beq e E && allN n fun i => now (D.getD (j + i) 0) fun d => now (o + 4096 * u.length * i) fun a =>
    allN 256 fun k => layers L T u (a + 16 * k) (dig c d k) y
/-- The weights w begin with u and end there. -/
def Weighs (w : Fin 6 → ℤ) (u : List ℕ) : Prop :=
  used w = u.length ∧ 0 < u.length ∧ ∀ m < u.length, w ⟨m % 6, Nat.mod_lt _ (by norm_num)⟩ = u.getD m 0
theorem chunk_spec {x b N m o u n y c D j E} (h : At x b N) (e : chunk N m o u n y c D j E = true)
    (ho : o + 4096 * u.length * n ≤ 136 * (m + 1)) : At x (b + m) E ∧ ∀ w, Weighs w u → ∀ t, 136 * b + o + 4096 * u.length * n ≤ t →
      ∀ i < n, ∀ k < 256, Refine.Nilas.drawn w (first (sponge 136 4 x) t) (136 * b + o + 4096 * u.length * i) k = y - dig c (D.getD (j + i) 0) k := by
  rw [chunk, force_eq, now_eq, squeeze_eq, Bool.and_eq_true, allN_iff] at e
  refine ⟨Nat.eq_of_beq_eq_true e.1 ▸ h.next m, fun w hw t ht i hi k hk => ?_⟩
  have := e.2 i hi
  rw [now_eq, now_eq, allN_iff] at this
  rw [← layers_spec _ _ _ _ _ (this k hk), Refine.Nilas.drawn, hw.1]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl := Finset.mem_range.1 hl
  have top : 4096 * u.length * i + 4096 * u.length ≤ 4096 * u.length * n := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rw [hw.2.2 l hl, ← h.word (m := m) (n := t) (by omega) (by omega)]
  congr 3; omega
/-- The input of the sponge for a draw. -/
def input (x : Bytes) : Bytes := bytepad (encodeString [] ++ encodeString (label "range-keys/draw")) 136 ++ x
theorem draw_eq (x : Bytes) : cshake256 (label "range-keys/draw") x = sponge 136 4 (input x) := by
  rw [cshake256, cshake256N, if_neg (by decide)]; rfl

theorem key_of {x D N₁ N₂} (h₁ : chunk (opening (input x)) 301 0 [1, 7] 5 512 10 D 0 N₁ = true)
    (h₂ : chunk N₁ 361 24 [1, 5] 6 512 10 D 5 N₂ = true) : sampled x [1, 7] [1, 5] = pairOf 512 10 D := by
  obtain ⟨a, b₁⟩ := chunk_spec (at_opening _) h₁ (by decide)
  obtain ⟨-, b₂⟩ := chunk_spec a h₂ (by decide)
  rw [sampled, draw_eq]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.isLt
  · have := b₁ (fun m => ([1, 7] : List ℤ).getD m.val 0) (by unfold Weighs; decide) 90112 (by decide) (i.val / 256) (by omega)
      (i.val % 256) (by omega)
    rw [Nat.zero_add (i.val / 256)] at this
    exact this
  · exact b₂ (fun m => ([1, 5] : List ℤ).getD m.val 0) (by unfold Weighs; decide) 90112 (by decide) (i.val / 256) (by omega)
      (i.val % 256) (by omega)
theorem nonce_of {x D N₁ N₂ N₃ N₄ N₅} (h₁ : chunk (opening (input x)) 301 0 [1, 7, 49, 346, 949] 2 131072 18 D 0 N₁ = true)
    (h₂ : chunk N₁ 301 24 [1, 7, 49, 346, 949] 2 131072 18 D 2 N₂ = true)
    (h₃ : chunk N₂ 150 48 [1, 7, 49, 346, 949] 1 131072 18 D 4 N₃ = true)
    (h₄ : chunk N₃ 362 128 [1, 7, 49, 277] 3 131072 18 D 5 N₄ = true) (h₅ : chunk N₄ 361 48 [1, 7, 49, 277] 3 131072 18 D 8 N₅ = true) :
    sampled x [1, 7, 49, 346, 949] [1, 7, 49, 277] = pairOf 131072 18 D := by
  obtain ⟨a₁, b₁⟩ := chunk_spec (at_opening _) h₁ (by decide)
  obtain ⟨a₂, b₂⟩ := chunk_spec a₁ h₂ (by decide)
  obtain ⟨a₃, b₃⟩ := chunk_spec a₂ h₃ (by decide)
  obtain ⟨a₄, b₄⟩ := chunk_spec a₃ h₄ (by decide)
  obtain ⟨-, b₅⟩ := chunk_spec a₄ h₅ (by decide)
  have w₁ : Weighs (fun m => ([1, 7, 49, 346, 949] : List ℤ).getD m.val 0) [1, 7, 49, 346, 949] := by unfold Weighs; decide
  have w₂ : Weighs (fun m => ([1, 7, 49, 277] : List ℤ).getD m.val 0) [1, 7, 49, 277] := by unfold Weighs; decide
  replace b₁ := b₁ _ w₁ 200704 (by decide)
  replace b₂ := b₂ _ w₁ 200704 (by decide)
  replace b₃ := b₃ _ w₁ 200704 (by decide)
  replace b₄ := b₄ _ w₂ 200704 (by decide)
  replace b₅ := b₅ _ w₂ 200704 (by decide)
  simp only [List.length_cons, List.length_nil] at b₁ b₂ b₃ b₄ b₅
  rw [sampled, draw_eq]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> have := i.isLt <;>
    have hk : i.val % 256 < 256 := Nat.mod_lt _ (by norm_num) <;>
    simp only [drawnVec, pairOf, w₁.1, w₂.1, List.length_cons, List.length_nil] <;> generalize hj : i.val / 256 = j
  · by_cases c : j < 2
    · convert b₁ j c _ hk using 2; simp
    by_cases d : j < 4
    · convert b₂ (j - 2) (by omega) _ hk using 2
      · omega
      · rw [show 2 + (j - 2) = j by omega]
    · convert b₃ 0 (by omega) _ hk using 2
      · omega
      · rw [show j = 4 by omega]
  · by_cases c : j < 3
    · convert b₄ j c _ hk using 2
    · convert b₅ (j - 3) (by omega) _ hk using 2
      · omega
      · rw [show 8 + (j - 3) = 5 + j by omega]

end Refine.RangeKeys.Drawn
