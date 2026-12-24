import TagTreeLabels
/-! Theorem 4(a) of the page and the deterministic part of 4(b), with concrete gadget matrices and trees, at the
parameters of the first column of Section 6. -/
set_option exponentiation.threshold 512
namespace ReverseLookup
open Matrix TagTreeLabels

/-- The gadget matrix with `k` digits in base `2a`, and its balanced digit map, with values in `[-a, a)`. -/
def gadget (d k a q : ℕ) : Matrix (Fin d) (Fin d × Fin k) (ZMod q) :=
  fun i x => if i = x.1 then (2 * a : ZMod q) ^ (x.2 : ℕ) else 0
def digits {d q : ℕ} {c : Type} (k a : ℕ) (X : Matrix (Fin d) c (ZMod q)) : Matrix (Fin d × Fin k) c ℤ :=
  fun x j => (((X x.1 j + ∑ y : Fin k, (2 * a : ZMod q) ^ (y : ℕ) * a).val / (2 * a) ^ (x.2 : ℕ) % (2 * a) : ℕ) : ℤ) - a

theorem sum_digits (b n : ℕ) : ∀ k, ∑ j ∈ Finset.range k, b ^ j * (n / b ^ j % b) = n % b ^ k
  | 0 => by simp [Nat.mod_one]
  | k + 1 => by rw [Finset.sum_range_succ, sum_digits b n k, Nat.mod_pow_succ]

theorem gadget_digits {d q k a : ℕ} [NeZero q] {c : Type} (h : q ≤ (2 * a) ^ k) (X : Matrix (Fin d) c (ZMod q)) :
    gadget d k a q * up (digits k a X) = X := by
  ext i j
  have h1 := sum_digits (2 * a) (X i j + ∑ y : Fin k, (2 * a : ZMod q) ^ (y : ℕ) * a).val k
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le h), Finset.sum_range] at h1
  have h2 := congrArg (Nat.cast : ℕ → ZMod q) h1
  rw [ZMod.natCast_zmod_val, ← sub_eq_iff_eq_add] at h2
  rw [← h2, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [gadget, up, digits, map_apply, if_true, Int.cast_sub, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, mul_sub, Finset.sum_sub_distrib]
  · intro i' _ hi; simp [gadget, hi.symm]
  · simp

theorem col_digits {d q k a : ℕ} {c : Type} (ha : 0 < a) (X : Matrix (Fin d) c (ZMod q)) :
    Col (digits k a X) ((d * k * a : ℕ) : ℤ) := by
  intro j
  calc ∑ x, |digits k a X x j| ≤ ∑ _x : Fin d × Fin k, (a : ℤ) := Finset.sum_le_sum fun x _ => by
        rw [digits]
        generalize _ / (2 * a) ^ (x.2 : ℕ) = n
        have := Nat.mod_lt n (show 0 < 2 * a by omega)
        rw [abs_le]; omega
    _ = _ := by simp [mul_assoc]

/-- The tree of a list `S` of nullifiers, from bit `x` on, with `l` bits left. -/
def tree (S : List (ℕ → Bool)) (x : ℕ) : ℕ → Tr
  | 0 => .leaf (!S.isEmpty)
  | l + 1 => if S.isEmpty then .leaf false
      else .node (tree (S.filter fun σ => !σ x) (x + 1) l) (tree (S.filter fun σ => σ x) (x + 1) l)

theorem depth_tree : ∀ l S x, depth (tree S x l) ≤ l
  | 0, _, _ => le_rfl
  | l + 1, S, x => by
      unfold tree; split_ifs
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (max_le (depth_tree l _ _) (depth_tree l _ _))

/-- The path of `τ` ends in a present leaf exactly if some nullifier of the list has the bits of `τ`. -/
theorem mem_tree (τ : ℕ → Bool) : ∀ l S x,
    mem τ x (tree S x l) = true ↔ ∃ σ ∈ S, ∀ y, x ≤ y → y < x + l → σ y = τ y
  | 0, S, x => by
      cases S with
      | nil => simp [tree, mem]
      | cons σ S => exact ⟨fun _ => ⟨σ, by simp, fun y _ _ => by omega⟩, fun _ => rfl⟩
  | l + 1, S, x => by
      have step : ∀ p : (ℕ → Bool) → Bool, (∀ σ, p σ = true ↔ σ x = τ x) →
          ((∃ σ ∈ S.filter p, ∀ y, x + 1 ≤ y → y < x + 1 + l → σ y = τ y) ↔
            ∃ σ ∈ S, ∀ y, x ≤ y → y < x + (l + 1) → σ y = τ y) := fun p hp => by
        simp only [List.mem_filter, hp]
        refine exists_congr fun σ => ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, fun y g1 g2 => ?_⟩,
          fun ⟨h1, h2⟩ => ⟨⟨h1, h2 x le_rfl (by omega)⟩, fun y g1 g2 => h2 y (by omega) (by omega)⟩⟩
        rcases g1.eq_or_lt with rfl | g
        exacts [h2, h3 y g (by omega)]
      unfold tree; split_ifs with h
      · simp [mem, List.isEmpty_iff.1 h]
      · cases hτ : τ x <;> simp only [mem, hτ, if_true, Bool.false_eq_true, if_false] <;> rw [mem_tree τ l] <;>
          exact step _ fun σ => by simp [hτ]

/-- Lemma 6(b): the two candidates differ only if the true value is within `2E` of a multiple of `Δ`. -/
theorem one_candidate {p Δ E x v e k : ℤ} (hΔ : 0 < Δ) (he : |e| ≤ E) (h : v = x + e + k * (p * Δ))
    (h1 : 2 * E ≤ x % Δ) (h2 : x % Δ < Δ - 2 * E) : rnd p Δ (v - E) = rnd p Δ (v + E) := by
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have key : ∀ t, 0 ≤ x % Δ + t → x % Δ + t < Δ → (x + t + k * (p * Δ)) / Δ = x / Δ + k * p := fun t t1 t2 => by
    have : x + t + k * (p * Δ) = (x % Δ + t) + (x / Δ + k * p) * Δ := by
      have := Int.emod_add_mul_ediv x Δ; linear_combination -this
    rw [this, Int.add_mul_ediv_right _ _ hΔ.ne', Int.ediv_eq_zero_of_lt t1 t2, zero_add]
  unfold rnd
  rw [show v - E = x + (e - E) + k * (p * Δ) by rw [h]; ring, show v + E = x + (e + E) + k * (p * Δ) by rw [h]; ring,
    key _ (by omega) (by omega), key _ (by omega) (by omega)]

/-- Under the hypotheses of `filed`, the value that Der rounds is within `E` of the true one, modulo `q`. -/
theorem der_close {ν m t w : Type} [Fintype ν] [Fintype m] [Fintype t] {q : ℕ} [NeZero q]
    (s : ν → ZMod q) (G : Matrix ν m (ZMod q)) (Gt : Matrix ν t (ZMod q)) (gi) (A : ℕ → _)
    (hg : ∀ X, Gt * up (gi X) = X) {γ δ B φ Φ β : ℤ} (hc : ∀ X, Col (gi X) δ)
    (Z : ℕ → Matrix m (m ⊕ w) ℤ) (hZ : ∀ i, Col (Z i) γ) (W : Matrix t (m ⊕ w) ℤ) (hW : Col W δ)
    (hγ : 1 ≤ γ) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hφ : 0 ≤ φ) (hΦ : 0 ≤ Φ)
    (T : Tr) (τ : ℕ → Bool) (hin : mem τ 0 T = true) (i j g : ℕ) (hij : i + j < g)
    (hL : G * up (Z i) = root Gt gi A 0 T * up W)
    (c) (hcc : ∀ d, Enc s (A d - if τ d then Gt else 0) (c d) B)
    (y) (hy : Enc s (P G Z i - G) y φ) (hβ : depth T * (B * δ) * δ ≤ β) (hfl : φ * γ ≤ Φ * β * γ ^ i)
    (r : w → ZMod q) (x : w) : ∃ e k : ℤ, |e| ≤ (Φ + 1) * β * γ ^ (g - 1) ∧
      ((push Z (y ᵥ* up (Z i) + psum Gt gi A τ c 0 T ᵥ* up W) i j (.inr x) + r x).val : ℤ)
        = ((s ᵥ* F G Z (i + j)) (.inr x) + r x).val + e + k * q := by
  have h0 := tree_enc Gt gi A hg hc hB hδ s τ c hcc T 0
  simp only [hin, ite_true, sub_zero] at h0
  have hη : 0 ≤ (depth T : ℤ) * (B * δ) := by positivity
  obtain ⟨e, he, hv⟩ := (label G Z s hZ (by omega) hδ hη hφ i _ W hW hL y _ hy h0 j).mono
    (le_trans (mul_le_mul_of_nonneg_right (add_le_add_right hβ _) (by positivity))
      (noise_le hγ (le_trans (by positivity) hβ) hΦ hfl hij))
  rw [hv]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ((((s ᵥ* F G Z (i + j) + fun j => (e j : ZMod q)) (.inr x) + r x).val : ℤ)
    - ((s ᵥ* F G Z (i + j)) (.inr x) + r x).val - e (.inr x)) q).mp (by push_cast; simp)
  exact ⟨e (.inr x), k, he _, by linarith⟩

/-- `d = 2^14`, `q = 2^410`, `θ = 5`, base `2^10`, `Φ = 2^149`, `B = 21`, `ℓ = w = 256`, `g = 2`, `p = 2`. -/
abbrev d : ℕ := 2 ^ 14
abbrev q : ℕ := 2 ^ 410
abbrev M := Fin d × Fin 41
abbrev G := gadget d 41 (2 ^ 9) q
abbrev Gt := gadget d 5 (2 ^ 81) q
def γ : ℤ := (d * 41 * 2 ^ 9 : ℕ)
def δ₀ : ℤ := (d * 5 * 2 ^ 81 : ℕ)
def β : ℤ := 256 * 21 * δ₀ ^ 2 + 21
def E : ℤ := (2 ^ 149 + 1) * β * γ ^ (2 - 1)
/-- the flooding bound at places 0 and 1 -/
def φ (i : ℕ) : ℤ := if i = 0 then 0 else 2 ^ 149 * β

/-- The margin `Δ ≥ 2^κ w E`, at `κ = 16`. -/
theorem margin : 2 ^ 16 * 256 * E ≤ 2 ^ 409 := by decide +kernel

/-- Take any secret, any matrices `A i`, `V i` and lists `S i` of nullifiers for the two places, and a key for place `i`
whose noise meets the bounds of Form. If its nullifier is in `S i`, then Der lists every coordinate of the label of
place `i + j`, for every shift. It lists one candidate only, unless the unrounded label is within `2E` of a multiple of `Δ`. -/
theorem release (s : Fin d → ZMod q) (A : ℕ → ℕ → Matrix (Fin d) (Fin d × Fin 5) (ZMod q))
    (V : ℕ → Matrix (Fin d) (M ⊕ Fin 256) (ZMod q)) (S : ℕ → List (ℕ → Bool)) (τ : ℕ → Bool) (i j : ℕ)
    (hij : i + j < 2) (hin : τ ∈ S i) (c) (hc : ∀ x, Enc s (A i x - if τ x then Gt else 0) (c x) 21) :
    let T := fun n => tree (S n) 0 256
    let W := fun n => digits 5 (2 ^ 81) (V n)
    let Z := fun n => digits 41 (2 ^ 9) (root Gt (digits 5 (2 ^ 81)) (A n) 0 (T n) * up (W n))
    ∀ y, Enc s (P G Z i - G) y (φ i) → ∀ (r : Fin 256 → ZMod q) x,
      let label : ℤ := ((s ᵥ* F G Z (i + j)) (.inr x) + r x).val
      let v : ℤ := (push Z (y ᵥ* up (Z i) + psum Gt (digits 5 (2 ^ 81)) (A i) τ c 0 (T i) ᵥ* up (W i)) i j (.inr x) + r x).val
      (rnd 2 (2 ^ 409) label = rnd 2 (2 ^ 409) (v - E) ∨ rnd 2 (2 ^ 409) label = rnd 2 (2 ^ 409) (v + E)) ∧
        (2 * E ≤ label % 2 ^ 409 → label % 2 ^ 409 < 2 ^ 409 - 2 * E →
          rnd 2 (2 ^ 409) (v - E) = rnd 2 (2 ^ 409) (v + E)) := by
  intro T W Z y hy r x label v
  haveI : NeZero q := ⟨by positivity⟩
  have hδ : 0 ≤ δ₀ := by unfold δ₀; positivity
  have hβ : 0 ≤ β := by unfold β; positivity
  have close : ∃ e k : ℤ, |e| ≤ E ∧ v = label + e + k * q := by
    refine der_close (γ := γ) (δ := δ₀) (Φ := 2 ^ 149) (β := β) (g := 2) s G Gt _ (A i)
      (gadget_digits (by decide +kernel)) (col_digits (by positivity)) Z (fun _ => col_digits (by positivity) _) (W i)
      (col_digits (by positivity) _) (by decide +kernel) hδ (by norm_num) (by unfold φ; split_ifs <;> positivity)
      (by positivity) (T i) τ ((mem_tree τ _ _ _).2 ⟨τ, hin, fun _ _ _ => rfl⟩) i j hij
      (gadget_digits (by decide +kernel) _) c hc y hy ?_ ?_ r x
    · have : (depth (T i) : ℤ) ≤ 256 := by exact_mod_cast depth_tree 256 _ _
      have h2 : 0 ≤ δ₀ * δ₀ := mul_nonneg hδ hδ
      unfold β; nlinarith
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · simp only [φ, if_true, zero_mul]; positivity
      · simp [φ]
  obtain ⟨e, k, he, hv⟩ := close
  rw [show (q : ℤ) = 2 * 2 ^ 409 by decide +kernel] at hv
  exact ⟨list_filing (by positivity) (by decide +kernel) he hv, one_candidate (by positivity) he hv⟩
end ReverseLookup
#print axioms ReverseLookup.release
#print axioms ReverseLookup.margin
#print axioms ReverseLookup.mem_tree
#print axioms ReverseLookup.one_candidate
