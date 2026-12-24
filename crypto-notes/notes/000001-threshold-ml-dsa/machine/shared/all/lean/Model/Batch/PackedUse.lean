import Model.Batch.PackedDeal
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM

variable {F : Type} [Field F]

theorem sign_complete {a ρ : F} (h : ρ * ρ = a * a) (h0 : a ≠ 0) :
    (a - ρ) * (a + ρ) = 0 ∧ ρ⁻¹ * ρ + -1 = 0 := by
  have : ρ ≠ 0 := fun e => h0 (by
    have := Field.mul_inv_cancel h0
    grind)
  have := Field.mul_inv_cancel this
  constructor <;> grind

/-- The number of ones among the low n bits. -/
def popc : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => x % 2 + popc n (x / 2)

/-- H_256 is Sylvester's matrix, with entry (-1)^popcount(i ∧ j) (specs/moulin-signing.md, section 4.1). -/
def had (n i j : Nat) : F := (-1) ^ popc n (i &&& j)

theorem had_symm (n i j : Nat) : (had n i j : F) = had n j i := by unfold had; rw [Nat.and_comm]

theorem had_succ (n i j : Nat) :
    (had (n + 1) i j : F) = (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * had n (i / 2) (j / 2) := by
  unfold had
  rw [popc, Nat.and_div_two, Semiring.pow_add]
  congr 1
  by_cases h : i % 2 = 1 ∧ j % 2 = 1
  · have : (i &&& j) % 2 = 1 := by rw [Nat.and_mod_two_eq_one]; exact h
    rw [this, if_pos h]; grind
  · have : (i &&& j) % 2 = 0 := by
      have h2 : ¬ (i &&& j) % 2 = 1 := by rw [Nat.and_mod_two_eq_one]; exact h
      omega
    rw [this, if_neg h]; grind

theorem lsum_range_two_mul {R : Type} [CommRing R] (m : Nat) (f : Nat → R) :
    lsum (List.range (2 * m)) f = lsum (List.range m) fun k => f (2 * k) + f (2 * k + 1) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, lsum_range_succ, lsum_range_succ, lsum_range_succ, ih]; grind

theorem had_orth (n : Nat) : ∀ i j, i < 2 ^ n → j < 2 ^ n →
    lsum (List.range (2 ^ n)) (fun k => (had n i k : F) * had n k j) = if i = j then (2 : F) ^ n else 0 := by
  induction n with
  | zero =>
    intro i j hi hj
    have : i = j := by omega
    simp only [had, popc, this, if_true, Nat.pow_zero, List.range_succ, List.range_zero, List.nil_append, lsum_cons, lsum_nil]
    grind
  | succ n ih =>
    intro i j hi hj
    rw [show 2 ^ (n + 1) = 2 * 2 ^ n by omega, lsum_range_two_mul]
    have e : ∀ k ∈ List.range (2 ^ n), (had (n + 1) i (2 * k) : F) * had (n + 1) (2 * k) j
        + had (n + 1) i (2 * k + 1) * had (n + 1) (2 * k + 1) j
        = (if i % 2 = j % 2 then 2 else 0) * (had n (i / 2) k * had n k (j / 2)) := by
      intro k _
      simp only [had_succ, show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega,
        show 2 * k % 2 = 0 by omega, show (2 * k + 1) % 2 = 1 by omega]
      rcases Nat.mod_two_eq_zero_or_one i with a | a <;> rcases Nat.mod_two_eq_zero_or_one j with b | b <;>
        simp only [a, b] <;> grind
    rw [lsum_congr e, lsum_mul_left, ih (i / 2) (j / 2) (by omega) (by omega), Semiring.pow_succ]
    by_cases hij : i = j
    · subst hij; simp only [if_true]; grind
    · by_cases h2 : i % 2 = j % 2
      · rw [if_neg (show i / 2 ≠ j / 2 by omega), if_neg hij]; grind
      · rw [if_neg h2, if_neg hij]; grind

/-- The map on the c κ entries of a unit: c0 · H on the first 2^n entries, the spare entries unchanged.
c0 = 1 gives H, and c0 = 1 / 2^n gives its inverse. -/
def mix (n : Nat) (c0 : F) (a : Nat → F) (e : Nat) : F :=
  if e < 2 ^ n then c0 * lsum (List.range (2 ^ n)) fun k => had n e k * a k else a e

theorem mix_mix (n : Nat) (c0 c1 : F) (h : c0 * c1 * (2 : F) ^ n = 1) (a : Nat → F) (e : Nat) :
    mix n c0 (mix n c1 a) e = a e := by
  unfold mix
  split
  · rename_i he
    have e1 : lsum (List.range (2 ^ n)) (fun k => had n e k *
          (if k < 2 ^ n then c1 * lsum (List.range (2 ^ n)) fun l => had n k l * a l else a k))
        = lsum (List.range (2 ^ n)) fun k => lsum (List.range (2 ^ n)) fun l => had n e k * had n k l * (c1 * a l) := by
      refine lsum_congr fun k hk => ?_
      rw [if_pos (List.mem_range.1 hk), ← lsum_mul_left, ← lsum_mul_left]
      exact lsum_congr fun l _ => by grind
    rw [e1, lsum_comm]
    rw [lsum_congr (g := fun l => (if e = l then (2 : F) ^ n else 0) * (c1 * a l)) fun l hl => by
      rw [lsum_mul_right, had_orth n e l he (List.mem_range.1 hl)]]
    rw [lsum_single List.nodup_range (List.mem_range.2 he) fun b _ hb => by rw [if_neg (Ne.symm hb)]; grind]
    rw [if_pos rfl]; grind
  · rfl

theorem mix_add (n : Nat) (c0 : F) (a b : Nat → F) (e : Nat) :
    mix n c0 (fun k => a k + b k) e = mix n c0 a e + mix n c0 b e := by
  unfold mix
  split
  · rw [lsum_congr (g := fun k => had n e k * a k + had n e k * b k) fun k _ => by grind, lsum_add]; grind
  · rfl

theorem mix_smul (n : Nat) (c0 c : F) (a : Nat → F) (e : Nat) : mix n c0 (fun k => c * a k) e = c * mix n c0 a e := by
  unfold mix
  split
  · rw [lsum_congr (g := fun k => c * (had n e k * a k)) fun k _ => by grind, lsum_mul_left]; grind
  · rfl

theorem mix_sub (n : Nat) (c0 : F) (a b : Nat → F) (e : Nat) :
    mix n c0 (fun k => a k - b k) e = mix n c0 a e - mix n c0 b e := by
  have := mix_add n c0 (fun k => a k - b k) b e
  rw [show (fun k => a k - b k + b k) = a from funext fun k => by grind] at this
  grind

theorem mix_congr {n N : Nat} (hN : 2 ^ n ≤ N) (c0 : F) {a b : Nat → F} (h : ∀ k, k < N → a k = b k) {e : Nat}
    (he : e < N) : mix n c0 a e = mix n c0 b e := by
  unfold mix
  split
  · congr 1; exact lsum_congr fun k hk => by rw [h k (by have := List.mem_range.1 hk; omega)]
  · exact h e he

theorem lsum_range_split {R : Type} [CommRing R] {n N : Nat} (hN : n ≤ N) (f : Nat → R) :
    lsum (List.range N) f = lsum (List.range n) f + lsum (List.range (N - n)) fun k => f (n + k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [List.range_add, lsum_append, lsum_map, Nat.add_sub_cancel_left]

theorem mix_adjoint {n N : Nat} (hN : 2 ^ n ≤ N) (c0 : F) (w a : Nat → F) :
    lsum (List.range N) (fun e => w e * mix n c0 a e) = lsum (List.range N) fun e => mix n c0 w e * a e := by
  rw [lsum_range_split hN, lsum_range_split hN]
  congr 1
  · rw [lsum_congr (g := fun e => lsum (List.range (2 ^ n)) fun k => c0 * had n e k * w e * a k) fun e he => by
        unfold mix
        rw [if_pos (List.mem_range.1 he), ← lsum_mul_left, ← lsum_mul_left]
        exact lsum_congr fun k _ => by grind, lsum_comm]
    refine lsum_congr fun e he => ?_
    unfold mix
    rw [if_pos (List.mem_range.1 he), ← lsum_mul_left, ← lsum_mul_right]
    exact lsum_congr fun k _ => by rw [had_symm n k e]; grind
  · exact lsum_congr fun k _ => by unfold mix; rw [if_neg (by omega), if_neg (by omega)]

theorem lin_zero {A : Type} : Lin fun _ : A → F → F => (0 : F) := ⟨fun _ _ => by grind, fun _ _ => by grind⟩

theorem lin_unpack {A : Type} (a : A) (x0 : F) : Lin fun p : A → F → F => p a x0 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The entries of a unit: coefficient ch + i in slot h of packed value i. -/
def unit {A : Type} (sl : Nat → F) (c : Nat) (dl : Nat → A) (p : A → F → F) (e : Nat) : F := p (dl (e % c)) (sl (e / c))

theorem lin_mix {A : Type} (n : Nat) (c0 : F) (sl : Nat → F) (c : Nat) (dl : Nat → A) (e : Nat) :
    Lin fun p : A → F → F => mix n c0 (unit sl c dl p) e :=
  ⟨fun p q => mix_add n c0 (unit sl c dl p) (unit sl c dl q) e, fun k p => mix_smul n c0 k (unit sl c dl p) e⟩

end MM.Packed
