import Gyre.Async.Proof.Arith.KeyBits
open Common Common.Coin

noncomputable section
namespace Gyre.Async.Arith.Key
open Classical Finset

variable {α : Type}

def ω : Fq := 949247
theorem ω_sum : ω ^ 2 + ω + 1 = 0 := by decide +kernel
theorem divisor_ne : (1898495 : Fq) ≠ 0 := by decide +kernel
theorem ω_cube : ω ^ 3 = 1 := by linear_combination (ω - 1) * ω_sum
theorem ω_ne : ω ≠ 0 := by decide +kernel

def tritOf (x : Fq) : Fq :=
  (1898495 : Fq)⁻¹ * (((x * (x * x)) ^ 1862315)⁻¹ * x - ((x * (x * x)) ^ 1862315)⁻¹ ^ 2 * (x * x))

theorem cube_moves (k : Fin 3) (x : Fq) : ω ^ k.val * x * (ω ^ k.val * x * (ω ^ k.val * x)) = x * (x * x) := by
  have : (ω ^ k.val) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, ω_cube, one_pow]
  linear_combination (x * (x * x)) * this

theorem root_cube {x : Fq} (hx : x ≠ 0) : ((x * (x * x)) ^ 1862315) ^ 3 = x ^ 3 := by
  have h : x ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hx
  have e : 3 * (1862315 * 3) = 3 + (q - 1) * 2 := by norm_num [q]
  rw [show x * (x * x) = x ^ 3 by ring, ← pow_mul, ← pow_mul, e, pow_add, pow_mul, h, one_pow, mul_one]

theorem cube_roots {w : Fq} (h : w ^ 3 = 1) : w = 1 ∨ w = ω ∨ w = ω ^ 2 := by
  have : (w - 1) * ((w - ω) * (w - ω ^ 2)) = 0 := by
    linear_combination h - (w - 1) * w * ω_sum + (w - 1) * ω_cube
  simpa only [mul_eq_zero, sub_eq_zero] using this

theorem trit_moves (x : Fq) (hx : x * (x * x) ≠ 0) :
    ∃ j : Fin 3, ∀ k : Fin 3, tritOf (ω ^ k.val * x) = (((k + j).val : ℕ) : Fq) - 1 := by
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hx
  have hr := root_cube hx0
  have ht (k : Fin 3) : tritOf (ω ^ k.val * x) = (1898495 : Fq)⁻¹ *
      (ω ^ k.val * (((x * (x * x)) ^ 1862315)⁻¹ * x) - (ω ^ k.val * (((x * (x * x)) ^ 1862315)⁻¹ * x)) ^ 2) := by
    rw [tritOf, cube_moves]
    generalize ((x * (x * x)) ^ 1862315)⁻¹ = r
    ring
  have hw : (((x * (x * x)) ^ 1862315)⁻¹ * x) ^ 3 = 1 := by
    rw [mul_pow, inv_pow, hr, inv_mul_cancel₀ (pow_ne_zero _ hx0)]
  simp only [ht]
  generalize ((x * (x * x)) ^ 1862315)⁻¹ * x = w at hw
  simp only [inv_mul_eq_iff_eq_mul₀ divisor_ne]
  rcases cube_roots hw with rfl | rfl | rfl
  · exact ⟨1, by decide +kernel⟩
  · exact ⟨2, by decide +kernel⟩
  · exact ⟨0, by decide +kernel⟩

def coefOf (t : Fin 5632 → Fq) (c : ℕ) : Fq := 3 • nth t (2 * c) + nth t (2 * c + 1)
def keyOf (A : Mat) (t : Fin 5632 → Fq) : Vec 5 Fq × Vec 6 Fq :=
  (fun c => coefOf t c, A.app (fun c => coefOf t c) + fun c : Fin (6 * 256) => coefOf t (1280 + c))

def pairDigit (b : Fin 5632 → Fin 3) (c : ℕ) : Fin (8 + 1) :=
  ⟨3 * (nth b (2 * c)).val + (nth b (2 * c + 1)).val, by
    have := (nth b (2 * c)).2; have := (nth b (2 * c + 1)).2; omega⟩
def pairDigits (b : Fin 5632 → Fin 3) : Vec 5 (Fin (8 + 1)) × Vec 6 (Fin (8 + 1)) :=
  (fun c => pairDigit b c, fun c => pairDigit b (1280 + c))

theorem pairDigits_injective : Function.Injective pairDigits := by
  intro b b' h
  have hd (c : ℕ) (hc : c < 2816) : pairDigit b c = pairDigit b' c := by
    rcases lt_or_ge c 1280 with h1 | h1
    · exact congrFun (congrArg Prod.fst h) ⟨c, by omega⟩
    · have := congrFun (congrArg Prod.snd h) ⟨c - 1280, by omega⟩
      simpa only [pairDigits, Nat.add_sub_cancel' h1] using this
  funext i
  have hi := i.2
  have h1 := congrArg Fin.val (hd (i / 2) (by omega))
  simp only [pairDigit] at h1
  have := (nth b (2 * (i / 2))).2; have := (nth b (2 * (i / 2) + 1)).2
  have := (nth b' (2 * (i / 2))).2; have := (nth b' (2 * (i / 2) + 1)).2
  have h2 : (nth b i).val = (nth b' i).val := by
    rcases Nat.mod_two_eq_zero_or_one i with h3 | h3
    · rw [show (i : ℕ) = 2 * (i / 2) by omega]
      omega
    · rw [show (i : ℕ) = 2 * (i / 2) + 1 by omega]
      omega
  rw [nth_lt b hi, nth_lt b' hi] at h2
  exact Fin.ext h2

theorem card_digits (a b m : ℕ) (h : m = 2 * (a + b)) :
    Nat.card (Fin m → Fin 3) = Nat.card ((Fin a → Fin (8 + 1)) × (Fin b → Fin (8 + 1))) := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, h, ← pow_add, pow_mul]
  rfl

theorem pairDigits_bijective : Function.Bijective pairDigits :=
  (Nat.bijective_iff_injective_and_card _).2 ⟨pairDigits_injective, card_digits _ _ _ (by norm_num)⟩

theorem coefOf_digit (b : Fin 5632 → Fin 3) {c : ℕ} (hc : c < 2816) :
    coefOf (fun i => (((b i).val : ℕ) : Fq) - 1) c = ((-4 + (pairDigit b c).val : ℤ) : Fq) := by
  have h0 : 2 * c < 5632 := by omega
  have h1 : 2 * c + 1 < 5632 := by omega
  simp only [coefOf, pairDigit, nth_lt _ h0, nth_lt _ h1, nsmul_eq_mul]
  push_cast
  ring

theorem key_box (A : Mat) (k : Vec 5 Fq × Vec 6 Fq → Coin.P α) :
    Eqv (Coin.unif (Fin 5632 → Fin 3) >>= fun b => k (keyOf A fun i => (((b i).val : ℕ) : Fq) - 1))
        (box 5 (-4) 8 >>= fun s1 => box 6 (-4) 8 >>= fun s2 => k (s1, A.app s1 + s2)) := by
  let g (v : Vec 5 (Fin (8 + 1)) × Vec 6 (Fin (8 + 1))) : Coin.P α :=
    k (fun i => ((-4 + (v.1 i).val : ℤ) : Fq),
      A.app (fun i => ((-4 + (v.1 i).val : ℤ) : Fq)) + fun i => ((-4 + (v.2 i).val : ℤ) : Fq))
  have hg (b : Fin 5632 → Fin 3) : k (keyOf A fun i => (((b i).val : ℕ) : Fq) - 1) = g (pairDigits b) := by
    have h1 : (fun c : Fin (5 * 256) => coefOf (fun i => (((b i).val : ℕ) : Fq) - 1) c) =
        fun c => ((-4 + ((pairDigits b).1 c).val : ℤ) : Fq) :=
      funext fun c => coefOf_digit b (by have := c.2; omega)
    have h2 : (fun c : Fin (6 * 256) => coefOf (fun i => (((b i).val : ℕ) : Fq) - 1) (1280 + c)) =
        fun c => ((-4 + ((pairDigits b).2 c).val : ℤ) : Fq) :=
      funext fun c => coefOf_digit b (by have := c.2; omega)
    simp only [keyOf, g, h1, h2]
  simp only [hg]
  refine (Eqv.unif_bijective pairDigits_bijective g).symm.trans ((Eqv.unif_prod g).trans (Eqv.of_eq ?_))
  simp only [box, map_def, bind_assoc, pure_bind, g]

end Gyre.Async.Arith.Key
