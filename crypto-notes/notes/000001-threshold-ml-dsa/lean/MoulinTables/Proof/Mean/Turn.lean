import MoulinTables.Statement.Numbers
import Common.Tools.RingConj
import Common.Tools.ChallengeLaw

/-! # The maps `X ↦ X^k` for odd `k` permute the admitted challenges -/
noncomputable section
namespace MoulinTables.Mean
open Common Common.Negacyclic Finset Function Classical
open MoulinCores (Chal sideSquares)
variable {k : ℕ} (hk : Odd k)

/-- The place of `X^(k j)`. -/
def place (k : ℕ) (j : Fin 256) : Fin 256 := ⟨k * j % 256, Nat.mod_lt _ (by norm_num)⟩
include hk in
theorem place_injective : Injective (place k) := fun a b h => by
  have c : Nat.Coprime 256 k := by
    rw [show 256 = 2 ^ 8 from rfl]; exact Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hk)
  have := Nat.ModEq.cancel_left_of_coprime c (congrArg Fin.val h)
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this a.2 b.2)
def places : Equiv.Perm (Fin 256) := .ofBijective _ (Finite.injective_iff_bijective.1 (place_injective hk))
def sign (k : ℕ) (j : Fin 256) : ℤ := (-1) ^ (k * j / 256)
theorem sign_cases (k : ℕ) (j : Fin 256) : sign k j = 1 ∨ sign k j = -1 := neg_one_pow_eq_or ℤ _
/-- `a(X^k)`. -/
def turn (a : Fin 256 → ℤ) (i : Fin 256) : ℤ := sign k ((places hk).symm i) * a ((places hk).symm i)
theorem turn_place (a : Fin 256 → ℤ) (j : Fin 256) : turn hk a (place k j) = sign k j * a j := by
  rw [turn, show place k j = places hk j from rfl, Equiv.symm_apply_apply]
theorem sum_turn {M : Type} [AddCommMonoid M] (a : Fin 256 → ℤ) (f : Fin 256 → ℤ → M) :
    ∑ i, f i (turn hk a i) = ∑ j, f (place k j) (sign k j * a j) := by
  rw [← Equiv.sum_comp (places hk)]; exact sum_congr rfl fun j _ => congrArg _ (turn_place hk a j)

/-- The same map on the quotient ring. -/
def hom : Rg ℤ →+* Rg ℤ := AdjoinRoot.lift (AdjoinRoot.of _) (ρ ^ k) (by
  have : ((ρ : Rg ℤ) ^ k) ^ 256 = -1 := by rw [← pow_mul, mul_comm, pow_mul, ρ_pow]; exact hk.neg_one_pow
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_one, Polynomial.eval₂_one, this, neg_add_cancel])
theorem hom_root : hom hk ρ = ρ ^ k := AdjoinRoot.lift_root _
theorem ev_turn (a : Fin 256 → ℤ) : ev (turn hk a) = hom hk (ev a) := by
  simp only [ev, map_sum, map_mul, map_pow, hom_root]
  rw [sum_turn hk a fun i x => AdjoinRoot.of _ x * (ρ : Rg ℤ) ^ (i : ℕ)]
  refine sum_congr rfl fun j _ => ?_
  have e : hom hk (AdjoinRoot.of _ (a j)) = AdjoinRoot.of _ (a j) := AdjoinRoot.lift_of _
  have p : ((ρ : Rg ℤ) ^ k) ^ (j : ℕ) = (-1) ^ (k * j / 256) * ρ ^ (k * j % 256) := by
    rw [← pow_mul, ← ρ_pow, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have s : AdjoinRoot.of _ (sign k j * a j) = ((-1) ^ (k * j / 256) * AdjoinRoot.of _ (a j) : Rg ℤ) := by
    simp only [sign, eq_intCast]; push_cast; rfl
  rw [e, p, s, place, mul_right_comm, mul_comm (AdjoinRoot.of _ (a j))]
theorem hom_invert (x : Rg ℤ) : hom hk (invert x) = invert (hom hk x) := by
  have r : hom hk (invert ρ) = invert (hom hk ρ) := by
    have a : hom hk (invert ρ) * ρ ^ k = 1 := by
      rw [← hom_root hk, ← (hom hk).map_mul, ← (hom hk).map_one, ← invert_pow (S := ℤ) 1, pow_one]
    have b := invert_pow (S := ℤ) k
    rw [hom_root]
    linear_combination (-hom hk (invert ρ)) * b + invert (ρ ^ k) * a
  have : (hom hk).comp invert = invert.comp (hom hk) := AdjoinRoot.ringHom_ext (RingHom.ext_int _ _) r
  exact DFunLike.congr_fun this x
theorem turn_auto (c : Chal) : mul (turn hk c) (conj (turn hk c)) = turn hk (mul c (conj c)) :=
  ev_injective (by simp only [ev_mul, ev_conj, ev_turn, map_mul, hom_invert])
theorem turn_zero (a : Fin 256 → ℤ) : turn hk a 0 = a 0 := by
  have := turn_place hk a 0
  rw [show place k 0 = 0 from Fin.ext (by simp [place])] at this
  simpa [sign] using this
theorem turn_squares (a : Fin 256 → ℤ) : ∑ i, turn hk a i * turn hk a i = ∑ i, a i * a i := by
  rw [sum_turn hk a fun _ x => x * x]
  exact sum_congr rfl fun j _ => by rcases sign_cases k j with h | h <;> rw [h] <;> ring
theorem turn_injective : Injective (turn hk) := fun a b h => funext fun j => by
  have := congrFun h (place k j)
  rw [turn_place, turn_place] at this
  rcases sign_cases k j with e | e <;> rw [e] at this <;> omega

theorem mem_Ball {c : Chal} : c ∈ Ball ↔ (∀ i, c i = -1 ∨ c i = 0 ∨ c i = 1) ∧ #{i | c i ≠ 0} = 49 := by simp [Ball, Fintype.mem_piFinset]
attribute [local irreducible] Ball
theorem turn_ball {c : Chal} (h : c ∈ Ball) : turn hk c ∈ Ball := by
  obtain ⟨t, w⟩ := mem_Ball.1 h
  refine mem_Ball.2 ⟨fun i => ?_, ?_⟩
  · have := t ((places hk).symm i)
    rcases sign_cases k ((places hk).symm i) with e | e <;> rw [turn, e] <;> omega
  · rw [← w]
    refine card_equiv (places hk).symm fun i => ?_
    rcases sign_cases k ((places hk).symm i) with e | e <;> simp [turn, e]
theorem turn_admitted {c : Chal} (h : Admitted c) : Admitted (turn hk c) := by
  have a := dot_self_conj (conj_mul_conj c) (conj_mul_conj c)
  have b := dot_self_conj (conj_mul_conj (turn hk c)) (conj_mul_conj (turn hk c))
  rw [turn_auto, turn_squares, turn_zero] at b
  simp only [Admitted, sideSquares, sq, turn_auto] at h ⊢
  omega

/-- The admitted challenges of weight 49. -/
def good : Finset Chal := Ball.filter Admitted
theorem mem_good {c : Chal} : c ∈ good ↔ c ∈ Ball ∧ Admitted c := mem_filter
attribute [local irreducible] good
theorem flips : ∀ i : Fin 256, i ≠ 0 → ∃ k ∈ [3, 5, 9, 17, 33, 65, 129, 257], k % 2 = 1 ∧ k * i.val % 256 = i.val ∧ k * i.val / 256 % 2 = 1 := by
  decide +kernel
/-- Off the constant term, the coefficients of `c c*` sum to zero over the admitted challenges. -/
theorem sum_side {i : Fin 256} (hi : i ≠ 0) : ∑ c ∈ good, mul c (conj c) i = 0 := by
  obtain ⟨k, -, h1, h2, h3⟩ := flips i hi
  have hk : Odd k := Nat.odd_iff.2 h1
  have maps : ∀ c ∈ good, turn hk c ∈ good := fun c h =>
    mem_good.2 ⟨turn_ball hk (mem_good.1 h).1, turn_admitted hk (mem_good.1 h).2⟩
  have onto := Finset.surjOn_of_injOn_of_card_le (turn hk) maps (turn_injective hk).injOn le_rfl
  have e : ∑ c ∈ good, -mul c (conj c) i = ∑ c ∈ good, mul c (conj c) i :=
    sum_nbij (turn hk) maps (turn_injective hk).injOn onto fun c _ => by
      have := turn_place hk (mul c (conj c)) i
      rw [show place k i = i from Fin.ext h2, sign, (Nat.odd_iff.2 h3).neg_one_pow] at this
      rw [turn_auto, this]; ring
  rw [sum_neg_distrib] at e; omega
theorem auto_zero {c : Chal} (h : c ∈ Ball) : mul c (conj c) 0 = 49 := by
  obtain ⟨t, w⟩ := mem_Ball.1 h
  rw [← dot_eq, ← (by exact_mod_cast w : ((#{i | c i ≠ 0} : ℕ) : ℤ) = 49), card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_congr rfl fun i _ => by rcases t i with e | e | e <;> simp [e]
theorem cross_zero {n : ℕ} (s : Vec n ℤ) : cross s s 0 = ∑ i, s i ^ 2 := by
  rw [cross, Finset.sum_apply, sum_places]
  exact sum_congr rfl fun j _ => by rw [← dot_eq]; exact sum_congr rfl fun k _ => (sq _).symm
/-- The mean of `‖c s‖²` over the admitted challenges is `49 ‖s‖²`. -/
theorem sum_length {n : ℕ} (s : Vec n ℤ) : ∑ c ∈ good, ∑ i, scale c s i ^ 2 = #good * (49 * ∑ i, s i ^ 2) := by
  simp only [dot_scale_scale, Int.cast_id]
  rw [sum_comm, sum_eq_single 0 (fun i _ hi => by rw [← sum_mul, sum_side hi, zero_mul]) (by simp), ← cross_zero, cross, Finset.sum_apply,
    sum_congr rfl fun c hc => by rw [auto_zero (mem_good.1 hc).1], sum_const, nsmul_eq_mul]

end MoulinTables.Mean
