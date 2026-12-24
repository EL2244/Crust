import Aggregate.Inner.Statement.Unpack

open Finset Polynomial

namespace Aggregate.Iop.Decode

def ev {R : Type} [CommRing R] (ρ : R) (n : ℕ) (f : ℕ → ℤ) : R := ∑ x ∈ range n, (f x : R) * ρ ^ x

section
variable {R : Type} [CommRing R] {ρ : R}

theorem ev_congr {n : ℕ} {f g : ℕ → ℤ} (h : ∀ x < n, f x = g x) : ev ρ n f = ev ρ n g :=
  sum_congr rfl fun x hx => by rw [h x (mem_range.1 hx)]

theorem ev_shift {n : ℕ} (hρ : ρ ^ n = -1) (g : ℕ → ℤ) {x : ℕ} (hx : x ≤ n) :
    ev ρ n (fun c => if x ≤ c then g (c - x) else -g (c + n - x)) = ρ ^ x * ev ρ n g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hx
  unfold ev
  rw [sum_range_add]
  conv_rhs => rw [add_comm x m, sum_range_add, mul_add, mul_sum, mul_sum]
  rw [add_comm]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    beta_reduce
    rw [if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left, pow_add]; ring
  · refine sum_congr rfl fun c hc => ?_
    have hc' := mem_range.1 hc
    beta_reduce
    rw [if_neg (by omega), show c + (x + m) - x = m + c by omega]
    have : ρ ^ x * ρ ^ (m + c) = -ρ ^ c := by
      rw [← pow_add, show x + (m + c) = (x + m) + c by omega, pow_add, hρ]; ring
    push_cast
    linear_combination (-(g (m + c) : R)) * this

theorem ev_mulX {n : ℕ} (hρ : ρ ^ n = -1) (f g : ℕ → ℤ) :
    ev ρ n (mulX n f g) = ev ρ n f * ev ρ n g := by
  have : ev ρ n (mulX n f g) = ∑ x ∈ range n, (f x : R) *
      ev ρ n (fun c => if x ≤ c then g (c - x) else -g (c + n - x)) := by
    unfold ev mulX
    simp only [Int.cast_sum, Int.cast_mul, sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun c _ => by ring
  rw [this]
  conv_rhs => rw [ev, sum_mul]
  exact sum_congr rfl fun x hx => by rw [ev_shift hρ g (mem_range.1 hx).le]; ring

theorem ev_sum {ι : Type} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℤ) :
    ev ρ n (fun c => ∑ i ∈ s, F i c) = ∑ i ∈ s, ev ρ n (F i) := by
  unfold ev
  simp only [Int.cast_sum, sum_mul]
  rw [sum_comm]

theorem sum_range_blocks (F : ℕ → R) (a b : ℕ) :
    ∑ x ∈ range (a * b), F x = ∑ u ∈ range b, ∑ t ∈ range a, F (a * u + t) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem ev_parts (f : ℕ → ℤ) :
    ev ρ 4096 f = ∑ t ∈ range 16, ρ ^ t * ev (ρ ^ 16) 256 (part f t) := by
  unfold ev part
  rw [show 4096 = 16 * 256 from rfl, sum_range_blocks, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun u _ => by rw [pow_add, pow_mul]; ring
end

abbrev Rn (n : ℕ) : Type := AdjoinRoot (X ^ n + 1 : ℤ[X])

theorem root_pow (n : ℕ) : (AdjoinRoot.root (X ^ n + 1 : ℤ[X])) ^ n = -1 := by
  have := AdjoinRoot.eval₂_root (X ^ n + 1 : ℤ[X])
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at this
  exact eq_neg_of_add_eq_zero_left this

theorem ev_inj {n : ℕ} {f g : ℕ → ℤ}
    (h : ev (AdjoinRoot.root (X ^ n + 1 : ℤ[X])) n f = ev (AdjoinRoot.root (X ^ n + 1 : ℤ[X])) n g) :
    ∀ c < n, f c = g c := by
  intro c hc
  set D : ℤ[X] := ∑ x ∈ range n, C (f x - g x) * X ^ x with hD
  have h0 : AdjoinRoot.mk (X ^ n + 1 : ℤ[X]) D = 0 := by
    rw [hD, map_sum]
    have : ∀ x ∈ range n, AdjoinRoot.mk (X ^ n + 1 : ℤ[X]) (C (f x - g x) * X ^ x) =
        (f x : Rn n) * AdjoinRoot.root _ ^ x - (g x : Rn n) * AdjoinRoot.root _ ^ x := by
      intro x _
      rw [map_mul, map_pow, AdjoinRoot.mk_X, eq_intCast C, map_intCast]
      push_cast; ring
    rw [sum_congr rfl this, sum_sub_distrib]
    exact sub_eq_zero.2 h
  have hdeg : D.degree < (X ^ n + 1 : ℤ[X]).degree := by
    rw [← C_1, degree_X_pow_add_C (by omega), hD, ← Fin.sum_univ_eq_sum_range
      (fun x => C (f x - g x) * X ^ x)]
    exact degree_sum_fin_lt _
  have hz : D = 0 := eq_zero_of_dvd_of_degree_lt (AdjoinRoot.mk_eq_zero.1 h0) hdeg
  have := congrArg (fun r => r.coeff c) hz
  simp only [hD, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [sum_ite_eq, if_pos (mem_range.2 hc)] at this
  exact sub_eq_zero.1 this

theorem mulX_comm {n c : ℕ} (hc : c < n) (f g : ℕ → ℤ) : mulX n f g c = mulX n g f c :=
  ev_inj (by rw [ev_mulX (root_pow n), ev_mulX (root_pow n), mul_comm]) c hc

theorem mulX_modEq {n c : ℕ} (hc : c < n) {m : ℤ} {f f' g g' : ℕ → ℤ}
    (hf : ∀ x < n, f x ≡ f' x [ZMOD m]) (hg : ∀ x < n, g x ≡ g' x [ZMOD m]) :
    mulX n f g c ≡ mulX n f' g' c [ZMOD m] := by
  unfold mulX
  refine Int.ModEq.sum fun x hx => ?_
  have hx' := mem_range.1 hx
  refine (hf x hx').mul ?_
  split_ifs with h
  · exact hg _ (by omega)
  · exact (hg _ (by omega)).neg

theorem mulX_congr {n c : ℕ} (hc : c < n) {f f' g g' : ℕ → ℤ}
    (hf : ∀ x < n, f x = f' x) (hg : ∀ x < n, g x = g' x) : mulX n f g c = mulX n f' g' c := by
  have := mulX_modEq (m := 0) (f := f) (f' := f') (g := g) (g' := g') hc
    (fun x hx => by rw [hf x hx]) (fun x hx => by rw [hg x hx])
  simpa [Int.ModEq] using this

theorem mulX_neg_left (n c : ℕ) (f g : ℕ → ℤ) :
    mulX n (fun x => -f x) g c = -mulX n f g c := by
  unfold mulX; rw [← sum_neg_distrib]; exact sum_congr rfl fun x _ => by ring

def turn0 (f : ℕ → ℤ) (k i : ℕ) : ℕ → ℤ := fun u =>
  if i ≤ k then part f (k - i) u
  else if u = 0 then -(part f (16 + k - i) 255) else part f (16 + k - i) (u - 1)

theorem turn_modEq {m : ℤ} {R : ℕ → ℕ → ℤ} {f : ℕ → ℤ} {o : ℕ}
    (h : ∀ t < 16, ∀ u < 256, R (o + t) u = part f t u % m) {k i u : ℕ} (hk : k < 16) (hi : i < 11)
    (hu : u < 256) : turn R o k i u ≡ turn0 f k i u [ZMOD m] := by
  unfold turn turn0
  split_ifs with h1 h2
  · rw [show o + k - i = o + (k - i) by omega, h _ (by omega) _ hu]; exact Int.mod_modEq _ _
  · rw [show o + 16 + k - i = o + (16 + k - i) by omega, h _ (by omega) _ (by omega)]
    exact (Int.mod_modEq _ _).neg
  · rw [show o + 16 + k - i = o + (16 + k - i) by omega, h _ (by omega) _ (by omega)]
    exact Int.mod_modEq _ _

theorem ev_turn0 {R : Type} [CommRing R] {y : R} (hy : y ^ 256 = -1) (f : ℕ → ℤ) (k i : ℕ) :
    ev y 256 (turn0 f k i) =
      if i ≤ k then ev y 256 (part f (k - i)) else y * ev y 256 (part f (16 + k - i)) := by
  split_ifs with h
  · exact ev_congr fun u _ => by simp [turn0, h]
  · have := ev_shift hy (part f (16 + k - i)) (x := 1) (by omega)
    rw [pow_one] at this
    rw [← this]
    refine ev_congr fun u _ => ?_
    simp only [turn0, if_neg h]
    by_cases hu : u = 0
    · subst hu; simp
    · rw [if_neg hu, if_pos (by omega)]

theorem turn_sum {R : Type} [CommRing R] (ρ : R) (A : ℕ → R) {i : ℕ} (hi : i < 11) :
    ∑ k ∈ range 16, ρ ^ k * (if i ≤ k then A (k - i) else ρ ^ 16 * A (16 + k - i)) =
      ρ ^ i * ∑ t ∈ range 16, ρ ^ t * A t := by
  interval_cases i <;> simp [sum_range_succ] <;> ring

theorem mulX_parts (a : ℕ → ℤ) (D : ℕ → ℕ → ℤ) (hD : ∀ i, 11 ≤ i → ∀ u, D i u = 0) {c : ℕ}
    (hc : c < 4096) :
    mulX 4096 a (ofParts D) c = ∑ i ∈ range 11, mulX 256 (turn0 a (c % 16) i) (D i) (c / 16) := by
  refine ev_inj (g := ofParts fun k u => ∑ i ∈ range 11, mulX 256 (turn0 a k i) (D i) u) ?_ c hc
  have h1 := root_pow 4096
  generalize AdjoinRoot.root (X ^ 4096 + 1 : ℤ[X]) = ρ at h1 ⊢
  have hy : (ρ ^ 16) ^ 256 = -1 := by rw [← pow_mul]; exact h1
  have hp : ∀ (F : ℕ → ℕ → ℤ) (t : ℕ), t ∈ range 16 → part (ofParts F) t = F t := by
    intro F t ht
    have := mem_range.1 ht
    funext u
    simp only [part, ofParts]
    rw [show (16 * u + t) % 16 = t by omega, show (16 * u + t) / 16 = u by omega]
  have L : ev ρ 4096 (ofParts D) = ∑ i ∈ range 11, ρ ^ i * ev (ρ ^ 16) 256 (D i) := by
    rw [ev_parts, sum_congr rfl fun t ht => by rw [hp D t ht]]
    refine (sum_subset (range_subset_range.2 (by omega)) fun t _ ht => ?_).symm
    rw [show D t = fun _ => 0 from funext (hD _ (by simpa using ht))]
    simp [ev]
  have R : ev ρ 4096 (ofParts fun k u => ∑ i ∈ range 11, mulX 256 (turn0 a k i) (D i) u) =
      ∑ k ∈ range 16, ∑ i ∈ range 11, ρ ^ k * (if i ≤ k then ev (ρ ^ 16) 256 (part a (k - i))
        else ρ ^ 16 * ev (ρ ^ 16) 256 (part a (16 + k - i))) * ev (ρ ^ 16) 256 (D i) := by
    rw [ev_parts]
    refine sum_congr rfl fun k hk => ?_
    rw [hp _ k hk, ev_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [ev_mulX hy, ev_turn0 hy, mul_assoc]
  rw [ev_mulX h1, L, R, sum_comm, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul, turn_sum ρ (fun t => ev (ρ ^ 16) 256 (part a t)) (mem_range.1 hi), ← ev_parts]
  ring

end Aggregate.Iop.Decode
