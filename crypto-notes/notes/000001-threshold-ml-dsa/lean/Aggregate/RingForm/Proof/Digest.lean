import Aggregate.Built.Proof.Digest
import Aggregate.Inner.Proof.Unpack.Phase
import Aggregate.RingForm.Statement.Digest

/-! # The rows of the ring digest in both halves give an opening -/

noncomputable section
namespace Aggregate.Ring
open Finset Digest.Family Aggregate.Iop Aggregate.Iop.Decode Aggregate.Circuit Aggregate.Circuit.Compact

variable {limit : ℕ} {ι : Type}

theorem mul_eq (f g : RP (ring limit)) (a b : ℕ → ℤ) (ha : ∀ u : Fin 4096, f u = a u) (hb : ∀ u : Fin 4096, g u = b u)
    (u : Fin 4096) : (f * g) u = (mulX 4096 a b u : ℤ) := by
  rw [mul_comm, Digest.Poly.mul_apply, mulX, ← Fin.sum_univ_eq_sum_range (fun x => a x * if x ≤ u.val then b (u - x)
    else -b (u + 4096 - x)), Int.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  have := Digest.Poly.sub_val u v
  rw [ha, hb, Digest.Poly.sign]
  by_cases c : v ≤ u
  · rw [if_pos c] at this ⊢
    rw [if_pos (Fin.le_def.1 c), this]; push_cast; ring
  · rw [if_neg c] at this ⊢
    rw [if_neg (fun h => c (Fin.le_def.2 h)), this, show 4096 + u.val - v.val = u.val + 4096 - v.val by omega]
    push_cast; ring

theorem read_congr {c c' : ℕ → ℕ → W} (h : ∀ k < 16, c k = c' k) : read (limit := limit) c = read c' := by
  ext t g v
  simp only [read, Matrix.of_apply, Digest.Poly.of_apply, h (v.val % 16) (Nat.mod_lt _ (by norm_num))]

theorem inRange (L : ℕ → W) : InRange (ring limit) (digits L) := fun _ _ u => by
  have := digits_ofParts L u u.2
  refine ⟨this.1, this.2.trans_eq ?_⟩
  show bound _ = ((if u.val % 16 < 5 then 1654 else if u.val % 16 < 10 then 1022 else
    if u.val % 16 = 10 then 255 else 0 : ℕ) : ℤ)
  unfold bound
  split_ifs <;> rfl

theorem spread_digits (L : ℕ → W) : spread (limit := limit) (digits L) = Built.Table.digits (digit L) := by
  ext c g v
  simp only [spread, digits, Built.Table.digits, Matrix.of_apply, Digest.Poly.of_apply, Fin.val_ofNat, ofParts]
  have := c.2; have := g.2; have := v.2
  split_ifs with h
  · rw [Nat.mod_eq_of_lt (a := 16 * v.val + (6 * c.val + g.val)) (by omega)]
    congr 1 <;> omega
  · unfold digit; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- One row of the sum, modulo both primes, is one coefficient of the sum in the ring. -/
theorem sum_eq (s : Finset ι) (M : ι → KeyMatrix (ring limit)) (B : ι → ℕ → W) (R : ℕ → ι → ℕ → ℕ → ℤ) (t : Row (ring limit))
    (f : ι → ℕ → ℤ) (o : ℕ) (C : ℤ) (v : Fin 4096) (hM : ∀ j ∈ s, ∀ x : Fin 4096, M j t 0 x = f j x)
    (hf : ∀ π < 2, ∀ j ∈ s, ∀ k < 16, ∀ u < 256, R π j (o + k) u = part (f j) k u % qHalf π)
    (h : ∀ π < 2, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) o (v % 16) i) (digit (B j) i) (v / 16) ≡ C
      [ZMOD qHalf π]) : (∑ j ∈ s, M j * red (ring limit) (digits (B j))) t 0 v = (C : ZMod Digest.P) := by
  have e : ∑ j ∈ s, mulX 4096 (f j) (ofParts (digit (B j))) v ≡ C [ZMOD P] := by
    refine modEq_P fun π hπ => Int.ModEq.trans (Int.ModEq.sum fun j hj => ?_) (h π hπ)
    rw [mulX_parts _ _ (fun i hi u => by
      unfold digit; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]) v.2]
    refine Int.ModEq.sum fun i hi => mulX_modEq (by omega) (fun u hu => ?_) fun _ _ => Int.ModEq.refl _
    exact (turn_modEq (hf π hπ j hj) (by omega) (mem_range.1 hi) hu).symm
  rw [← (ZMod.intCast_eq_intCast_iff _ _ Digest.P).2 e, Matrix.sum_apply, Digest.Poly.sum_apply, Int.cast_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Matrix.mul_apply, Fin.sum_univ_one]
  exact mul_eq _ _ _ _ (hM j hj) (fun x => by simp [red, digits]) v

theorem upper_eq (G : KeyMatrix (ring limit)) (x : Fin 4096) : G (.inl 0) 0 x = (upper G x : ℤ) := by
  simp [upper]
theorem lower_eq (G : KeyMatrix (ring limit)) (x : Fin 4096) : G (.inr 0) 0 x = (lower G x : ℤ) := by
  simp [lower]

/-- The exact sums: the upper row is c1 of the spare slots, and the lower row is c2 where digits stand. -/
theorem sums (s : Finset ι) (M : ι → KeyMatrix (ring limit)) (B : ι → ℕ → W) (S : ℕ → ℕ → W) (R : ℕ → ι → ℕ → ℕ → ℤ)
    (hR : ∀ π < 2, ∀ j ∈ s, ∀ k < 16, ∀ u < 256, R π j (37 + k) u = part (upper (M j)) k u % qHalf π ∧
      R π j (53 + k) u = part (lower (M j)) k u % qHalf π)
    (h : ∀ π < 2, ∀ u < 256,
      (∀ k < 16, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 37 k i) (digit (B j) i) u ≡ c1 (S k) u [ZMOD qHalf π]) ∧
      ∀ k < 11, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 53 k i) (digit (B j) i) u ≡ c2 (S k) u [ZMOD qHalf π])
    (v : Fin 4096) : let Y := ∑ j ∈ s, M j * red (ring limit) (digits (B j))
    Y (.inl 0) 0 v = (c1 (S (v % 16)) (v / 16) : ℤ) ∧ (v.val % 16 < 11 → Y (.inr 0) 0 v = (c2 (S (v % 16)) (v / 16) : ℤ)) :=
  ⟨sum_eq s M B R _ (fun j => upper (M j)) 37 _ v (fun j _ => upper_eq _) (fun π a j b k c u d => (hR π a j b k c u d).1)
      fun π hπ => (h π hπ _ (by omega)).1 _ (by omega),
    fun hv => sum_eq s M B R _ (fun j => lower (M j)) 53 _ v (fun j _ => lower_eq _)
      (fun π a j b k c u d => (hR π a j b k c u d).2) fun π hπ => (h π hπ _ (by omega)).2 _ hv⟩

/-- With the clear words shown, the digits open the digest. -/
theorem opens (s : Finset ι) (M : ι → KeyMatrix (ring limit)) (B : ι → ℕ → W) (S clear : ℕ → ℕ → W)
    (R : ℕ → ι → ℕ → ℕ → ℤ)
    (hR : ∀ π < 2, ∀ j ∈ s, ∀ k < 16, ∀ u < 256, R π j (37 + k) u = part (upper (M j)) k u % qHalf π ∧
      R π j (53 + k) u = part (lower (M j)) k u % qHalf π)
    (h : ∀ π < 2, ∀ u < 256,
      (∀ k < 16, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 37 k i) (digit (B j) i) u ≡ c1 (S k) u [ZMOD qHalf π]) ∧
      ∀ k < 11, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 53 k i) (digit (B j) i) u ≡ c2 (S k) u [ZMOD qHalf π])
    (hS : ∀ k < 16, Shows (S k) (clear k)) : Opens (ring limit) M s (value clear) fun j => digits (B j) := by
  refine ⟨fun j _ => inRange _, fun t g v b hb => ?_⟩
  obtain rfl : g = 0 := Subsingleton.elim _ _
  obtain ⟨h1, h2⟩ := sums s M B S R hR h v
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := dec_split _ _ (hS (v % 16) (by omega)) (v / 16)
    (by have : v.val < 4096 := v.2; omega)
  rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
  · obtain rfl : 25590 = b := Option.some.inj hb
    refine ⟨(e1 (S (v % 16)) (v / 16)).toNat, by omega, ?_⟩
    rw [h1, a1, ← Int.cast_natCast, Int.toNat_of_nonneg a2]
    simp [value]
  · simp only [allowance, Option.mem_def] at hb
    split_ifs at hb with c1 c2 c3 c4 <;> try omega
    all_goals
      obtain rfl : 67084670 = b := Option.some.inj hb
      refine ⟨(e2 (S (v % 16)) (v / 16)).toNat, by omega, ?_⟩
      rw [h2 (by omega), a4, ← Int.cast_natCast, Int.toNat_of_nonneg a5]
      simp [value]

/-- An opening of `value` with the remainders of a good table opens `read`. -/
theorem opens_read (s : Finset ι) (M : ι → KeyMatrix (ring limit)) (B : ι → ℕ → W) (S clear : ℕ → ℕ → W)
    (R : ℕ → ι → ℕ → ℕ → ℤ)
    (hR : ∀ π < 2, ∀ j ∈ s, ∀ k < 16, ∀ u < 256, R π j (37 + k) u = part (upper (M j)) k u % qHalf π ∧
      R π j (53 + k) u = part (lower (M j)) k u % qHalf π)
    (h : ∀ π < 2, ∀ u < 256,
      (∀ k < 16, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 37 k i) (digit (B j) i) u ≡ c1 (S k) u [ZMOD qHalf π]) ∧
      ∀ k < 11, ∑ j ∈ s, ∑ i ∈ range 11, mulX 256 (turn (R π j) 53 k i) (digit (B j) i) u ≡ c2 (S k) u [ZMOD qHalf π])
    (hS : ∀ k < 16, Shows (S k) (clear k)) : Opens (ring limit) M s (read clear) fun j => digits (B j) := by
  have o := opens s M B S clear R hR h hS
  refine ⟨o.1, fun t g v b hb => ?_⟩
  obtain rfl : g = 0 := Subsingleton.elim _ _
  rcases t with t | t <;> obtain rfl : t = 0 := Subsingleton.elim _ _
  swap
  · exact o.2 _ _ v b hb
  obtain rfl : 25590 = b := Option.some.inj hb
  have hu : v.val / 16 < 256 := by have : v.val < 4096 := v.2; omega
  have hk := hS (v % 16) (by omega)
  obtain ⟨a1, -, a3, -⟩ := dec_split _ _ hk _ hu
  have p := plane_shown (π := 39) hk hu (by omega)
  have r1 := loD_range (S (v % 16)) 0 (v / 16)
  have r2 := bits_range (S (v % 16)) 20 8 (v / 16)
  refine ⟨(loD (S (v % 16)) 0 (v / 16) + 64 * bits (S (v % 16)) 20 8 (v / 16)).toNat, by omega, ?_⟩
  rw [(sums s M B S R hR h v).1, a1, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega), e1, p, Y1]
  simp only [read, Matrix.of_apply, Digest.Poly.of_apply, Sum.elim_inl]
  push_cast
  ring

end Aggregate.Ring
