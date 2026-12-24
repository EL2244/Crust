import Nunatak.Engine.Proof.Check.Interp
/-! # The plan, positions, layout and the sum of the verifiers' claims

Facts about the sizes that Algorithm C1 picks, the positions of the values in a level's message, the layout of the
relations in slots, and the verifiers' shares: which levels each quantity reads, and that the two verifiers' claims sum
to the claim computed from the sums of their shares. -/
noncomputable section
namespace Nunatak.Engine.Check
open Classical Finset Function

/-! ## The plan -/

theorem least_spec (e m : ℕ) : 1 ≤ least e m ∧ m ≤ least e m ^ (e + 1) := by
  have hne : {L | 1 ≤ L ∧ m ≤ L ^ (e + 1)}.Nonempty :=
    ⟨max m 1, le_max_right _ _, (le_max_left m 1).trans (le_self_pow (le_max_right m 1) (Nat.succ_ne_zero e))⟩
  exact Nat.sInf_mem hne

theorem before_pos (ns : ℕ) : ∀ k, 1 ≤ before ns k
  | 0 => le_max_right _ _
  | k + 1 => by
    unfold before
    split_ifs with h
    · exact le_max_right _ _
    · have h1 := before_pos ns k
      have h2 := (least_spec (4 - k) (before ns k)).1
      exact (Nat.le_div_iff_mul_le (by omega)).2 (by omega)

theorem width_pos (ns k : ℕ) : 1 ≤ width ns k := (least_spec _ _).1

theorem before_le_width (ns : ℕ) : before ns 4 ≤ width ns 4 := by
  have := (least_spec (4 - 4) (before ns 4)).2
  simpa [width] using this

theorem before_succ (ns k : ℕ) (hk : k ≠ 0) :
    before ns (k + 1) = (before ns k + width ns k - 1) / width ns k := by
  rw [before, if_neg hk]; rfl

theorem le_mul_blocks (n L : ℕ) (hL : 1 ≤ L) : n ≤ L * blocks n L := by
  unfold blocks
  have h1 := Nat.div_add_mod (max n 1 + L - 1) L
  have h2 := Nat.mod_lt (max n 1 + L - 1) (show 0 < L by omega)
  have h3 : n ≤ max n 1 := le_max_left _ _
  generalize L * ((max n 1 + L - 1) / L) = A at *
  omega

section Vectors
variable {E K : Type} [Field E] [CommRing K]

theorem vecAt_two (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) (k : ℕ) :
    vecAt φ nd pr c tab pts (k + 2) =
      (fold nd (width pr.sum (k + 1)) (blocks (vecAt φ nd pr c tab pts (k + 1)).2 (width pr.sum (k + 1)))
        (vecAt φ nd pr c tab pts (k + 1)).1 (pt pts (k + 1)),
       blocks (vecAt φ nd pr c tab pts (k + 1)).2 (width pr.sum (k + 1))) := rfl

/-- The length of the vector that level `k` works on: `max(len, 1)` is the `m` of Algorithm C1 before level `k`. -/
theorem len_vecAt (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) :
    ∀ k, 1 ≤ k → max (vecAt φ nd pr c tab pts k).2 1 = before pr.sum k
  | 0, h => absurd h (by norm_num)
  | 1, _ => by simp [vecAt, before]
  | k + 2, _ => by
    rw [vecAt_two]
    have ih := len_vecAt φ nd pr c tab pts (k + 1) (by omega)
    have hb : before pr.sum (k + 2) = (before pr.sum (k + 1) + width pr.sum (k + 1) - 1) / width pr.sum (k + 1) :=
      before_succ _ _ (by omega)
    have hp := before_pos pr.sum (k + 2)
    unfold blocks
    rw [ih, ← hb]
    exact max_eq_left hp

theorem len_le_width (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) :
    (vecAt φ nd pr c tab pts 4).2 ≤ width pr.sum 4 := by
  have := len_vecAt φ nd pr c tab pts 4 (by norm_num)
  have h2 := before_le_width pr.sum
  omega

/-- Entries of a vector past its length are zero: the padding. -/
theorem vecAt_zero (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) (pts : Fin 5 → E) :
    ∀ k e, (vecAt φ nd pr c tab pts k).2 ≤ e → (vecAt φ nd pr c tab pts k).1 e = 0
  | 0, _, _ => rfl
  | 1, e, h => by simp only [vecAt] at h ⊢; unfold fold₁; rw [if_neg (by omega)]
  | k + 2, e, h => by rw [vecAt_two] at h ⊢; dsimp only [fold] at h ⊢; rw [if_neg (by omega)]

/-- The vector of level `j` reads the points before `j` alone. -/
theorem vecAt_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c : ℕ → E) (tab : ℕ → K) {pts pts' : Fin 5 → E} :
    ∀ j, (∀ k < j, pt pts k = pt pts' k) → vecAt φ nd pr c tab pts j = vecAt φ nd pr c tab pts' j
  | 0, _ => rfl
  | 1, h => by simp only [vecAt]; rw [h 0 (by norm_num)]
  | k + 2, h => by
    rw [vecAt_two, vecAt_two, vecAt_congr φ nd pr c tab (k + 1) (fun m hm => h m (by omega)), h (k + 1) (by omega)]

/-- A verifier's claim after `j` points reads the points and given shares of the levels before `j` alone. -/
theorem claimAt_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (l : ℕ → K) (w : ℕ → E) {g g' : ℕ → ℕ → E}
    {pts pts' : Fin 5 → E} : ∀ j, (∀ k < j, pt pts k = pt pts' k ∧ g k = g' k) →
      claimAt φ nd pr l w g pts j = claimAt φ nd pr l w g' pts' j
  | 0, _ => rfl
  | 1, h => by simp only [claimAt]; rw [(h 0 (by norm_num)).1, (h 0 (by norm_num)).2]
  | k + 2, h => by
    simp only [claimAt]
    rw [claimAt_congr φ nd pr l w (k + 1) (fun m hm => h m (by omega)), (h (k + 1) (by omega)).1,
      (h (k + 1) (by omega)).2]

end Vectors

/-! ## Positions -/

/-- The nodes of level `k` whose values the prover sends. -/
def Sent (ns k y : ℕ) : Prop :=
  if k = 0 then 17 ≤ y ∧ y ≤ 31
  else if k = 4 then y ≤ 2 * width ns 4 ∧ y ≠ width ns 4
  else 1 ≤ y ∧ y ≤ 2 * width ns k - 1 ∧ y ≠ width ns k

theorem posOf_sent (ns k y : ℕ) (hy : Sent ns k y) :
    posOf ns k y < count ns k ∧ nodeAt ns k (posOf ns k y) = y := by
  have hL := width_pos ns k
  have hL4 := width_pos ns 4
  unfold Sent at hy
  unfold posOf count nodeAt
  split_ifs at hy ⊢ <;> omega

/-! ## The layout of slots -/

theorem rel_cons_lt (a : ℕ) (pr : List ℕ) {s : ℕ} (h : s < a) : rel (a :: pr) s = 0 := by simp [rel, h]
theorem rel_cons_add (a : ℕ) (pr : List ℕ) (s : ℕ) : rel (a :: pr) (a + s) = rel pr s + 1 := by simp [rel]

/-- A sum over slots is a sum over relations and their products. -/
theorem sum_slots {M : Type} [AddCommMonoid M] : ∀ (pr : List ℕ) (f : ℕ → ℕ → M),
    ∑ s ∈ range pr.sum, f (rel pr s) s = ∑ j ∈ range pr.length, ∑ t ∈ range (pr.getD j 0), f j (slot pr j t)
  | [], f => by simp
  | a :: pr, f => by
    have h1 : ∑ s ∈ range (a :: pr).sum, f (rel (a :: pr) s) s =
        ∑ t ∈ range a, f 0 t + ∑ s ∈ range pr.sum, f (rel pr s + 1) (a + s) := by
      rw [List.sum_cons, sum_range_add]
      congr 1
      · exact sum_congr rfl fun t ht => by rw [rel_cons_lt a pr (mem_range.1 ht)]
      · exact sum_congr rfl fun s _ => by rw [rel_cons_add]
    have h2 : ∑ j ∈ range (a :: pr).length, ∑ t ∈ range ((a :: pr).getD j 0), f j (slot (a :: pr) j t) =
        ∑ j ∈ range pr.length, ∑ t ∈ range (pr.getD j 0), f (j + 1) (a + slot pr j t) + ∑ t ∈ range a, f 0 t := by
      rw [List.length_cons, sum_range_succ']
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp [slot, List.take_succ_cons, add_assoc]
      · simp [slot]
    rw [h1, h2, sum_slots pr (fun j s => f (j + 1) (a + s)), add_comm]

/-! ## The sum of the verifiers' claims -/

section Sums
variable {E K : Type} [Field E] [CommRing K]

/-- The claim after `j` points, computed from the sums `S₀` of the verifiers' shares at level 0 and `S k` at later levels. -/
def sumClaim (nd : ℕ → E) (pr : List ℕ) (S₀ : ℕ → E) (S : ℕ → ℕ → E) (pts : Fin 5 → E) : ℕ → E
  | 0 => 0
  | 1 => takeAt nd 1 31 S₀ (pt pts 0)
  | k + 2 => takeAt nd 1 (2 * width pr.sum (k + 1) - 1)
      (sharesL (width pr.sum (k + 1)) (sumClaim nd pr S₀ S pts (k + 1)) (S (k + 1))) (pt pts (k + 1))

theorem sharesL_add (L : ℕ) (c c' : E) (g g' : ℕ → E) (y : ℕ) :
    sharesL L c g y + sharesL L c' g' y = sharesL L (c + c') (fun m => g m + g' m) y := by
  unfold sharesL
  split_ifs
  · rw [sum_add_distrib]; ring
  · rfl

/-- The two verifiers' claims sum to the claim of the sums of their shares. -/
theorem claimAt_add (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (l₁ l₂ : ℕ → K) (w : ℕ → E) (g₁ g₂ : ℕ → ℕ → E)
    (pts : Fin 5 → E) : ∀ j, claimAt φ nd pr l₁ w g₁ pts j + claimAt φ nd pr l₂ w g₂ pts j =
      sumClaim nd pr (fun y => shares₀ φ pr l₁ w (g₁ 0) y + shares₀ φ pr l₂ w (g₂ 0) y)
        (fun k y => g₁ k y + g₂ k y) pts j
  | 0 => by simp [claimAt, sumClaim]
  | 1 => by simp only [claimAt, sumClaim]; rw [takeAt_add]
  | k + 2 => by
    simp only [claimAt, sumClaim]
    rw [takeAt_add]
    refine takeAt_congr _ _ _ (fun y _ => ?_) _
    rw [sharesL_add, claimAt_add φ nd pr l₁ l₂ w g₁ g₂ pts (k + 1)]

/-- The second entries of the final pairs sum to the value at the last point of the sums of the shares of level 4. -/
theorem pair_snd_add (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (c₁ c₂ : ℕ → E) (t₁ t₂ l₁ l₂ : ℕ → K) (w : ℕ → E)
    (g₁ g₂ : ℕ → ℕ → E) (p₁ p₂ : E) (pts : Fin 5 → E) :
    (pairOf φ nd pr c₁ t₁ l₁ w g₁ p₁ pts).2 + (pairOf φ nd pr c₂ t₂ l₂ w g₂ p₂ pts).2 =
      takeAt nd 0 (2 * width pr.sum 4)
        (sharesL (width pr.sum 4) (sumClaim nd pr (fun y => shares₀ φ pr l₁ w (g₁ 0) y + shares₀ φ pr l₂ w (g₂ 0) y)
          (fun k y => g₁ k y + g₂ k y) pts 4) (fun y => g₁ 4 y + g₂ 4 y)) (pts 4) := by
  simp only [pairOf]
  rw [takeAt_add]
  refine takeAt_congr _ _ _ (fun y _ => ?_) _
  rw [sharesL_add, claimAt_add]

end Sums
end Nunatak.Engine.Check
