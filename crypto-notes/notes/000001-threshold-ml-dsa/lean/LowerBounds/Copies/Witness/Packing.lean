import LowerBounds.Copies.Proof.Packing
/-! # Witnesses and controls: silence limits packing

The field is the integers modulo ML-DSA's prime, and 25 parties hold the points 1 to 25, with secrecy against 8. With no
silent party five values fit on a polynomial, and beside 8 silent parties one. If silence counted as a fault, as under a
clock, nine would fit. The bound also needs slots apart from the live points and a field in which 2 is not 0. -/
noncomputable section
namespace LowerBounds.Copies.Packing
open Finset Polynomial Obstacles.Lemmas

instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

/-- The residues of the numbers from `a` up to `b - 1`. -/
def span (a b : ℕ) : Finset (ZMod 8380417) := (Ico a b).image Nat.cast

theorem cast_inj {x y : ℕ} (hx : x < 100) (hy : y < 100) (h : (x : ZMod 8380417) = y) : x = y := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

theorem card_span {a b : ℕ} (hb : b ≤ 100) : #(span a b) = b - a := by
  rw [span, card_image_of_injOn fun x hx y hy h => cast_inj (by simp at hx; omega) (by simp at hy; omega) h, Nat.card_Ico]

theorem serves_span {n k f : ℕ} (hn : n ≤ 25) (hk : 0 < k ∧ k ≤ 25) (hf : f ≤ n) :
    Serves (span 1 (n + 1)) (span 26 (26 + k)) f ↔ 2 * k + 2 * f ≤ n + 1 := by
  have h1 : #(span 1 (n + 1)) = n := by rw [card_span (by omega)]; omega
  have h2 : #(span 26 (26 + k)) = k := by rw [card_span (by omega)]; omega
  rw [serves_iff (fun h => by simpa using cast_inj (x := 2) (y := 0) (by norm_num) (by norm_num) (by simpa using h)) ?_
    (card_pos.1 (by omega)) (by omega), h1, h2]
  rw [disjoint_left]
  intro z hz hz'
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
  obtain ⟨y, hy, e⟩ := mem_image.1 hz'
  rw [mem_Ico] at hx hy
  have := cast_inj (by omega) (by omega) e
  omega

/-- **Witness.** At 25 parties with secrecy against 8, five slots are served when all are live and six are not. Beside 8
silent parties one slot is served and two are not. -/
theorem at_25 : (Serves (span 1 26) (span 26 31) 8 ∧ ¬ Serves (span 1 26) (span 26 32) 8) ∧
    Serves (span 1 18) (span 26 27) 8 ∧ ¬ Serves (span 1 18) (span 26 28) 8 :=
  ⟨⟨(serves_span (n := 25) (k := 5) le_rfl (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((serves_span (n := 25) (k := 6) le_rfl (by norm_num) (by norm_num)).1 h) (by norm_num)⟩,
    (serves_span (n := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((serves_span (n := 17) (k := 2) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

/-- **Control.** If the 8 silent parties are known to be the faulty ones, no live party is corrupt, and nine slots are served. -/
theorem clock_escapes : Serves (span 1 18) (span 26 35) 0 :=
  (serves_span (n := 17) (k := 9) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num)

/-- **Witness.** At `N = 24 = 3 · 8` with 8 parties silent, an engine keeps one value from 7 of the 16 live parties, and none
keeps it from 8. -/
theorem at_24 : Serves (span 1 17) (span 26 27) 7 ∧ ¬ Serves (span 1 17) (span 26 27) 8 :=
  ⟨(serves_span (n := 16) (k := 1) (by norm_num) (by norm_num) (by norm_num)).2 (by norm_num),
    fun h => absurd ((serves_span (n := 16) (k := 1) (by norm_num) (by norm_num) (by norm_num)).1 h) (by norm_num)⟩

variable {F : Type} [Field F]

/-- **Control.** If the slots are the live points, the parties' own squares are read at every degree. -/
theorem overlap_escapes (live : Finset F) (d : ℕ) : (Engine.ofSquares (live := live) (slots := live) .id).Reads d :=
  Engine.ofSquares_reads _ fun _ _ => rfl

open Classical in
/-- **Control.** In characteristic 2 squaring is additive, and `d + 1` live points read the square. -/
theorem binary_escapes [CharP F 2] (live slots : Finset F) (d : ℕ) (h : d + 1 ≤ #live) :
    ∃ E : Engine F live slots 0, E.Reads d := by
  let c : slots → live → F := fun a i => interpolation live slots (Pi.single i 1) a
  refine ⟨Engine.ofSquares (LinearMap.pi fun a => ∑ i, c a i ^ 2 • LinearMap.proj i), Engine.ofSquares_reads _ fun p hp => ?_⟩
  funext a
  have e : valuesAt slots p a = ∑ i, c a i * valuesAt live p i := by
    have e' := congrArg (fun v => interpolation live slots v a) (pi_eq_sum_univ' (valuesAt live p))
    simp only [interpolation_values (live := live) p (by omega), map_sum, Finset.sum_apply, map_smul] at e'
    simpa [c, mul_comm] using e'
  simp [e, CharTwo.sum_sq, mul_pow]
end LowerBounds.Copies.Packing
