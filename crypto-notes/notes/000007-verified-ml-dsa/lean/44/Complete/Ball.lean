import Complete.Weights
import Complete.Moments
/-! The product c t₀ as a sum with signs, and the mean of its weights. -/
namespace MlDsa.Complete
open Skel Skel.Dist Orc Signer Signer.Spec
open Problems (polysQ)
open Sig (sibLoop SibInv)

theorem loop_holds (σ : Nat → Bool) (b : List Nat) {i : Nat} {c : Nat → Int} {ps : List Nat} (v : SibInv c i) (l : ps.length + 217 = i)
    (h : Holds σ c ps) : Holds σ (sibLoop σ b i c).1 (places b i ps) := by
  induction b generalizing i c ps with
  | nil => exact h
  | cons j b ih =>
    rw [Sig.sibLoop_cons, places]
    split
    · exact h
    · split
      · exact ih v l h
      · rw [show i + 39 - 256 = ps.length by omega]
        exact ih (v.step (by omega) (by omega) _) (by simp [move]; omega) (h.step (by omega) (by omega) (v.zero i (Nat.le_refl i)))
/-- The entries of t₀ that meet the signs in coefficient n of c t₀. -/
def met (r : Bytes) (t₀ : Nat → Int) (n : Nat) : List Int := (places r 217 []).map fun p : Nat => (Problems.polys t₀ (n / 256)).f ((n % 256 : Nat) - p)
theorem length_met (r : Bytes) (t₀ : Nat → Int) (n : Nat) : (met r t₀ n).length ≤ 39 := by
  have := length_places r 217 [] (by omega)
  rw [met, List.length_map]; simp at this; omega
theorem chal_ok (b : Bytes) : ∃ n : Nat, n ≤ 39 ∧ Sig.IsChallenge n (chal b) :=
  have h := Sig.sampleInBall_challenge (bit b) (b.drop 8)
  ⟨_, h.2.1, h.1⟩
theorem times_le (c : Sig.NP Int) (t₀ : Nat → Int) (n : Nat) :
    (times c t₀ n).natAbs ≤ ((c * Problems.polys t₀ (n / 256)).coeff (n % 256)).natAbs := by
  unfold times cent flat polysQ Problems.polys
  dsimp only
  rw [Lat.toq_mul, Sig.Polys.coef_toq]
  generalize Sig.NP.coeff (R := Int) _ _ = x
  unfold Sig.cmod; split <;> omega
attribute [local irreducible] sibLoop Sig.sumTo in
theorem times_dot (b : Bytes) (t₀ : Nat → Int) (n : Nat) : (times (chal b) t₀ n).natAbs ≤ (dot (bit b) (met (b.drop 8) t₀ n)).natAbs := by
  have h := loop_holds (bit b) (b.drop 8) (i := 217) (c := fun _ => 0) (ps := [])
    ⟨by omega, by omega, fun _ => by simp, fun _ _ => rfl, Sig.sumTo_eq_zero (fun _ _ => by simp [Sig.iv])⟩ rfl
    (fun a => Sig.sumTo_eq_zero fun _ _ => Int.zero_mul _) fun p => (Problems.polys t₀ (n / 256)).f ((n % 256 : Nat) - p)
  refine Nat.le_trans (times_le ..) (Nat.le_of_eq (congrArg _ (Eq.trans ?_ h)))
  rw [Sig.NP.coeff, Sig.NP.mul_f]
  refine Sig.sumTo_congr fun k hk => ?_
  rw [show (chal b).f k = (ball b).1 k from Sig.NP.coeff_ofCoeffs _ hk]
  rfl
theorem cast_squares (v : Nat → Int) (o n : Nat) : (squares v o n : Rat) = lsum (List.range n) fun j => ((v (o + j) ^ 2 : Int) : Rat) := by
  rw [squares, ← cast_sum, ← Rat.intCast_natCast]
  refine congrArg _ ?_
  induction List.range n with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, Int.natCast_add, ih, Int.natCast_pow, abs_square]
theorem row_squares (t₀ : Nat → Int) (i : Nat) :
    lsum (List.range 256) (fun j => (((Problems.polys t₀ i).coeff j ^ 2 : Int) : Rat)) = squares t₀ (256 * i) 256 := by
  rw [cast_squares]
  exact lsum_congr fun j hj => by rw [Problems.polys, Sig.NP.coeff_ofCoeffs _ (List.mem_range.1 hj)]
theorem all_squares (t₀ : Nat → Int) (k : Nat) :
    lsum (List.range k) (fun i => (squares t₀ (256 * i) 256 : Rat)) = squares t₀ 0 (256 * k) := by
  simp only [cast_squares]
  rw [← Problems.PF.lsum_range_mul k 256 fun j i => ((t₀ (256 * i + j) ^ 2 : Int) : Rat)]
  exact lsum_congr fun n _ => by rw [Nat.div_add_mod, Nat.zero_add]
theorem met_le {t₀ : Nat → Int} (h : ∀ n < 1024, (t₀ n).natAbs ≤ 4096) {n : Nat} (hn : n < 1024) (k : Int) :
    ((Problems.polys t₀ (n / 256)).f k).natAbs ≤ 4096 := by
  have := h (256 * (n / 256) + (k % 256).toNat) (by omega)
  simp only [Problems.polys, Sig.NP.ofCoeffs]; split <;> omega
/-- Polynomials above ex, in units of 2^-100, for the ranges of the sum of squares. -/
def pieces : List Piece := [
  ⟨0 * 2 ^ 20, 270 * 2 ^ 20, 307 * 2 ^ 90, 18041438 * 2 ^ 60, 10103104 * 2 ^ 30, 2874418⟩,
  ⟨270 * 2 ^ 20, 340 * 2 ^ 20, 307 * 2 ^ 90, 17938757 * 2 ^ 60, 9457044 * 2 ^ 30, 2471277⟩,
  ⟨340 * 2 ^ 20, 607 * 2 ^ 20, 176682 * 2 ^ 90, 16539620 * 2 ^ 60, 6779861 * 2 ^ 30, 1353447⟩,
  ⟨607 * 2 ^ 20, 624 * 2 ^ 20, 775942 * 2 ^ 90, 13388547 * 2 ^ 60, 3376060 * 2 ^ 30, 439122⟩]
theorem mean_ex {xs : List Int} (hx : ∀ x ∈ xs, x.natAbs ≤ 4096) (hl : xs.length ≤ 39) :
    (iid coin 64).E (fun l => (ex (dot (l.getD · false) xs).natAbs : Rat)) ≤ alpha + beta * pows 2 xs := by
  have k := mean_le (g := fun x => 2 ^ 100 * ex x) (r := [-(2 ^ 100 * drop), 2 ^ 40 * r₁, 2 ^ 40 * r₂, 2 ^ 40 * r₃]) (τ := 39) (B := 4096)
    (α := (2 ^ 100 * alpha).floor) (β := (2 ^ 100 * beta).floor) (ps := pieces) (by decide) (fun x => by
      have v : valueAt [-(2 ^ 100 * drop), 2 ^ 40 * r₁, 2 ^ 40 * r₂, 2 ^ 40 * r₃] x =
          2 ^ 40 * (r₁ * x + r₂ * x ^ 2 + r₃ * x ^ 3 : Nat) - 2 ^ 100 * drop := by
        simp only [valueAt, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]; grind
      rw [v, ex]
      generalize r₁ * x + r₂ * x ^ 2 + r₃ * x ^ 3 = y
      omega) (by decide +kernel) (by decide +kernel) hx hl (n := 64) (by omega)
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_natCast, E_mul_left] at k
  have a : (((2 ^ 100 * alpha : Rat).floor : Int) : Rat) = 2 ^ 100 * alpha ∧ (((2 ^ 100 * beta : Rat).floor : Int) : Rat) = 2 ^ 100 * beta ∧
      (((2 : Int) ^ 100 : Int) : Rat) = 2 ^ 100 := by decide +kernel
  rw [a.1, a.2.1, a.2.2] at k
  grind
attribute [local irreducible] ex alpha beta in
theorem mean_weights {t₀ : Nat → Int} (h : ∀ n < 1024, (t₀ n).natAbs ≤ 4096) :
    (octets 256).E (fun b => (((List.range 1024).map fun n => ex (times (chal b) t₀ n).natAbs).sum : Nat)) ≤
      1024 * alpha + beta * (39 * (squares t₀ 0 1024 : Rat)) := by
  have l : ∀ r n, (met r t₀ n).length ≤ 64 := fun r n => Nat.le_trans (length_met r t₀ n) (by omega)
  have b0 : 0 ≤ alpha ∧ 0 ≤ beta := by decide +kernel
  have a : ∀ b : Bytes, ((((List.range 1024).map fun n => ex (times (chal b) t₀ n).natAbs).sum : Nat) : Rat) ≤
      lsum (List.range 1024) fun n => (ex (dot (fun t => t < 64 && bit b t) (met (b.drop 8) t₀ n)).natAbs : Rat) := fun b => by
    induction List.range 1024 with
    | nil => exact Rat.le_refl
    | cons n u ih =>
      have := Rat.natCast_le_natCast.2 (ex_mono (times_dot b t₀ n))
      rw [List.map_cons, List.sum_cons, Rat.natCast_add, lsum_cons, dot_cut _ (l _ _)]
      grind
  refine Rat.le_trans (E_mono _ a) ?_
  rw [show 256 = 8 + 248 from rfl, split_signs 248 fun σ r => lsum (List.range 1024) fun n => (ex (dot σ (met r t₀ n)).natAbs : Rat)]
  refine E_le_const _ (Rat.add_nonneg (Rat.mul_nonneg (by decide) b0.1) (Rat.mul_nonneg b0.2 (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))) fun r _ => ?_
  have e : ∀ n ∈ List.range 1024, (octets 8).E (fun a => (ex (dot (fun t => t < 64 && bit a t) (met r t₀ n)).natAbs : Rat)) ≤ alpha + beta *
      lsum (places r 217 []) fun p => (((Problems.polys t₀ (n / 256)).f ((n % 256 : Nat) - p) ^ 2 : Int) : Rat) := fun n hn => by
    simp only [dot_cut _ (l r n)]
    rw [law_dot _ (l r n) fun x => (ex x.natAbs : Rat)]
    refine Rat.le_trans (mean_ex (fun x hx => ?_) (length_met r t₀ n)) (le_of_eq' ?_)
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      exact met_le h (List.mem_range.1 hn) _
    · rw [pows, met, List.map_map, cast_sum]; rfl
  have f : ∀ p : Nat, lsum (List.range (256 * 4)) (fun n => (((Problems.polys t₀ (n / 256)).f ((n % 256 : Nat) - p) ^ 2 : Int) : Rat)) =
      squares t₀ 0 (256 * 4) := fun p => by
    rw [Problems.PF.lsum_range_mul 4 256 fun j i => (((Problems.polys t₀ i).f (j - p) ^ 2 : Int) : Rat), ← all_squares]
    exact lsum_congr fun i _ => (rotate _ (fun x => ((x ^ 2 : Int) : Rat)) (fun x => congrArg _ (by grind)) p).1.trans (row_squares t₀ i)
  rw [E_lsum]
  refine Rat.le_trans (lsum_le e) ?_
  rw [lsum_add, lsum_const, lsum_mul_left, lsum_comm, lsum_congr fun p _ => f p, lsum_const, List.length_range]
  refine Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right ?_ Rat.natCast_nonneg) b0.2)
  have := length_met r t₀ 0
  rw [met, List.length_map] at this
  exact Rat.natCast_le_natCast.2 this
end MlDsa.Complete
