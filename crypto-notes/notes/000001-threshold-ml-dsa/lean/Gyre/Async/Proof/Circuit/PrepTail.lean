import Gyre.Async.Proof.Arith.PrepTail
import Gyre.Async.Proof.Circuit.PrepDefs
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (Shows noise)

variable {α : Type} {b b' : ℕ → Vec 6 Fq} {a : α}

attribute [local irreducible] Coin.unif

theorem pairs_shows (n : ℕ) {f : (ℕ → Vec 6 Fq) → Circ Fq α} {N : Coin.P (List (List Fq))}
    (h : Shows (f (paired b n)) N a) : Shows (pairs b n >>= f) (noise^[n] N) a := by
  induction n generalizing f N with
  | zero => exact h
  | succ j ih =>
    rw [pairs, bind_assoc, Function.iterate_succ_apply]
    refine ih ?_
    rw [bind_assoc]
    exact Shows.product h

theorem digit_paired (d : Vec 6 Fq) (f : ℕ → ℕ → Prop) {j : ℕ} (hj : j < 7) :
    digit d b (paired b 7) f j = digit d b (fun j => b (2 * j + 10) * b (2 * j + 9)) f j := by
  unfold digit
  rw [paired_apply b hj]

theorem rounding_shows {d u r4 : Vec 6 Fq} {ub : ℕ → Vec 6 Fq} {f : Vec 6 Fq → Circ Fq α} {N : Coin.P (List (List Fq))}
    (h : Shows (f (rounded d u r4 ub b)) N a) : Shows (rounding d u r4 ub b >>= f) (noise^[24] N) a := by
  have e : noise^[24] N = (noise <| noise <| noise <| noise^[7] <| noise <| noise <| noise <| noise <| noise <|
    noise <| noise <| noise <| noise <| noise <| noise <| noise <| noise <| noise N) := rfl
  rw [e]
  unfold rounding
  simp only [bind_assoc, pure_bind]
  refine .differ (.differ (.differ (pairs_shows 7 ?_)))
  simp (disch := omega) only [digit_paired]
  refine .product (.product (.product (.product (.product (.product (.product ?_))))))
  exact .product (.product (.product (.product (.product (.product (.product h))))))

theorem tail_shows (xi lam : Vec 5 Fq) (x u r4 r23 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) :
    Shows (tail xi lam x u r4 r23 ub b) (tailNoise (x - r23))
      (some ⟨xi, lam, x, rounded (x - r23) u r4 ub b, x - r23⟩) :=
  .reveal (rounding_shows (Shows.pure _))

theorem pairs_congr (n : ℕ) (h : ∀ i < 2 * n + 9, b i = b' i) : pairs b n = pairs b' n := by
  induction n with
  | zero => rfl
  | succ j ih => rw [pairs, pairs, ih fun i hi => h i (by omega), h _ (by omega), h (2 * j + 9) (by omega)]

theorem digit_congr (h : ∀ i < 23, b i = b' i) (d : Vec 6 Fq) (m : ℕ → Vec 6 Fq) (f : ℕ → ℕ → Prop) {j : ℕ}
    (hj : j < 7) : digit d b m f j = digit d b' m f j := by
  unfold digit
  rw [h _ (by omega), h (2 * j + 9) (by omega)]

theorem rounding_congr (d u r4 : Vec 6 Fq) {ub ub' : ℕ → Vec 6 Fq} (hu : ∀ i < 4, ub i = ub' i)
    (hb : ∀ i < 23, b i = b' i) : rounding d u r4 ub b = rounding d u r4 ub' b' := by
  unfold rounding
  simp (disch := omega) only [digit_congr hb]
  rw [hu 0 (by omega), hu 1 (by omega), hu 2 (by omega), hu 3 (by omega), hb 0 (by omega), hb 1 (by omega),
    hb 2 (by omega), hb 3 (by omega), hb 8 (by omega), pairs_congr 7 hb]

theorem tail_congr (xi lam : Vec 5 Fq) (x u r4 r23 : Vec 6 Fq) {ub ub' b b' : ℕ → Vec 6 Fq}
    (hu : ∀ i < 4, ub i = ub' i) (hb : ∀ i < 23, b i = b' i) :
    tail xi lam x u r4 r23 ub b = tail xi lam x u r4 r23 ub' b' := by
  unfold tail
  simp only [rounding_congr _ u r4 hu hb]

end Gyre.Async.Circuit.Prep
