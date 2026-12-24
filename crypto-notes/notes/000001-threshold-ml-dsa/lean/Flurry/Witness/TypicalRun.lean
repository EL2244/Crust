import Flurry.Witness.TypicalClaims
import Flurry.Witness.FullRows
import ShortLived.Proof.PackedRound
/-! # The typical session on packed vectors -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Finset ShortLived.Packed Fips204.Twin
variable {β : Type}

def mixN (n : ℕ) : ℕ := now (Nat.mul (Nat.succ n) 210306068529402873165736369884012333109) fun x =>
  now (Nat.add (Nat.mod (Nat.pow x 3) 340282366920938463463374607431768211297) n) fun y =>
  Nat.mod (Nat.pow y 3) 340282366920938463463374607431768211297
theorem mixN_eq (n : ℕ) : mixN n = mix n := by
  rw [mixN, now_eq, now_eq, mix, show 2 ^ 128 - 159 = 340282366920938463463374607431768211297 by norm_num]; rfl
def above (l : List ℕ) (x : ℕ) : ℕ := l.rec 0 fun c _ r => cond (Nat.blt x c) (Nat.succ r) 0
theorem above_eq (l : List ℕ) (h : l.Pairwise (· ≥ ·)) (x : ℕ) : above l x = (l.filter fun c => decide (x < c)).length := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have e : above (c :: l) x = cond (Nat.blt x c) (above l x + 1) 0 := rfl
    rw [e, Bool.cond_eq_ite, ih h.of_cons]
    by_cases hc : x < c
    · simp [hc, Nat.blt_eq]
    · have : l.filter (fun c => decide (x < c)) = [] :=
        List.filter_eq_nil_iff.2 fun d hd => by have := (List.pairwise_cons.1 h).1 d hd; simp; omega
      simp [hc, Nat.blt_eq, this]
theorem size_eq (x : ℕ) : ShortLived.Draw.size x = above ShortLived.Draw.thresholds x := by
  have s : ShortLived.Draw.thresholds.Pairwise (· ≥ ·) := List.isChain_iff_pairwise.1 (by decide +kernel)
  have e : ShortLived.Draw.thresholds = (List.range 143).map (ShortLived.Draw.thresholds.getD · 0) := by decide +kernel
  rw [above_eq _ s, ShortLived.Draw.size]
  conv_rhs => rw [e, List.filter_map, List.length_map]
  rfl
/-- The base draw modulo q. -/
def baseN (u : ℕ) : ℕ := now u fun u => now (above ShortLived.Draw.thresholds (Nat.div u 2)) fun s =>
  cond (Nat.beq (Nat.mod u 2) 1) (Nat.mul 8380416 s) s
theorem baseN_eq (u : ℕ) : (baseN u : Fq) = ShortLived.Draw.signed u := by
  rw [baseN, now_eq, now_eq, ShortLived.Draw.signed, size_eq, Bool.cond_eq_ite]
  simp only [Nat.beq_eq, show Nat.mod u 2 = u % 2 from rfl, show Nat.div u 2 = u / 2 from rfl, Nat.mul_eq]
  split_ifs
  · have : ((8380416 : ℕ) : Fq) = -1 := minus hq.1
    rw [Nat.cast_mul, this]; simp
  · simp
def coeffN (ws : List ℕ) (n : ℕ) : ℕ :=
  ws.zipIdx.foldl (fun v w => Nat.add v (Nat.mul w.1 (baseN (mixN (Nat.add (Nat.mul 8 n) w.2))))) 0
theorem coeffN_eq (ws : List ℕ) (n : ℕ) : (coeffN ws n : Fq) = coeff ws n := by
  rw [coeffN, coeff]
  suffices ∀ (l : List (ℕ × ℕ)) (a : ℕ) (b : ℤ), (a : Fq) = b →
      (l.foldl (fun v w => Nat.add v (Nat.mul w.1 (baseN (mixN (Nat.add (Nat.mul 8 n) w.2))))) a : ℕ) =
      ((l.foldl (fun v w => v + w.1 * ShortLived.Draw.signed (mix (8 * n + w.2))) b : ℤ) : Fq) from this _ 0 0 (by simp)
  intro l
  induction l with
  | nil => intro a b h; rwa [List.foldl_nil, List.foldl_nil]
  | cons w l ih =>
    intro a b h
    rw [List.foldl_cons, List.foldl_cons]
    exact ih _ _ (by simp only [Nat.add_eq, Nat.mul_eq]; push_cast; rw [h, baseN_eq, mixN_eq])
def rowsOf (ws : List ℕ) (s r : ℕ) : ℕ := now (s + 256 * r) fun s => poly q fun x => coeffN ws (Nat.add s x)
theorem is_rows {n : ℕ} (ws : List ℕ) (s : ℕ) : Is q n (rowsOf ws s) (modq fun i => coeff ws (s + i)) := fun r => by
  rw [rowsOf, now_eq]
  refine has_poly hq fun k => ?_
  rw [coeffN_eq, row, modq, finProdFinEquiv_apply_val]
  congr 2; simp only [Nat.add_eq]; omega
def matrixN (n : ℕ) : ℕ := now (10 ^ 6 + 256 * n) fun s => poly q fun x => mixN (Nat.add s x)
theorem is_matrix : IsM matrixN draws.a.2 := fun r c => by
  rw [matrixN, now_eq]; exact has_poly hq fun k => by rw [mixN_eq]; rfl
def ballN : ℕ := poly q fun k => (sampleInBall calmOut (Fin.ofNat 256 k) + q).toNat
theorem has_ball : Has q ballN fun k => sampleInBall calmOut k := has_poly hq fun k => by
  have : 0 ≤ sampleInBall calmOut k + q := by rcases sampleInBall_trit calmOut k with h | h | h <;> rw [h] <;> decide
  rw [Fin.ofNat_val_eq_self, ← Int.cast_natCast, Int.toNat_of_nonneg this]; simp [q_zero]
def turnN (m g : ℕ) (f : ℕ → ℕ) (r : ℕ) : ℕ := fold m (mono m g * f r)
def imageN (A f g : ℕ → ℕ) (r : ℕ) : ℕ := add q (app A f r) (g r)
theorem is_image {A f g M} {x : Pair} (hA : IsM A M) (h : Is q 5 f (modq x.1)) (h' : Is q 6 g (modq x.2)) :
    Is q 6 (imageN A f g) (image M x) := Is.add hq (hA.app h) h'
/-- Computes the session, and hands on the counts of large values in the response and the gap, and the count of hints. -/
def prog (k : ℕ → ℕ → ℕ → ℕ → β) : β :=
  tab 30 matrixN fun A =>
  tab 5 (rowsOf [1, 7] 0) fun x0 => tab 5 (rowsOf [1, 7] 4096) fun x1 => tab 5 (rowsOf [1, 7] 8192) fun x2 =>
  tab 6 (fun r => add q (add q (turnN q 5 (imageN A x0 (rowsOf [1, 3] 1280)) r) (turnN q 300 (imageN A x1 (rowsOf [1, 3] 5376)) r))
    (turnN q 411 (imageN A x2 (rowsOf [1, 3] 9472)) r)) fun t =>
  tab 5 (rowsOf [1, 7, 49, 346, 2446] 12288) fun y0 => tab 5 (rowsOf [1, 7, 49, 346, 2446] 20480) fun y2 =>
  tab 6 (fun r => one q (decN 11) (add (2 ^ 11)
    (turnN (2 ^ 11) 77 (fun r => one (2 ^ 11) (encN 11) (imageN A y0 (rowsOf [1, 7, 49, 346, 449] 13568) r)) r)
    (turnN (2 ^ 11) 509 (fun r => one (2 ^ 11) (encN 11) (imageN A y2 (rowsOf [1, 7, 49, 346, 449] 21760) r)) r))) fun W =>
  now (pickN 50205 A W) fun κ => now ballN fun c =>
  tab 6 (fun r => add q (W r) (turnN q κ (fun r => A (5 * r)) r)) fun V =>
  tab 5 (fun r => add q (add q (add q (turnN q 77 y0 r) (turnN q 509 y2 r))
    (fold q (c * add q (add q (turnN q 5 x0 r) (turnN q 300 x1 r)) (turnN q 411 x2 r))))
    (turnN q κ (fun r => poly q fun x => cond (Nat.beq (Nat.add r x) 0) 1 0) r)) fun z =>
  tab 6 (fun r => sub q (app A z r) (fold q (c * one q upN (t r)))) fun w =>
  k (farN 5 524092 z) (farN 6 261888 fun r => sub q (V r) (w r)) (hintsN w V) (farN 5 100000 z)
end Flurry.Wit.Full
