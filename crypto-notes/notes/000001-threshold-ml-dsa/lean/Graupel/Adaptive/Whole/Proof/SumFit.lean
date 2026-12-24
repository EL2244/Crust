import Graupel.Adaptive.Whole.Proof.SumBox
import Graupel.Adaptive.Witness.Shares
import Graupel.Proof.Release.Nearest
/-! # Graupel under adaptive corruption: the sums of an attempt meet the caps -/
noncomputable section
set_option exponentiation.threshold 1000
namespace Graupel.Falls.Sums
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
open Graupel.Proof.Up.Sums (armed)
variable {Y : Type} {n : ℕ} {key : RQ} {k : Kind}

theorem good_of {y : Family k} {t r ε δ : Fin k.n → ℝ} (hn : n ≤ #y.S) {val : Fin k.n → ZQ}
    (hx : ∀ i, ∃ x : Opening, (x.d, x.m, x.S, x.t) = (k.noise, k.m, y.S, t i) ∧ (∀ j v, x.part j v = y.part j v i) ∧ x.phase key = val i)
    (he : ∀ i, EqModOne (val i) (r i + ε i)) (ht : ∀ i, t i = k.m * r i + δ i) (sum : ∑ i, (δ i - k.m * ε i) ^ 2 ≤ k.room) :
    Good n key k y t := by
  choose x a b c using hx
  simp only [Prod.mk.injEq] at a
  refine ⟨hn, x, fun i => ⟨(a i).1, (a i).2.1, (a i).2.2.1, (a i).2.2.2, b i⟩, le_trans (sum_le_sum fun i _ => ?_) sum⟩
  obtain ⟨z, hz⟩ := (Up.aims_val (val i)).differ (he i)
  rw [sq_le_sq, Opening.error, abs_abs, c, (a i).2.1, (a i).2.2.2, q6, hz]
  refine (Adaptive.nearest _ _ (-z)).trans_eq (congrArg _ ?_)
  rw [ht]; push_cast; ring
theorem of_reads {ι : Type} {S : Finset Party} {ct : ι → Ciphertext} {v : (ι → RQ) → ZQ} (h : Reads S ct v) (T : Table) (ok) (d m t) :
    ∃ x : Opening, (x.d, x.m, x.S, x.t) = (d, m, S, t) ∧ (∀ j s, x.part j s = v fun g => phaseShare (holding T j s) S (ct g)) ∧
      x.phase (ringElement ok) = v fun g => phase ok (ct g) :=
  (h d m t).imp fun _ a => ⟨a.1, fun j s => (a.2.1 (holding T j s)).symm, (a.2.2 ok).symm⟩

variable (E : Evaluator) (κ : Up.Keys engine)
/-- The plaintexts: the scaled nonce, 2^8 v, 2^8 c s₁, and 2^11 times the lock's mask, rounded down to the grid. -/
def nonceOf (α : Streams) (a : Attempt) : RealPair := scaledNonce (engine.nonce (engine.generate (engine.key κ.x) α) a.position)
def pickOf (h : Kept Y) := armed κ h.α (Attempt.position h.x.τ.2) h.c
def valueOf (h : Kept Y) (_ : Fin 1) : ℝ := (2 ^ 8 * (pickOf κ h).v.val : ℕ)
def responseOf (h : Kept Y) (i : Fin (5 * 256)) : ℝ := (2 ^ 8 * scale h.c κ.k.s.1 i : ℤ)
def lockMask (h : Kept Y) (l' : Fin P4) (B : Fin 5 → LockMatrix) : LockPlace → ℝ :=
  Lock.mask B κ.k.D ((pickOf κ h).delta l') ((pickOf κ h).rejected l')
def lockOf (h : Kept Y) (l' : Fin P4) (B : Fin 5 → LockMatrix) (π : LockPlace) : ℝ := if π.val < lockPlaces #h.x.S then
  2 ^ 11 * ⌊((2 ^ 400 : ℕ) : ℝ) * P * lockMask κ h l' B π⌋ / ((2 ^ 400 : ℕ) * P) else 0
variable (n) in
/-- What an attempt keeps has enough signers, a block that passes and a good challenge. -/
def Kept.Ok (T : Table) (h : Kept Y) : Prop := n ≤ #h.x.S ∧ E.passes (E.eval T h.α) ∧ GoodChallenge h.c
variable {E κ} (n1 : 1 ≤ n) (n2 : n ≤ 128) (ex : (setup E n 128 ∅).Exact κ)
include n1 n2
theorem fits : (setup E n 128 ∅).Fits := Two.Actual.fits _ _ _ E.host n 128 ∅ n2 le_rfl n1
omit n1 n2 in
theorem takes {S : Finset Party} (h : n ≤ #S) : (setup E n 128 ∅).Takes S := ⟨fun j _ => j.2, h⟩
include ex
theorem good_nonce {x : Moment} {α} (hn : n ≤ #x.S) (ok : E.passes (E.eval (.above κ.table) α)) :
    Good n (ringElement κ.x') .wide (x.wide E (.above κ.table) (E.eval (.above κ.table) α)) (nonceOf κ α x.τ.2).1 ∧
    Good n (ringElement κ.x') .narrow (x.narrow E (.above κ.table) (E.eval (.above κ.table) α)) (nonceOf κ α x.τ.2).2 := by
  obtain ⟨e, he, a⟩ := ((Two.Up.Sums.fitted _ _ κ 0 x.S (fits n1 n2) ex (takes hn)).1 α (Attempt.position x.τ.2) ok).1
  have ph := (fits (E := E) n1 n2).phase (takes hn) κ 0
  have s : ∑ j ∈ x.S, (setup E n 128 ∅).ofX x.S ((setup E n 128 ∅).share ((setup E n 128 ∅).whole κ) 0)
      (E.eval (.above κ.table) α) (Attempt.position x.τ.2) j =
      readNonce (Attempt.position x.τ.2) fun g => phase κ.x' (E.ctNonce (E.eval (.above κ.table) α) g) := by
    unfold Two.Up.Setup.ofX; rw [← map_sum]; exact congrArg _ (funext fun g => (Finset.sum_apply ..).trans (ph _))
  simp only [← Finset.sum_apply] at a
  erw [s] at a
  rw [Fin.sum_univ_add] at he
  have q0 : (q : ℝ) ≠ 0 := by norm_num [q]
  have p1 := sum_nonneg (s := univ) fun (i : Fin (5 * 256)) _ => sq_nonneg ((Up.modulus .nonce : ℝ) * e (i.castAdd (6 * 256)))
  have p2 := sum_nonneg (s := univ) fun (i : Fin (6 * 256)) _ => sq_nonneg ((Up.modulus .nonce : ℝ) * e (i.natAdd (5 * 256)))
  refine ⟨good_of (δ := 0) hn (fun i => of_reads ((four_values x.S).1 _ _ (i.castAdd _)) _ κ.x' ..) (fun i => a _) (fun i => ?_) ?_,
    good_of (δ := 0) hn (fun i => of_reads ((four_values x.S).1 _ _ (i.natAdd _)) _ κ.x' ..) (fun i => a _) (fun i => ?_) ?_⟩
  · simp only [Up.Sums.plainX, Fin.append_left, Kind.m, Pi.zero_apply, add_zero, mul_div_cancel₀ _ q0]; rfl
  · simp only [Pi.zero_apply, zero_sub, neg_sq]; exact (le_add_of_nonneg_right p2).trans he
  · simp only [Up.Sums.plainX, Fin.append_right, Kind.m, Pi.zero_apply, add_zero, mul_div_cancel₀ _ q0]; rfl
  · simp only [Pi.zero_apply, zero_sub, neg_sq]; exact (le_add_of_nonneg_left p1).trans he
variable {h : Kept Y} (ok : h.Ok n E (.above κ.table))
include ok
theorem good_value (j x) : Good n (ringElement κ.x') .value (h.value E (.above κ.table) j x) (valueOf κ h) := by
  obtain ⟨e, he, a⟩ := (((Two.Up.Sums.fitted _ _ κ 0 h.x.S (fits n1 n2) ex (takes ok.1)).1 h.α (Attempt.position h.x.τ.2)
    ok.2.1).2 h.c ok.2.2 j).1
  have ph := (fits (E := E) n1 n2).phase (takes ok.1) κ 0
  simp only [Two.Up.Setup.ofL] at a
  simp only [← Finset.sum_apply, ← map_sum, ph] at a
  refine good_of (δ := 0) ok.1 (fun i => of_reads ((four_values h.x.S).2.1 _ 0) _ κ.x' ..) a (fun i => ?_) ?_
  · have p : ((P4 : ℕ) : ℝ) ≠ 0 := NeZero.ne _
    rw [valueOf, Kind.m, Pi.zero_apply, add_zero, pickOf, Nat.cast_mul, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ p]
  · simp only [Pi.zero_apply, zero_sub, neg_sq]; exact he
theorem good_response (x) : Good n (ringElement κ.x') .response (h.response (.above κ.table) x) (responseOf κ h) := by
  obtain ⟨e, he, a⟩ := (Two.Up.Sums.fitted _ _ κ 0 h.x.S (fits n1 n2) ex (takes ok.1)).2 h.c ok.2.2
  have ph := (fits (E := E) n1 n2).phase (takes ok.1) κ 0
  simp only [Two.Up.Setup.ofZ] at a
  simp only [← Finset.sum_apply, ← map_sum, ph] at a
  have q0 : (q : ℝ) ≠ 0 := by norm_num [q]
  refine good_of (δ := 0) ok.1 (fun i => of_reads ((four_values h.x.S).2.1 _ _) _ κ.x' ..) a (fun i => ?_) ?_
  · simp only [responseOf, Kind.m, Pi.zero_apply, add_zero, Up.Sums.plainZ]; push_cast; field_simp
  · simp only [Pi.zero_apply, zero_sub, neg_sq]; exact he
theorem good_lock (j l' B x) : Good n (ringElement κ.x') .lock (h.lock E (.above κ.table) j l' B x) (lockOf κ h l' B) := by
  obtain ⟨e, he, a⟩ := (((Two.Up.Sums.fitted _ _ κ 0 h.x.S (fits n1 n2) ex (takes ok.1)).1 h.α (Attempt.position h.x.τ.2)
    ok.2.1).2 h.c ok.2.2 j).2 B l'
  have ph := (fits (E := E) n1 n2).phase (takes ok.1) κ 0
  let ct (g : Fin 5) := E.switch j (.above κ.table) g
    (E.lockInput j (.above κ.table) (E.eval (.above κ.table) h.α) (Attempt.position h.x.τ.2) h.c l' g)
  have few : lockPlaces #h.x.S ≤ 64 * 256 := (Up.Sums.places_mono (takes ok.1 (E := E)).card_le).trans (show lockPlaces 128 ≤ _ by decide)
  let G : ℝ := ((2 ^ 400 : ℕ) : ℝ) * P
  have G0 : (2 : ℝ) ^ 409 ≤ G := by simp only [G, P]; norm_num
  refine good_of (val := fun π => if π.val < lockPlaces #h.x.S then lockMap B π fun g => phase κ.x' (ct g) else 0)
    (r := fun π => if π.val < lockPlaces #h.x.S then lockMask κ h l' B π else 0)
    (ε := fun π => if c : π.val < lockPlaces #h.x.S then e ⟨π, c⟩ else 0)
    (δ := fun π => if π.val < lockPlaces #h.x.S then -(2 ^ 11 * Int.fract (G * lockMask κ h l' B π) / G) else 0)
    ok.1 (fun π => ?_) (fun π => ?_) (fun π => ?_) ?_
  · by_cases c : π.val < lockPlaces #h.x.S
    · obtain ⟨y, a1, a2, a3⟩ := of_reads ((four_values h.x.S).2.2 B ct π).1 (.above κ.table) κ.x' Kind.lock.noise Kind.lock.m
        (lockOf κ h l' B π)
      exact ⟨y, a1, fun j s => (a2 j s).trans (((four_values h.x.S).2.2 B ct π).2 _ ▸ (if_pos c).symm), a3.trans (if_pos c).symm⟩
    · exact ⟨⟨_, _, _, 0, 0, _, 0⟩, rfl, fun j s => ((zero_add _).trans (ite_self _)).trans (if_neg c).symm, by simp [Opening.phase, c]⟩
  · by_cases c : π.val < lockPlaces #h.x.S
    · have b := a ⟨π, c⟩
      simp only [Two.Up.Setup.ofLock, sum_add_distrib] at b
      rw [sum_comm] at b
      simp only [← mul_sum, Two.Up.Setup.laneSum_sum, ph, Up.Sums.plainLock, Fin.ofNat_val_eq_self] at b
      simp only [if_pos c, dif_pos c]
      exact b
    · simp [c, EqModOne]
  · simp only [lockOf, Kind.m]
    split_ifs
    · have : G ≠ 0 := by positivity
      rw [Int.fract]; simp only [G] at this ⊢; push_cast at this ⊢; field_simp; ring
    · simp
  · have one (π : LockPlace) : ((if π.val < lockPlaces #h.x.S then -(2 ^ 11 * Int.fract (G * lockMask κ h l' B π) / G) else 0) -
        Kind.lock.m * if c : π.val < lockPlaces #h.x.S then e ⟨π, c⟩ else 0) ^ 2 ≤ 1.000001 *
        (if c : π.val < lockPlaces #h.x.S then ((Up.modulus .lock : ℝ) * e ⟨π, c⟩) ^ 2 else 0) + 1 / 2 ^ 700 := by
      split_ifs with c
      · have f0 := Int.fract_nonneg (G * lockMask κ h l' B π)
        have f1 : 2 ^ 11 * Int.fract (G * lockMask κ h l' B π) / G ≤ 1 / 2 ^ 398 := by
          rw [div_le_div_iff₀ (by linarith [show (0 : ℝ) < 2 ^ 409 by positivity]) (by positivity)]
          nlinarith [Int.fract_lt_one (G * lockMask κ h l' B π)]
        have f2 : 0 ≤ 2 ^ 11 * Int.fract (G * lockMask κ h l' B π) / G := by positivity
        show (_ - (Up.modulus .lock : ℝ) * _) ^ 2 ≤ _
        generalize 2 ^ 11 * Int.fract (G * lockMask κ h l' B π) / G = d at *
        generalize (Up.modulus .lock : ℝ) * e ⟨π, c⟩ = b
        have : d ^ 2 ≤ (1 / 2 ^ 398) ^ 2 := pow_le_pow_left₀ f2 f1 2
        nlinarith [sq_nonneg (b / 1000 - 1000 * d)]
      · simp
    refine (sum_le_sum fun π _ => one π).trans ?_
    rw [sum_add_distrib, ← mul_sum, Fin.sum_univ_eq_sum_range fun i =>
      if c : i < lockPlaces #h.x.S then ((Up.modulus .lock : ℝ) * e ⟨i, c⟩) ^ 2 else 0,
      ← sum_subset (range_subset_range.2 few) fun i _ c => dif_neg (mt mem_range.2 c), ← Fin.sum_univ_eq_sum_range]
    simp only [Fin.is_lt, dif_pos, Fin.eta, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have low : (1 / 2 ^ 44 : ℝ) ≤ 2 ^ (-43.63 : ℝ) := by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
    have low' := pow_le_pow_left₀ (by positivity) low 2
    have he' : _ ≤ SmudgeStep.lock.cap 128 := he
    simp only [Kind.room, SmudgeStep.cap, lockPlaces] at he' ⊢
    norm_num at he' low' ⊢
    linarith
end Graupel.Falls.Sums
