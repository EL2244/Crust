import Graupel.Proof.Top.LivePlan
import Graupel.Proof.Top.LiveSumsNum
open Graupel.Live.Sums Graupel.Lock Graupel.Proof
/-! # Graupel: the sums of honest shares decode to the values in the clear -/
noncomputable section
namespace Graupel.Live
open Classical Finset Function Common Graupel.Live.Sums
open Graupel.Proof.Up (modulus)
open Graupel.Proof.Two.Up.Sums (Fit)
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {s : Scene E}

/-- The pads of all signers add up to 0. -/
theorem pads_cancel (h : s.Formed F T N) (m : Masked) (x : Context) : ∑ j ∈ s.S, padValue F (s.p j) s.S m x = 0 := by
  obtain ⟨a, K, e⟩ := h.secrets
  let f (i j : Party) : m.Pad := if i < j then F.prf (K (i, j)) (.pad i j m x) else 0
  have form (j : Party) (hj : j ∈ s.S) : padValue F (s.p j) s.S m x = ∑ i ∈ s.S, (f j i - f i j) := by
    rw [e j hj]
    refine ((sum_subset (subset_univ s.S) fun i _ hi => by simp [hi]).symm.trans (sum_congr rfl fun i hi => ?_))
    rcases lt_trichotomy j i with l | rfl | l
    · simp only [f, dealt, l, l.ne', l.not_gt, hi, mem_erase, ne_eq, not_false_iff, and_self, if_true, if_false, sub_zero]
      rw [min_eq_left l.le, max_eq_right l.le]
    · simp [dealt]
    · simp only [f, dealt, l, l.ne, l.not_gt, hi, mem_erase, ne_eq, not_false_iff, and_self, if_true, if_false, zero_sub]
      rw [min_eq_right l.le, max_eq_left l.le]
  rw [sum_congr rfl form]
  simp only [sum_sub_distrib]
  rw [sum_comm, sub_self]

/-! ## The shares of each phase add up to its plaintext -/
/-- A bound on the norm of the errors bounds each error. -/
theorem Sums.fit_at {G : Two.Sign.Engine} {S : Two.Up.Setup G} {P : Finset Party} {k : SmudgeStep} {n : ℕ}
    {v : Party → Fin n → ZQ} {r : Fin n → ℝ} (h : Fit S P k v r) (most : S.n ≤ 128) (hk : k ≠ .reshare) (i : Fin n) :
    ∃ e : ℝ, |modulus k * e| ≤ 1 / 4 ∧ EqModOne (∑ j ∈ P, v j i) (r i + e) := by
  obtain ⟨e, he, a⟩ := h
  refine ⟨e i, abs_le.2 (abs_le_of_sq_le_sq' (((single_le_sum (fun i _ => sq_nonneg _) (mem_univ i)).trans he).trans ?_)
    (by norm_num)), a i⟩
  have small (a : ℝ) (ha : a ≤ -9) : ((2 : ℝ) ^ a) ^ 2 ≤ (1 / 512) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((Real.rpow_le_rpow_of_exponent_le one_le_two ha).trans_eq (by norm_num)) 2
  have places : (lockPlaces S.n : ℝ) ≤ 16384 := by exact_mod_cast Up.Sums.places_mono most
  cases k
  case reshare => exact absurd rfl hk
  case lock =>
    exact (mul_le_mul places (small _ (by norm_num)) (sq_nonneg _) (by norm_num)).trans (by norm_num)
  all_goals exact (small _ (by norm_num)).trans (by norm_num)
variable (h : s.Formed F T N) (k : s.Sound T N C)
include h k
/-- For v, for each place of the lock and for each coefficient of z, the signers' shares add up to the plaintext plus a
small error, modulo 1. The plaintext of the lock is 0 when v' is right and the test accepts. -/
theorem Sums.phases_fit :
    (∃ e : ℝ, |(2 ^ 8 * P4 : ℕ) * e| ≤ 1 / 4 ∧
      EqModOne (∑ j ∈ s.S, coefficients (phaseShare (s.p j) s.S s.ctv) 0) (s.value.val / P4 + e)) ∧
    (s.v' = s.value → s.Accepted → ∀ π : LockPlace, π.val < lockPlaces #s.S → ∃ e : ℝ, |(2 ^ 11 : ℕ) * e| ≤ 1 / 4 ∧
      EqModOne (∑ j ∈ s.S, lockValues (s.p j) s.S s.B s.ct π) (0 + e)) ∧
    ∀ i : Fin (5 * 256), ∃ e : ℝ, |(2 ^ 8 * q : ℕ) * e| ≤ 1 / 4 ∧
      EqModOne (∑ j ∈ s.S, coefficients (phaseShare (s.p j) s.S s.ctz) (i.castLE (by decide))) ((scale s.c s.κ.s.1 i : ℤ) / q + e) := by
  obtain ⟨a, K, e⟩ := h.secrets
  have takes : (setup E T N C).Takes s.S := ⟨h.inside, h.many⟩
  have fits : (setup E T N C).Fits := Two.Actual.fits _ _ _ E.host T N C (h.many.trans takes.card_le) k.most k.few
  obtain ⟨one, two⟩ := Two.Up.Sums.fitted _ _ s.κ.below a s.S fits k.exact takes
  obtain ⟨value, lock⟩ := (one s.α s.a.position k.passes).2 s.c k.good 0
  have own : (setup E T N C).ctL 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position s.c = s.ctv :=
    congrFun (congrFun (congrFun (congrFun (k.alike.value 0) _) _) _) _
  rw [own] at value lock
  have share (ct : Ciphertext) (j : Party) (hj : j ∈ s.S) : phaseShare (s.p j) s.S ct = Two.Up.Setup.phaseShare
      (setup E T N C) s.S (Two.Up.Setup.share _ (Two.Up.Setup.whole _ s.κ.below) a) ct j := by rw [e j hj]; rfl
  refine ⟨?_, fun right acc π inside => ?_, fun i => ?_⟩
  · rw [sum_congr rfl fun j hj => by rw [share _ j hj]]
    exact fit_at value k.most nofun 0
  · obtain ⟨y, hy, aim⟩ := fit_at (lock s.B s.v') k.most nofun ⟨π, inside⟩
    have zero : Up.Sums.plainLock s.κ.below (Up.Sums.armed s.κ.below s.α s.a.position s.c) s.B s.v'
        (⟨π, inside⟩ : Fin (lockPlaces #s.S)) = 0 := by
      generalize ho : Up.Sums.armed s.κ.below s.α s.a.position s.c = o
      have l : o.v = s.v' := ho ▸ right.symm
      have ok : o.accepts (rangeOf o.v) := ho ▸ acc
      simp [Up.Sums.plainLock, Lock.mask, Picked.delta, Picked.rejected, ← l, ok]
    rw [zero] at aim
    refine ⟨y, hy, Eq.mpr (congrArg (EqModOne · _) (sum_congr rfl fun j hj => ?_)) aim⟩
    have place : Fin.ofNat (64 * 256) π.val = π := Fin.ofNat_val_eq_self π
    have products : Two.Up.Setup.switched (setup E T N C) 0 s.κ.below.table
        ((setup E T N C).ctD s.ctv s.v')
        ((setup E T N C).ctB 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v')) = s.ct := by
      rw [show (setup E T N C).ctB 0 s.κ.below.table ((setup E T N C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v') = _ from
        congrFun (congrFun (congrFun (congrFun (k.alike.reject 0) s.κ.table) s.block) _) _]
      exact funext fun m => congrFun (congrFun (congrFun (k.alike.switch 0) s.κ.table) m) _
    simp only [lockValues, Two.Up.Setup.ofLock, share _ j hj, place, products]
    rfl
  · rw [sum_congr rfl fun j hj => by rw [share _ j hj]]
    exact fit_at (two s.c k.good) k.most nofun i
omit h k

/-! ## Decoding -/
theorem Sums.whole (a n : ℕ) (v : ℤ) (h : n ≠ 0) : ((a * n : ℕ) : ℝ) * (v / n) = (a * v : ℤ) := by
  push_cast; field_simp

/-- The coordinator's v' is the value in the clear. -/
theorem value_decodes (h : s.Formed F T N) (k : s.Sound T N C) (quiet : s.Quiet F) :
    Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8) = s.value := by
  obtain ⟨e, small, aim⟩ := (phases_fit h k).1
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .flood (2 ^ 8 * P4) _
    (fun j => s.coins F j .valueNoise s.view (F.hash (.ciphertext s.ctv)) 0) (R := (2 ^ 8 : ℕ) * (s.value.val : ℤ)) (B := 2 ^ 7) aim
    (Sums.whole _ _ _ (by decide)) small (quiet.1.trans_eq (by norm_num))
  have all : ∑ j ∈ s.S, s.valueShare F j = _ := (sum_add_distrib.trans (by rw [pads_cancel h, add_zero])).trans sum
  exact Fin.ext (mod_of (rounds (h := 2 ^ 7) rfl all (by clear * - near; push_cast; linarith [abs_lt.1 near])
    (by clear * - near; push_cast; linarith [abs_lt.1 near])) s.value.2)
/-- On an accepted attempt with the right v', the lock opens. -/
theorem lock_decodes (h : s.Formed F T N) (k : s.Sound T N C) (quiet : s.Quiet F) (right : s.v' = s.value) (acc : s.Accepted) :
    ∀ j ∈ s.S, decodeString s.S j (∑ i ∈ s.S, s.lockShare F i) = s.unlock F j := fun j hj => by
  refine decode_encode hj (s.unlock F) fun π inside => ?_
  obtain ⟨e, small, aim⟩ := (phases_fit h k).2.1 right acc π inside
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .lock (2 ^ 11) _
    (fun i => s.coins F i .lockNoise s.view' (s.lockHash F) π) (R := 0) (B := 2 ^ (10 - symbolBits #s.S)) aim
    (by simp) small ((quiet.2.1 π inside).trans_eq (by push_cast; rfl))
  refine ⟨D, near, ?_⟩
  have pads := congrFun (pads_cancel h .lock ⟨s.view', s.a, s.lockHash F⟩) π
  rw [Finset.sum_apply] at pads ⊢
  simp only [Scene.lockShare, if_pos inside, sum_add_distrib]
  rw [pads, sum, zero_add, Nat.cast_sum]
  exact add_zero _
/-- The shares of z add up to y1 + c s1. -/
theorem response_decodes (h : s.Formed F T N) (k : s.Sound T N C) (quiet : s.Quiet F) :
    (fun i => (((((∑ j ∈ s.S, s.responseShare F j) i).val + 2 ^ 7) / 2 ^ 8 : ℕ) : Fq)) =
      ∑ j ∈ s.S, (s.kept j).y + scale s.c (modq s.κ.s.1) := by
  funext i
  obtain ⟨e, small, aim⟩ := (phases_fit h k).2.2 i
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .flood (2 ^ 8 * q) _
    (fun j => s.coins F j .responseNoise s.view' (F.hash (.ciphertext s.ctz)) i) (R := (2 ^ 8 : ℕ) * scale s.c s.κ.s.1 i)
    (B := 2 ^ 7) aim (Sums.whole _ _ _ (by decide)) small ((quiet.2.2 i).trans_eq (by norm_num))
  have pads := congrFun (pads_cancel h .response ⟨s.view', s.a, F.hash (.ciphertext s.ctz)⟩) i
  have all : (∑ j ∈ s.S, s.responseShare F j) i =
      ((2 ^ 8 : ℕ) * (∑ j ∈ s.S, (((s.kept j).y i).val : ℤ) + scale s.c s.κ.s.1 i) + D : ℤ) := by
    rw [Finset.sum_apply] at pads ⊢
    simp only [Scene.responseShare, sum_add_distrib]
    rw [pads, sum]
    push_cast
    rw [← mul_sum, Pi.zero_apply]; ring
  have := (ZMod.intCast_eq_intCast_iff _ _ q).2 (rounds (h := 2 ^ 7) rfl all (by push_cast; linarith [abs_lt.1 near])
    (by push_cast; linarith [abs_lt.1 near]))
  rw [Int.cast_natCast] at this
  rw [this, ← modq_scale]
  simp [modq]
end Graupel.Live
