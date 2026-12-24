import Graupel.Proof.Top.LiveLast
import Graupel.Witness.Builds.Num
open Graupel.Live.Sums Graupel.Lock Graupel.Proof
/-! # Graupel: what the two signers send in step W3, and what the sum shows -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Graupel.Control Graupel.Live
variable {E : Evaluator} {F : Primitives E} {s : Scene E} {g : (z : Oracle) → z.Ans}

/-- The products of party i. -/
def own (s : Scene E) (i : Party) (j : Fin 5) : Ciphertext :=
  E.switch i s.κ.table j (E.lockInput i s.κ.table s.block s.a.position s.c s.v' j)
variable (F) in
/-- LockHash at party i. -/
def named (s : Scene E) (i : Party) : Digest := F.hash (.lock
  (F.hash (.ciphertext (E.valueAt i s.κ.table s.block s.a.position s.c))) fun j => F.hash (.half (own s i j).2))
theorem own_zero (h : Apart E) : own s 0 = s.ct := funext fun j => by
  delta own Evaluator.lockInput Scene.ct Scene.ctv
  rw [h.zero, h.value, h.reject]
theorem own_one (h : Apart E) (j) : own s 1 j = s.ct j + if j = 4 then (0, 1) else 0 := by
  delta own Evaluator.lockInput Scene.ct Scene.ctv
  rw [h.one, h.value, h.reject]
theorem named_same (h : Apart E) (ignores : Ignores F) : named F s 1 = named F s 0 := by
  unfold named
  rw [h.value, h.value]
  exact congrArg (fun l => F.hash (.lock _ l)) (funext fun j => ignores ..)
variable (F) in
/-- LockHash changes when 1 is added to the fifth half. -/
def Tells : Prop := ∀ h (c : Fin 5 → RQ), F.hash (.lock h fun j => F.hash (.half (c j))) ≠
  F.hash (.lock h fun j => F.hash (.half (c j + if j = 4 then 1 else 0)))
theorem named_ne (h : Apart E) (tells : Tells F) : named F s 0 ≠ named F s 1 := by
  have := tells (F.hash (.ciphertext s.ctv)) fun j => (s.ct j).2
  unfold named
  rw [own_zero h, h.value, h.value]
  simp only [own_one h, Prod.snd_add, apply_ite Prod.snd, Prod.snd_zero]
  exact this
variable (F) in
/-- The lock of party i before its pad. -/
def bare (s : Scene E) (i : Party) (π : LockPlace) : ZMod (2 ^ 11) :=
  smudge E .lock (2 ^ 11) (lockValues (s.p i) s.S s.B (own s i) π) (s.coins F i .lockNoise s.view' (named F s i) π) +
    encodeString s.S i (s.coins F i .unlock s.view' (named F s i)) π
theorem lock_eq {j ct} (table : (s.p j).table = s.κ.table) (id : (s.p j).id = j) (block : (s.kept j).block = s.block)
    (B : s.B = fun i => g (.lockMatrix s.rid s.a ct (lockTag i s.v'))) {π : LockPlace} (inside : π.val < lockPlaces #s.S) :
    (responseOf F g (s.p j) s.S s.rid s.view' s.a ((s.kept j, ct, s.c), s.v')).1 π =
      bare F s j π + padValue F (s.p j) s.S .lock ⟨s.view', s.a, named F s j⟩ π := by
  delta responseOf
  refine (congrFun (leading ..) π).trans ((if_pos inside).trans ?_)
  dsimp only
  rw [table, block, coin_eq id, coin_eq id, id, ← B]
  delta bare named own
  with_reducible rfl

/-! ## The sums -/
section
variable {C : Finset Party} (h : s.Formed F 2 3) (few : #C < 2) (exact : Two.Up.Setup.Exact (setup E 2 3 C) s.κ.below)
  (passes : E.passes s.block) (good : GoodChallenge s.c) (apart : Apart E)
include h few exact passes good apart
theorem fits : (∃ e : ℝ, |(2 ^ 8 * P4 : ℕ) * e| ≤ 1 / 4 ∧
      EqModOne (∑ j ∈ s.S, coefficients (phaseShare (s.p j) s.S s.ctv) 0) (s.value.val / P4 + e)) ∧
    (s.v' = s.value → s.Accepted → ∀ π : LockPlace, π.val < lockPlaces #s.S → ∃ e : ℝ, |(2 ^ 11 : ℕ) * e| ≤ 1 / 4 ∧
      EqModOne (∑ j ∈ s.S, lockValues (s.p j) s.S s.B s.ct π) (0 + e)) := by
  obtain ⟨a, K, e⟩ := h.secrets
  have takes : (setup E 2 3 C).Takes s.S := ⟨h.inside, h.many⟩
  have most : (3 : ℕ) ≤ 128 := by decide
  have fits : (setup E 2 3 C).Fits := Two.Actual.fits _ _ _ E.host 2 3 C (by decide) most few
  obtain ⟨one, -⟩ := Two.Up.Sums.fitted _ _ s.κ.below a s.S fits exact takes
  obtain ⟨value, lock⟩ := (one s.α s.a.position passes).2 s.c good 0
  have own : (setup E 2 3 C).ctL 0 s.κ.below.table ((setup E 2 3 C).eval s.κ.below.table s.α) s.a.position s.c = s.ctv :=
    congrFun (congrFun (congrFun (congrFun (apart.value 0) _) _) _) _
  rw [own] at value lock
  have share (ct : Ciphertext) (j : Party) (hj : j ∈ s.S) : phaseShare (s.p j) s.S ct = Two.Up.Setup.phaseShare
      (setup E 2 3 C) s.S (Two.Up.Setup.share _ (Two.Up.Setup.whole _ s.κ.below) a) ct j := by rw [e j hj]; rfl
  refine ⟨?_, fun right acc π inside => ?_⟩
  · rw [sum_congr rfl fun j hj => by rw [share _ j hj]]
    exact fit_at value most nofun 0
  · obtain ⟨y, hy, aim⟩ := fit_at (lock s.B s.v') most nofun ⟨π, inside⟩
    have zero : Up.Sums.plainLock s.κ.below (Up.Sums.armed s.κ.below s.α s.a.position s.c) s.B s.v'
        (⟨π, inside⟩ : Fin (lockPlaces #s.S)) = 0 := by
      generalize ho : Up.Sums.armed s.κ.below s.α s.a.position s.c = o
      have l : o.v = s.v' := ho ▸ right.symm
      have ok : o.accepts (rangeOf o.v) := ho ▸ acc
      simp [Up.Sums.plainLock, Lock.mask, Picked.delta, Picked.rejected, ← l, ok]
    rw [zero] at aim
    refine ⟨y, hy, Eq.mpr (congrArg (EqModOne · _) (sum_congr rfl fun j hj => ?_)) aim⟩
    have place : Fin.ofNat (64 * 256) π.val = π := Fin.ofNat_val_eq_self π
    have products : Two.Up.Setup.switched (setup E 2 3 C) 0 s.κ.below.table
        ((setup E 2 3 C).ctD s.ctv s.v')
        ((setup E 2 3 C).ctB 0 s.κ.below.table ((setup E 2 3 C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v')) = s.ct := by
      rw [show (setup E 2 3 C).ctB 0 s.κ.below.table ((setup E 2 3 C).eval s.κ.below.table s.α) s.a.position (rangeOf s.v') = _ from
        congrFun (congrFun (congrFun (congrFun (apart.reject 0) s.κ.table) s.block) _) _]
      exact funext fun m => congrFun (congrFun (congrFun apart.1 s.κ.table) m) _
    simp only [lockValues, Two.Up.Setup.ofLock, share _ j hj, place, products]
    rfl
theorem value_right (calm : Calm F s) : Fin.ofNat P4 (((∑ j ∈ s.S, s.valueShare F j).val + 2 ^ 7) / 2 ^ 8) = s.value := by
  obtain ⟨e, small, aim⟩ := (fits h few exact passes good apart).1
  obtain ⟨D, near, sum⟩ := smudge_sum s.S .flood (2 ^ 8 * P4) _
    (fun j => s.coins F j .valueNoise s.view (F.hash (.ciphertext s.ctv)) 0) (R := (2 ^ 8 : ℕ) * (s.value.val : ℤ)) (B := 2 ^ 7) aim
    (Sums.whole _ _ _ (by decide)) small (calm.1.trans_eq (by norm_num))
  have all : ∑ j ∈ s.S, s.valueShare F j = _ := (sum_add_distrib.trans (by rw [pads_cancel h, add_zero])).trans sum
  exact Fin.ext (mod_of (rounds (h := 2 ^ 7) rfl all (by clear * - near; push_cast; linarith [abs_lt.1 near])
    (by clear * - near; push_cast; linarith [abs_lt.1 near])) s.value.2)
end
/-- The change at party 1 moves its share of the lock by the fifth matrix times its weighted share. -/
theorem values_one (apart : Apart E) (π) : lockValues (s.p 1) s.S s.B (own s 1) π =
    lockValues (s.p 1) s.S s.B s.ct π + along (s.B 4) π (lagrange s.S (s.p 1).id • (s.p 1).share) := by
  have ne (k : Fin 4) : ¬ k.castSucc = 4 := (Fin.castSucc_lt_last k).ne
  have last : phaseShare (s.p 1) s.S (s.ct 4 + (0, 1)) =
      phaseShare (s.p 1) s.S (s.ct 4) + lagrange s.S (s.p 1).id • (s.p 1).share := by
    simp only [phaseShare, Prod.snd_add, Prod.fst_add, add_zero]; ring
  simp only [lockValues, own_one apart, ne, if_false, if_true, add_zero, last]
  rw [add_assoc]
  exact congrArg _ ((along (s.B 4) π).map_add ..)
theorem weight : lagrange pair.signers 1 = -1 := by
  have one : pair.signers.erase 1 = {0} := by decide
  rw [lagrange, one, prod_singleton]
  norm_num
theorem two_thirds : (3 : ZQ) * ((Q + 2) / 3 : ℕ) = 2 := by
  have : 3 * ((Q + 2) / 3) = Q + 2 := by have := q_mod; omega
  rw [show (3 : ZQ) = (3 : ℕ) from rfl, ← Nat.cast_mul, this, Nat.cast_add, ZMod.natCast_self, zero_add]; rfl
/-- If the pads cancel, the reading is the product modulo 3. -/
theorem reading_eq {C : Finset Party} {a K} (S : s.S = pair.signers) (h : s.Formed F 2 3)
    (p : ∀ j ∈ s.S, s.p j = dealt F 2 3 s.κ a K j) (few : #C < 2) (exact : Two.Up.Setup.Exact (setup E 2 3 C) s.κ.below)
    (passes : E.passes s.block) (good : GoodChallenge s.c) (apart : Apart E) (short : ∀ i, |s.κ.ok i| ≤ 1)
    (right : s.v' = s.value) (acc : s.Accepted) (calm : Calm F s) {L : LockShare} {π : LockPlace} (low : π.val < 128)
    (sum : L π = bare F s 0 π + bare F s 1 π) :
    reading (dealt F 2 3 s.κ a K 2).share (s.B 4) L π = product (s.B 4) s.κ.ok π := by
  have pairs {M : Type} [AddCommMonoid M] (f : Party → M) : ∑ j ∈ s.S, f j = f 0 + f 1 := by
    rw [S]; exact sum_pair (by decide)
  have m₁ : (1 : Party) ∈ s.S := S ▸ by decide
  obtain ⟨e, small, aim⟩ := (fits h few exact passes good apart).2 right acc π (by rw [S]; exact low)
  have quiet := calm.2 π low
  rw [pairs] at aim quiet
  obtain ⟨t₀, e₀⟩ := encode_pair 0 (s.coins F 0 .unlock s.view' (named F s 0)) π
  obtain ⟨t₁, e₁⟩ := encode_pair 1 (s.coins F 1 .unlock s.view' (named F s 1)) π
  have key := third_eq (E := E) (t := t₀ + t₁) (X := along (s.B 4) π (lagrange s.S (s.p 1).id • (s.p 1).share))
    (u := ((Q + 2) / 3 : ℕ) * along (s.B 4) π (dealt F 2 3 s.κ a K 2).share) (x₀ := lockValues (s.p 0) s.S s.B (own s 0) π)
    (x₁ := lockValues (s.p 1) s.S s.B (own s 1) π) (n₀ := s.coins F 0 .lockNoise s.view' (named F s 0) π)
    (n₁ := s.coins F 1 .lockNoise s.view' (named F s 1) π) (by rwa [values_one apart, own_zero apart, ← add_assoc, add_sub_cancel_right])
    small ?_ (product_short (s.B 4) π short) quiet
  · refine Eq.trans (congrArg third (congrArg (· + _) (sum.trans ?_))) key
    unfold bare
    rw [← S] at e₀ e₁
    rw [e₀, e₁]
    push_cast
    ring
  · rw [p 1 m₁, S, show (dealt F 2 3 s.κ a K 1).id = 1 from rfl, weight, mul_add, ← mul_assoc, two_thirds, ← along_element]
    simp only [dealt, Fin.sum_univ_succ, Fin.sum_univ_zero, map_smul, map_add, smul_eq_mul]
    norm_num
    ring
end Graupel.Builds
