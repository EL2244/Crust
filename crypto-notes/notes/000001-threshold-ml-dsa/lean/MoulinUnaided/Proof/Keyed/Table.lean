import MoulinUnaided.Proof.Keyed.Fine
import MoulinUnaided.Proof.Core.AlgebraKeying
import Moulin.Proof.Lift
import Moulin.Witness.Test
import Common.Tools.Encoding
import Common.Tools.RingRot
import Common.Tools.Challenge
import Common.Tools.Rounding
/-! # A key, a matrix and a table other than 0

The matrix is `511 · 2^13` times the identity on the first five rows. So `A v` lies near `q/2` at each odd coefficient of a short `v`,
and near 0 at each even one. The hash gives one answer at the input of `μ` for the empty message, an answer with a full challenge at
the first point of the pick and at its first 48 bytes, and a third answer elsewhere. A hint moves the high bits by one at most. -/
noncomputable section
namespace MoulinUnaided.Keyed
open Common Moulin Finset Classical Middle
open IdealSigner (Oracle)
open Moulin.Witness (answer)
open MoulinUnaided.Witness (Refused Tested)
attribute [local irreducible] ranked sampleInBall

def A1 : Mat := fun i j k => if i.val = j.val ∧ k = 0 then 4186112 else 0
def s1 : Pair := (fun i => if i = 0 then 1 else 0, 0)
abbrev t1 : Vec 6 (Fin 1024) := high (image A1 s1)
abbrev ball : Poly := sampleInBall answer

/-! ## The table, for the rounded commitment `w` -/
def plainOut : Out := fun _ => 0
def markOut : Out := fun _ => 1
def point (w : Digits) : Bytes := hashPoint A1 (take 64 markOut) w 0
def hashAt (w : Digits) (y : Bytes) : Out :=
  if y = take 64 plainOut then markOut else if y = point w ∨ y = take 48 answer then answer else plainOut
def tableAt (w : Digits) : Table | .hash y => hashAt w y | .expandA _ => A1 | .weights .. => 0
def pickFor (w : Digits) : Pick := ⟨ranked A1 w 0, take 48 answer, ball⟩
variable {w : Digits}
theorem take_ne {o o' : Out} (h : o 0 ≠ o' 0) (n : ℕ) : take (n + 1) o ≠ take (n + 1) o' := fun e => by
  rw [take, take, List.ofFn_succ (f := o), List.ofFn_succ (f := o'), List.take_succ_cons, List.take_succ_cons] at e
  exact h (List.cons.inj e).1
theorem ne_of_len {y y' : Bytes} {n n' : ℕ} (h : y.length = n) (h' : y'.length = n') (e : n ≠ n' := by norm_num) : y ≠ y' :=
  fun u => e (h.symm.trans (u ▸ h'))
theorem len_code {mu : Bytes} (l : mu.length = 64) (v) : (mu ++ w1Encode v).length = 832 := by rw [List.length_append, l, length_w1Encode]
theorem len_point : (point w).length = 832 := len_code (length_take64 _) _
theorem hash_key (pk : PK) : hashAt w pk.encode = plainOut := by
  rw [hashAt, if_neg (ne_of_len pk.length_encode (length_take64 _)),
    if_neg (not_or.2 ⟨ne_of_len pk.length_encode len_point, ne_of_len pk.length_encode (length_take48 _)⟩)]
theorem hash_point : hashAt w (point w) = answer := by rw [hashAt, if_neg (ne_of_len len_point (length_take64 _)), if_pos (.inl rfl)]
theorem hash_ct : hashAt w (take 48 answer) = answer := by
  rw [hashAt, if_neg (ne_of_len (length_take48 _) (length_take64 _)), if_pos (.inr rfl)]
def mu (w : Digits) (m : Bytes) : Bytes := take 64 (hashAt w (take 64 plainOut ++ m))
theorem mu_nil : mu w [] = take 64 markOut := by rw [mu, hashAt, if_pos (List.append_nil _)]
theorem mu_other {m} (h : m ≠ []) : mu w m ≠ take 64 markOut := by
  rw [mu, hashAt, if_neg fun e => h (List.append_right_eq_self.1 e)]
  split_ifs <;> exact take_ne (by decide) 63
/-- Only the first point of the pick hashes to the challenge. -/
theorem hash_hits {u : Bytes} (l : u.length = 64) {v} (h : take 48 answer = take 48 (hashAt w (u ++ w1Encode v))) :
    u = take 64 markOut ∧ v = bucket (offsetBy A1 w (ranked A1 w 0)) := by
  rw [hashAt, if_neg (ne_of_len (len_code l v) (length_take64 _))] at h
  split_ifs at h with c
  · obtain ⟨a, b⟩ := List.append_inj (c.resolve_right (ne_of_len (len_code l v) (length_take48 _))) (l.trans (length_take64 _).symm)
    exact ⟨a, w1Encode_injective b⟩
  · exact absurd h (take_ne (by decide) 47)
theorem verify_eq (rho m z h) : Hop.eval (tableAt w) (verify (call <| Oracle.hash ·) ⟨rho, A1, t1⟩ m ⟨take 48 answer, z, h⟩) =
    (size (centred z) < 524288 - 196 ∧ take 48 answer =
      take 48 (hashAt w (mu w m ++ w1Encode fun i => useHint (h i) (recomputed ⟨rho, A1, t1⟩ ball z i)))) := by
  simp only [verify, recompute, digest, Hop.eval_bind, Hop.eval_pure, Hop.eval_call, tableAt, hash_key, hash_ct]; rfl
theorem refused_of {rho m z} (hz : size (centred z) ≤ 100) (h : ∀ h : Vec 6 Bool, mu w m = take 64 markOut →
    (fun i => useHint (h i) (recomputed ⟨rho, A1, t1⟩ ball z i)) ≠ bucket (offsetBy A1 w (ranked A1 w 0))) :
    Refused (tableAt w) (rho, t1) m (take 48 answer) z := by
  refine ⟨hz.trans_lt (by norm_num), fun u => (Hop.fixed_eval (tableAt w) (p := verify (call <| Oracle.hash ·) ⟨rho, A1, t1⟩ m ⟨take 48 answer, z, u⟩)
    (by exact fun _ _ _ _ => trivial)).trans
    (congrArg PMF.pure ((verify_eq ..).trans (eq_false fun ⟨_, c⟩ => ?_)))⟩
  obtain ⟨a, b⟩ := hash_hits (length_take64 _) c
  exact h u a b
attribute [local irreducible] hashPoint take in
theorem pick_first (rho) : pickAt (tableAt w) (rho, t1) [] w = some (pickFor w) := by
  have a : hashAt w (hashPoint A1 (take 64 markOut) w 0) = answer := hash_point
  have m : take 64 (hashAt w (take 64 plainOut ++ [])) = take 64 markOut := mu_nil
  simp only [pickAt, Core.pickOn, digest, Hop.eval_bind, Hop.eval_call, Hop.eval_pure, tableAt, hash_key, m]
  rw [pick, Hop.eval_bind, Hop.eval_bind, Hop.eval_pure, Hop.eval_each, Hop.eval_each, firstPassing, List.finRange_succ, List.find?_cons_of_pos]
  · simp only [Option.map_some, Hop.eval_map, Hop.eval_call, tableAt, a, hash_ct, pickFor]
  · simp only [Hop.eval_map, Hop.eval_call, tableAt, a, hash_ct]
    exact decide_eq_true Moulin.Witness.challenge.2.2

/-! ## The matrix and the key -/
/-- Coefficient `c` of a vector, or 0 past its end. -/
def at' (u : Vec 5 ℤ) (c : ℕ) : ℤ := if h : c < 5 * 256 then u ⟨c, h⟩ else 0
theorem app_eq (u : Vec 5 ℤ) (c : Fin (6 * 256)) : A1.app (modq u) c = ((4186112 * at' u c : ℤ) : Fq) := by
  have one (j : Fin 5) : ringMul (A1 c.divNat j) (modq u) j c.modNat =
      if c.divNat.val = j.val then 4186112 * modq u (finProdFinEquiv (j, c.modNat)) else 0 := by
    rw [ringMul, sum_eq_single c.modNat]
    · simp only [A1, le_refl, if_true, sub_self, and_true]; split_ifs <;> simp
    · intro e _ he
      simp [A1, sub_eq_zero, he.symm]
    · simp
  have lt := c.2
  simp only [Mat.app, one, at']
  split_ifs with h
  · rw [sum_eq_single ⟨c.val / 256, by omega⟩]
    · refine (if_pos rfl).trans ?_
      push_cast
      exact congrArg (4186112 * modq u ·) (Fin.ext (show c.val % 256 + 256 * (c.val / 256) = c.val by omega))
    · intro j _ hj
      exact if_neg fun e => hj (Fin.ext e.symm)
    · simp
  · rw [mul_zero, Int.cast_zero]
    exact sum_eq_zero fun j _ => if_neg fun e => h (by have := j.2; have : c.val / 256 = j.val := e; omega)
theorem at_le {u : Vec 5 ℤ} {b : ℤ} (h : ∀ i, |u i| ≤ b) (c : ℕ) : |at' u c| ≤ b := by
  unfold at'; split_ifs
  exacts [h _, (abs_zero.trans_le (abs_nonneg _)).trans (h 0)]
theorem image_key (i) : image A1 s1 i = ((if i = 0 then 4186112 else 0 : ℤ) : Fq) := by
  rw [Common.image, Pi.add_apply, app_eq]
  simp only [at', s1, modq, Fin.ext_iff]
  split_ifs <;> first | omega | simp_all
theorem low_key : low (image A1 s1) = 0 := funext fun i => by
  rw [low_form, image_key, Pi.zero_apply]; split_ifs <;> decide +kernel
theorem t1_ne : t1 ≠ 0 := fun h => by
  have := congrFun h 0
  rw [t1, high_form, image_key, if_pos rfl] at this
  exact absurd this (by decide +kernel)
/-- The verifier's point drops the key. -/
theorem recomputed_eq (rho c) (u : Vec 5 Fq) : recomputed ⟨rho, A1, t1⟩ c (u + scale c (modq s1.1)) = A1.app u := by
  have := scaleUp_high_add_low (image A1 s1)
  rw [low_key, modq_zero, add_zero, Common.image, show s1.2 = 0 from rfl, modq_zero, add_zero] at this
  rw [recomputed, app_add, app_scale, t1, Common.image, show s1.2 = 0 from rfl, modq_zero, add_zero, this, add_sub_cancel_right]
/-- The polynomial 1. -/
def unit : Poly := fun k => if k = 0 then 1 else 0
theorem conj_unit : unit.conj = unit := funext fun m => by by_cases h : m = 0 <;> simp [Poly.conj, unit, h]
theorem mul_unit (a : Poly) (k) : a.mul unit k = a k := by rw [Poly.mul, sum_eq_single 0] <;> simp +contextual [unit]
theorem elt_key (j : Fin 5) : elt s1.1 j = if j = 0 then unit else 0 := funext fun k => by
  have v : (finProdFinEquiv (j, k)).val = k + 256 * j := rfl
  simp only [elt, s1, v, unit, ite_apply, Pi.zero_apply, Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | omega
theorem paired_key (a b : ℤ) (x : Pair) (k) : paired a b x s1 k = a * elt x.1 0 k := by
  have z (u : Poly) : u.mul (Poly.conj 0) k = 0 := by simp [Poly.mul, Poly.conj]
  rw [paired, sum_eq_single 0, elt_key, if_pos rfl, conj_unit, mul_unit,
    sum_eq_zero (f := fun j => (elt x.2 j).mul (elt s1.2 j).conj k) fun j _ => z _, mul_zero, add_zero]
  · intro j _ h; rw [elt_key, if_neg h, z]
  · simp
theorem paired_self (a b : ℤ) (k) : paired a b s1 s1 k = a * unit k := by rw [paired_key, elt_key, if_pos rfl]
theorem sides_unit (f : Poly) (h : ∀ k, unit k = 0 → f k = 0) : sides f = 0 :=
  sum_eq_zero fun k hk => h k (if_neg fun e => by have := (mem_filter.1 hk).2.1; rw [e] at this; simp at this)
theorem bits_key : testBits s1 = (true, true) := by
  rw [testBits, sides_unit _ fun k h => by rw [paired_self, h]; rfl, paired_self]
  decide +kernel
theorem sum_small {f : Fin 256 → ℤ} {b : ℤ} (h : ∀ k, |f k| ≤ b) : |∑ k, f k| ≤ 256 * b :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun k _ => h k).trans (by simp))
theorem form_small {x : Pair} (h : ∀ i, |x.1 i| ≤ 1000) : |linearForm ball (cross .small x s1) (gram .small s1)| ≤ 10 ^ 8 := by
  have c := sampleInBall_abs answer
  have a : |∑ i, ball i * cross .small x s1 i| ≤ 256 * 5000 := sum_small fun i => by
    have u := abs_le.1 (h (finProdFinEquiv (0, i)))
    have v : |cross .small x s1 i| ≤ 5000 := by rw [cross, paired_key, abs_le]; simp only [Row.small, elt]; push_cast at *; omega
    rw [abs_mul]
    exact (mul_le_mul (c i) v (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have b : |ball.mul ball.conj 0| ≤ 256 * 1 := sum_small fun e => by
    have u : |ball.conj e| ≤ 1 := by unfold Poly.conj; split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    have v : |if e ≤ 0 then ball (0 - e) else -ball (0 - e)| ≤ 1 := by split_ifs; exacts [c _, by rw [abs_neg]; exact c _]
    rw [abs_mul]
    exact (mul_le_mul v u (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [linearForm, sides_unit _ fun k h => by rw [gram, paired_self, h, mul_zero, mul_zero], gram, paired_self, show unit 0 = 1 from rfl]
  have := abs_le.1 a; have := abs_le.1 b
  rw [show ((Row.small.g₁ : ℕ) : ℤ) ^ 2 = 25 from rfl]
  exact abs_le.2 ⟨by omega, by omega⟩
theorem accepts_mid {m : ℤ} (h : 2 ^ 41 - 10 ^ 8 ≤ m) (h' : m ≤ 2 ^ 42 + 10 ^ 8) : Accepts .small (m : Fp) 0 := by
  have val {n : ℕ} (hn : n ≤ 2 ^ 37) : (((m : Fp) - n).val : ℤ) = m - n := by
    rw [← Int.cast_natCast (R := Fp), ← Int.cast_sub, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by omega) (by rw [show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]; omega)
  have a := val (n := 137438953471) (by norm_num)
  have b := val (n := 0) (by norm_num)
  simp only [Accepts, Admitted, ZMod.val_zero, Nat.zero_div, mul_zero, zero_add, show min (2 ^ 37) Moulin.P - 1 = 137438953471 by decide, Row.small]
  omega
theorem kept_key (κ : QuotientMask) (c) : (maskedImage A1 s1 κ c).val < 2 ^ 20 * q := by
  have one (j : Fin 5) : ringMul (fun k => (A1 c.divNat j k).valMinAbs) s1.1 j c.modNat = if j = 0 then (A1 c.divNat 0 c.modNat).valMinAbs else 0 := by
    have := congrFun (elt_key j)
    simp only [elt] at this
    simp only [ringMul, this]
    split_ifs with h
    · subst h; exact mul_unit (fun k => (A1 c.divNat 0 k).valMinAbs) _
    · simp
  obtain ⟨n, hn, e⟩ : ∃ n : ℕ, n ≤ 4186112 ∧ (A1 c.divNat 0 c.modNat).valMinAbs = n := by
    unfold A1; split_ifs
    exacts [⟨4186112, le_rfl, by decide +kernel⟩, ⟨0, by norm_num, by simp⟩]
  have := (κ c).2
  rw [maskedImage, sum_congr rfl fun j _ => one j, sum_ite_eq', if_pos (mem_univ _), e, show s1.2 c = 0 from rfl, add_zero,
    show ((n : ℤ) + q * (κ c).val) = (n + q * (κ c).val : ℕ) by push_cast; rfl, Int.cast_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by show _ < 16476570255361; simp only [q] at *; omega)]
  simp only [q] at *; omega
theorem short_key : size s1.1 ≤ 4 ∧ size s1.2 ≤ 4 :=
  ⟨size_le_iff_abs.2 fun i => by simp only [s1]; split_ifs <;> norm_num, size_le_iff_abs.2 fun i => by simp [s1]⟩

/-! ## High bits by parity -/
theorem sixteen : (16 : ZMod 16) = 0 := rfl
theorem high_of {v : ℤ} (h : |v| ≤ 20) : useHint false ((4186112 * v : ℤ) : Fq) = ((8 * v : ℤ) : ZMod 16) := by
  have all : ∀ n : Fin 41, useHint false ((4186112 * ((n.val : ℤ) - 20) : ℤ) : Fq) = ((8 * ((n.val : ℤ) - 20) : ℤ) : ZMod 16) := by
    decide +kernel
  rw [abs_le] at h
  have := all ⟨(v + 20).toNat, by omega⟩
  rwa [show (((v + 20).toNat : ℕ) : ℤ) - 20 = v by omega] at this
theorem hint_ne {u e : ℤ} (h : |u - e| ≤ 20) (odd : Odd e) (b : Bool) :
    useHint b ((4186112 * (u - e) : ℤ) : Fq) ≠ ((8 * u : ℤ) : ZMod 16) := by
  obtain ⟨m, rfl⟩ := odd
  have a : ((8 * u : ℤ) : ZMod 16) = useHint false ((4186112 * (u - (2 * m + 1)) : ℤ) : Fq) + 8 := by
    rw [high_of h]; push_cast
    linear_combination (m : ZMod 16) * sixteen
  rw [a]
  generalize ((4186112 * (u - (2 * m + 1)) : ℤ) : Fq) = r
  simp only [useHint_form, Bool.false_eq_true, if_false]
  generalize (((decompose r).1 : ℤ) : ZMod 16) = d
  have all : ∀ d : ZMod 16, d + 1 ≠ d + 8 ∧ d - 1 ≠ d + 8 ∧ d ≠ d + 8 := by decide
  split_ifs
  exacts [(all d).1, (all d).2.1, (all d).2.2]
theorem bucket_of {a b c : Vec 6 Fq} {k} {u e : ℤ} (hu : |u| ≤ 20) (he : |e| ≤ 20) (h : (a + b + c) k = ((4186112 * u + e : ℤ) : Fq)) :
    bucket (phase a + phase b + phase c) k = ((8 * u : ℤ) : ZMod 16) := by
  obtain ⟨d, hd, s⟩ := Correct.buckets (Fin 3) ![a, b, c] k
  simp only [Fin.sum_univ_three, Matrix.cons_val, Fintype.card_fin] at hd s
  generalize bucket (phase a + phase b + phase c) k = v at s
  have lt : v.val < 16 := ZMod.val_lt v
  obtain ⟨m, hm⟩ : ((q : ℕ) : ℤ) ∣ (523776 * v.val + d) - (4186112 * u + e) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h.symm.trans (s.trans (by push_cast; rfl)))
  rw [abs_le] at hu he hd
  rw [show ((q : ℕ) : ℤ) = 8380417 from rfl] at hm
  push_cast at hd
  have m1 : -12 ≤ m ∧ m ≤ 12 := by omega
  have n : (v.val : ℤ) = 8 * u + 16 * m := by omega
  rw [← ZMod.natCast_zmod_val v, ← Int.cast_natCast, n]
  push_cast
  linear_combination (m : ZMod 16) * sixteen

/-! ## The terms of the response -/
def unitZ (j : Fin 5) : Vec 5 ℤ := fun i => if i = finProdFinEquiv (j, 0) then 1 else 0
theorem scale_unit (c : Poly) (j i) : scale c (unitZ j) i = if i.divNat = j then c i.modNat else 0 := by
  simp only [scale, ringMul, unitZ, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
  split_ifs <;> simp
def offZ (k : Fin 8192) : Vec 5 ℤ := rot (k.val : ZMod 512) (unitZ 0) + rot ((k.val / 512 : ℕ) : ZMod 512) (unitZ 1)
theorem modq_unit (j) : modq (unitZ j) = unitAt j := funext fun i => by simp only [modq, unitZ, unitAt]; split_ifs <;> simp
theorem modq_off (k) : modq (offZ k) = offsetVec k := by rw [offZ, modq_add, modq_rot, modq_rot, modq_unit, modq_unit]; rfl
theorem off_eq (k i) : offZ k i = (if i.divNat = 0 then Negacyclic.mono (k.val : ZMod 512) i.modNat else 0) +
    if i.divNat = 1 then Negacyclic.mono ((k.val / 512 : ℕ) : ZMod 512) i.modNat else 0 := congrArg₂ (· + ·) (scale_unit ..) (scale_unit ..)
theorem off_le (k i) : |offZ k i| ≤ 2 := by rw [off_eq]; simp only [Negacyclic.mono]; split_ifs <;> norm_num
theorem key_le (i) : |scale ball s1.1 i| ≤ 1 := by
  rw [show s1.1 = unitZ 0 from rfl, scale_unit]; split_ifs
  exacts [sampleInBall_abs .., by simp]
theorem weight_ball : #{k | ball k ≠ 0} = 49 := by rw [ball, Moulin.Witness.ball]; decide +kernel
theorem sub_step {V : Type} [AddCommGroup V] {a : V} {L l : List V} (h : l.Sublist (a :: L)) :
    ∃ (i : ℤ) (r : List V), (i = 0 ∧ l = r ∨ i = 1) ∧ r.Sublist L ∧ l.sum = i • a + r.sum := by
  rcases List.sublist_cons_iff.1 h with u | ⟨r, rfl, u⟩
  exacts [⟨0, l, .inl ⟨rfl, rfl⟩, u, by simp⟩, ⟨1, r, .inr rfl, u, by simp⟩]
/-- A sum of the offset and `c s₁`, or of one of them, is short, vanishes on polynomial 4 and has an odd coefficient unless it is empty. -/
theorem sum_two (k : Fin 8192) {l : List (Vec 5 Fq)} (h : l.Sublist [offsetVec k, scale ball (modq s1.1)]) :
    ∃ e : Vec 5 ℤ, l.sum = modq e ∧ (∀ i, |e i| ≤ 3) ∧ e ⟨1024, by decide⟩ = 0 ∧ (l ≠ [] → ∃ i, Odd (e i)) := by
  obtain ⟨i₁, l₁, a₁, h, e₁⟩ := sub_step h
  obtain ⟨i₂, l₂, a₂, h, e₂⟩ := sub_step h
  obtain rfl := List.sublist_nil.1 h
  have key (i) : scale ball s1.1 i = if i.divNat = 0 then ball i.modNat else 0 := scale_unit ball 0 i
  refine ⟨fun i => i₁ * offZ k i + i₂ * scale ball s1.1 i, ?_, fun i => ?_, ?_, fun ne => ?_⟩
  · rw [e₁, e₂, ← modq_off, ← modq_scale]
    funext i
    simp only [modq, List.sum_nil, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply]
    push_cast; ring
  · have := abs_le.1 (off_le k i); have := abs_le.1 (key_le i)
    beta_reduce
    rcases a₁ with ⟨rfl, -⟩ | rfl <;> rcases a₂ with ⟨rfl, -⟩ | rfl <;> exact abs_le.2 ⟨by omega, by omega⟩
  · beta_reduce
    rw [off_eq, key, if_neg (by decide), if_neg (by decide), if_neg (by decide)]; simp
  rcases a₁ with ⟨rfl, rfl⟩ | rfl
  · rcases a₂ with ⟨rfl, rfl⟩ | rfl
    · exact absurd rfl ne
    refine ⟨⟨12, by decide⟩, ?_⟩
    beta_reduce
    rw [key, if_pos (by decide), ball, Moulin.Witness.ball]
    simp only [zero_mul, zero_add, one_mul]; decide +kernel
  · have lt : k.val / 512 < 256 := by omega
    have dm := Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply ((1 : Fin 5), (⟨k.val / 512, lt⟩ : Fin 256)))
    refine ⟨finProdFinEquiv (1, ⟨k.val / 512, lt⟩), ?_⟩
    beta_reduce
    rw [off_eq, key, show (finProdFinEquiv ((1 : Fin 5), (⟨k.val / 512, lt⟩ : Fin 256))).divNat = 1 from dm.1,
      show (finProdFinEquiv ((1 : Fin 5), (⟨k.val / 512, lt⟩ : Fin 256))).modNat = ⟨k.val / 512, lt⟩ from dm.2, if_neg one_ne_zero, if_neg one_ne_zero,
      if_pos rfl, Negacyclic.mono, if_pos (ZMod.val_cast_of_lt (by omega))]
    simp

/-! ## The signature on a short nonce -/
variable {y : Pair} (h₁ : ∀ i, |y.1 i| ≤ 8) (h₂ : ∀ i, |y.2 i| ≤ 8) (rho : Rho)
/-- The rounded commitment and the response for the nonce `y`. -/
def commitOf (y : Pair) : Digits := phase (A1.app (modq y.1) + modq y.2)
def respOf (y : Pair) : Vec 5 Fq := modq y.1 + offsetVec (ranked A1 (commitOf y) 0) + scale ball (modq s1.1)
include h₁
theorem resp_short (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 11) : size (centred (respOf y - modq e)) ≤ 100 := by
  rw [respOf, ← modq_off, ← modq_scale, ← modq_add, ← modq_add, ← modq_sub]
  refine (size_centred_modq _).trans (size_le_iff_abs.2 fun i => ?_)
  have := abs_le.1 (h₁ i); have := abs_le.1 (off_le (ranked A1 (commitOf y) 0) i); have := abs_le.1 (key_le i); have := abs_le.1 (he i)
  simp only [Pi.sub_apply, Pi.add_apply, abs_le]; omega
theorem resp_short' : size (centred (respOf y)) ≤ 100 := by
  have := resp_short h₁ 0 fun _ => by simp
  rwa [modq_zero, sub_zero] at this
theorem other_refused {m} (h : m ≠ []) : Refused (tableAt (commitOf y)) (rho, t1) m (take 48 answer) (respOf y) :=
  refused_of (resp_short' h₁) fun _ c => absurd c (mu_other h)
include h₂
theorem bucket_eq (k i) : bucket (offsetBy A1 (commitOf y) k) i = ((8 * at' (y.1 + offZ k) i : ℤ) : ZMod 16) := by
  have u (i) : |(y.1 + offZ k) i| ≤ 20 := by have := abs_le.1 (h₁ i); have := abs_le.1 (off_le k i); simp only [Pi.add_apply, abs_le]; omega
  have c (j) : column A1 j = A1.app (unitAt j) := funext fun c => by
    simp only [Mat.app, ringMul, unitAt, column, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_and]
    simp
  refine bucket_of (e := y.2 i) (at_le u i) ((h₂ i).trans (by norm_num)) ?_
  rw [Int.cast_add, ← app_eq, modq_add, modq_off, offsetVec, app_add, app_add, app_rot, app_rot, c, c]
  simp only [Pi.add_apply, modq]; ring
theorem hints_none : hintsFor ⟨rho, A1, t1⟩ ball (respOf y) (bucket (offsetBy A1 (commitOf y) (ranked A1 (commitOf y) 0))) = fun _ => false :=
  funext fun i => by
    have u (i) : |(y.1 + offZ (ranked A1 (commitOf y) 0)) i| ≤ 20 := by
      have := abs_le.1 (h₁ i); have := abs_le.1 (off_le (ranked A1 (commitOf y) 0) i); simp only [Pi.add_apply, abs_le]; omega
    rw [hintsFor, respOf, recomputed_eq, ← modq_off, ← modq_add, highBits_form, app_eq, high_of (at_le u i), bucket_eq h₁ h₂]
    simp
theorem valid_at : Hop.eval (tableAt (commitOf y)) (accepts (call <| Oracle.hash ·) 55 ⟨rho, A1, t1⟩ [] ⟨take 48 answer, respOf y, fun _ => false⟩) := by
  have e := hints_none h₁ h₂ rho
  rw [accepts, Hop.eval_bind, verify_eq, Hop.eval_pure]
  refine ⟨⟨(resp_short' h₁).trans_lt (by norm_num), ?_⟩, by simp [weight]⟩
  rw [mu_nil, show (fun i => useHint false (recomputed ⟨rho, A1, t1⟩ ball (respOf y) i)) = _ from funext fun i =>
    (highBits_form _ i).symm.trans (not_not.1 (of_decide_eq_false (congrFun e i)))]
  exact congrArg (take 48) hash_point.symm
theorem odd_refused (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 11) (ho : ∃ i, Odd (e i)) (h : ∀ i, |y.1 i - e i| ≤ 18) :
    Refused (tableAt (commitOf y)) (rho, t1) [] (take 48 answer) (respOf y - modq e) := by
  obtain ⟨i, hi⟩ := ho
  have lt := i.2
  refine refused_of (resp_short h₁ e he) fun u _ c => ?_
  have n (v : Vec 5 ℤ) : at' v ((⟨i.val, by omega⟩ : Fin (6 * 256)) : ℕ) = v i := dif_pos i.2
  have := (congrFun c ⟨i.val, by omega⟩).trans (bucket_eq h₁ h₂ _ _)
  rw [respOf, add_sub_right_comm, recomputed_eq, ← modq_off, ← modq_add, ← modq_sub, app_eq, n, n, Pi.sub_apply] at this
  refine hint_ne ?_ hi _ this
  have := abs_le.1 (h i); have := abs_le.1 (off_le (ranked A1 (commitOf y) 0) i)
  simp only [Pi.add_apply, abs_le]; omega
/-- The signature is tested, with the nonce as a term if it is odd at the first coefficient of polynomial 4. -/
theorem tested_at (odd : Odd (y.1 ⟨1024, by decide⟩)) (h) :
    Tested (tableAt (commitOf y)) (rho, t1) [] ⟨take 48 answer, respOf y, h⟩ s1 [modq y.1] := by
  simp only [Tested, tableAt, hash_ct]
  refine ⟨trivial, t1_ne, weight_ball, fun m => other_refused h₁ rho, ranked A1 (commitOf y) 0, by simp [respOf, add_assoc], fun l ne hl => ?_⟩
  obtain ⟨i, r, a, hr, e⟩ := sub_step hl
  obtain ⟨v, ev, b, z, o⟩ := sum_two _ hr
  rcases a with ⟨rfl, rfl⟩ | rfl
  · rw [ev]
    exact odd_refused h₁ h₂ rho v (fun i => (b i).trans (by norm_num)) (o ne) fun i => by
      have := abs_le.1 (h₁ i); have := abs_le.1 (b i); rw [abs_le]; omega
  · rw [e, ev, one_smul, ← modq_add]
    refine odd_refused h₁ h₂ rho _ (fun i => ?_) ⟨⟨1024, by decide⟩, by rwa [Pi.add_apply, z, add_zero]⟩ fun i => ?_ <;>
      have := abs_le.1 (h₁ i) <;> have := abs_le.1 (b i) <;> simp only [Pi.add_apply, abs_le] <;> omega
omit h₁ h₂

/-! ## The nonce 0 -/
def g1 : Table := tableAt 0
def p1 : Pick := pickFor 0
theorem commit_zero : commitOf 0 = 0 := by
  rw [commitOf, Prod.fst_zero, Prod.snd_zero, modq_zero, modq_zero, app_zero, add_zero]; exact funext fun _ => by simp [phase, q]
theorem sig_eq : sig A1 s1 p1 = ⟨take 48 answer, respOf 0, fun _ => false⟩ := by
  have e : respOf 0 = offsetVec p1.offset + scale p1.c (modq s1.1) := by rw [respOf, commit_zero, Prod.fst_zero, modq_zero, zero_add]; rfl
  have := hints_none (y := 0) (fun _ => by simp) (fun _ => by simp) 0
  rw [commit_zero, e] at this
  rw [e, ← this]; rfl
theorem fine : Fine g1 A1 s1 [] p1 := by
  refine ⟨fun _ => rfl, short_key.1, bits_key, fun κ => ⟨kept_key κ, reduceQ_maskedImage short_key (kept_key κ)⟩, pick_first, ?_, fun rho => ?_⟩
  · have := abs_le.1 (form_small (x := 0) fun _ => by simp)
    have e := accepts_mid (m := linearForm ball (cross .small 0 s1) (gram .small s1) + 2 ^ 41) (by omega) (by omega)
    rwa [Int.cast_add, Int.cast_pow, Int.cast_ofNat] at e
  · have := valid_at (y := 0) (fun _ => by simp) (fun _ => by simp) rho
    rwa [commit_zero, ← sig_eq] at this
theorem tested (rho) : Tested g1 (rho, high (image A1 s1)) [] (sig A1 s1 p1) s1 [] := by
  have z (i) : |(0 : Pair).1 i| ≤ 8 := by simp
  have z' (i) : |(0 : Pair).2 i| ≤ 8 := by simp
  rw [sig_eq, g1, ← commit_zero]
  simp only [Tested, tableAt, hash_ct]
  refine ⟨trivial, t1_ne, weight_ball, fun m => other_refused z rho, ranked A1 (commitOf 0) 0, by simp [respOf, modq_zero], fun l ne hl => ?_⟩
  obtain ⟨v, ev, b, -, o⟩ := sum_two _ hl
  rw [ev]
  exact odd_refused z z' rho v (fun i => (b i).trans (by norm_num)) (o ne) fun i => by
    have := abs_le.1 (b i); simp only [Prod.fst_zero, Pi.zero_apply, abs_le]; omega
end MoulinUnaided.Keyed
