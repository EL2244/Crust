import Aggregate.Inner.Proof.RingCheckBase.Lib
import Aggregate.Inner.Proof.Verifier.Mass

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

variable {F : Type} [CommRing F]

theorem sum_blocks {V : Type} [AddCommMonoid V] (a b : ℕ) (G : ℕ → V) :
    ∑ x ∈ range (a * b), G x = ∑ h ∈ range b, ∑ l ∈ range a, G (a * h + l) := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem eqZ_congr' {n : ℕ} {p p' : ℕ → F} (h : ∀ k < n, p k = p' k) (j : ℕ) :
    eqZ n p j = eqZ n p' j := prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

theorem eqZ_aff (n : ℕ) (p : ℕ → F) (j : ℕ) : eqZ n p j = ∏ k ∈ range n,
    ((if j.testBit k then (0 : F) else 1) + (if j.testBit k then (1 : F) else -1) * p k) :=
  prod_congr rfl fun i _ => by split <;> ring

def pw (m : ℕ) (w : F) (y : ℕ → F) : F := ∏ k ∈ range m, (1 - y k + y k * w ^ 2 ^ k)

theorem pw_aff (m : ℕ) (w : F) (y : ℕ → F) :
    pw m w y = ∏ k ∈ range m, (1 + (w ^ 2 ^ k - 1) * y k) := prod_congr rfl fun i _ => by ring

theorem pw_congr {m : ℕ} (w : F) {y y' : ℕ → F} (h : ∀ k < m, y k = y' k) : pw m w y = pw m w y' :=
  prod_congr rfl fun k hk => by rw [h k (mem_range.1 hk)]

theorem pw_add (a b : ℕ) (w : F) (y : ℕ → F) :
    pw (a + b) w y = pw a w y * pw b (w ^ 2 ^ a) (fun k => y (a + k)) := by
  unfold pw
  rw [prod_range_add]
  congr 1
  exact prod_congr rfl fun k _ => by rw [pow_add, pow_mul]

theorem pw_eq_sum (w : F) (y : ℕ → F) : ∀ m, pw m w y = ∑ j ∈ range (2 ^ m), eqZ m y j * w ^ j
  | 0 => by simp [pw, eqZ]
  | m + 1 => by
    have ih := pw_eq_sum w y m
    have e : pw (m + 1) w y = pw m w y * (1 - y m + y m * w ^ 2 ^ m) := prod_range_succ _ _
    rw [e, ih, pow_succ, mul_two, sum_range_add, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have a0 : eqZ (m + 1) y j = eqZ m y j * (1 - y m) := by
      unfold eqZ; rw [prod_range_succ, Nat.testBit_lt_two_pow hj']; simp
    have a1 : eqZ (m + 1) y (2 ^ m + j) = eqZ m y j * y m := by
      unfold eqZ
      rw [prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj']
      congr 1
      exact prod_congr rfl fun k hk => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hk)]
    rw [a0, a1, pow_add]; ring

theorem pw_mix {m l : ℕ} (hl : l < 2 ^ m) (w : F) : pw m w (mix m l 0) = w ^ l := by
  rw [pw_eq_sum]; exact sum_eqZ_mix hl _ _

theorem Deg.prod_two (n m : ℕ) (a b a' b' : ℕ → F) :
    Deg 1 (fun y => (∏ k ∈ range n, (a k + b k * y k)) * ∏ k ∈ range m, (a' k + b' k * y (n + k))) := by
  have := Deg.prod_affine (n + m) (fun k => if k < n then a k else a' (k - n))
    (fun k => if k < n then b k else b' (k - n))
  refine fun p k => (this p k).imp fun h hh => ⟨hh.1, fun y => ?_⟩
  rw [← hh.2]
  beta_reduce
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [mem_range.1 hi]
  · exact prod_congr rfl fun i _ => by simp

theorem Deg.congr {d : ℕ} {Φ Ψ : (ℕ → F) → F} (h : Deg d Φ) (e : ∀ y, Ψ y = Φ y) : Deg d Ψ := by
  rw [show Ψ = Φ from funext e]; exact h

def fExt (n m : ℕ) (f : ℕ → ℕ → F) (y : ℕ → F) : F :=
  ∑ l ∈ range (2 ^ m), eqZ m (fun k => y (n + k)) l * ∑ key ∈ range (2 ^ n), eqZ n y key * f key l

def eExt (n : ℕ) (eh : ℕ → F) (y : ℕ → F) : F := ∑ key ∈ range (2 ^ n), eqZ n y key * eh key

def Psi (n m nq : ℕ) (f : ℕ → ℕ → F) (eh : ℕ → F) (r mu : F) (z : ℕ → F) (y : ℕ → F) : F :=
  fExt n m f y * (eExt n eh y * pw m r (fun k => y (n + k)) +
    ∑ q ∈ range nq, mu ^ (nq - q) * (pw m (z q) (fun k => y (n + k)) * pw n (z q ^ 2 ^ m) y))

theorem deg_Psi (n m nq : ℕ) (f : ℕ → ℕ → F) (eh : ℕ → F) (r mu : F) (z : ℕ → F) :
    Deg 2 (Psi n m nq f eh r mu z) := by
  have h1 : Deg 1 (fExt n m f) := by
    refine (Deg.sum (range (2 ^ m)) fun l _ => Deg.sum (range (2 ^ n)) fun key _ =>
      (Deg.prod_two n m (fun k => if key.testBit k then (0 : F) else 1)
        (fun k => if key.testBit k then (1 : F) else -1) (fun k => if l.testBit k then (0 : F) else 1)
        (fun k => if l.testBit k then (1 : F) else -1)).mul_const (f key l)).congr fun y => ?_
    unfold fExt
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun key _ => ?_
    rw [eqZ_aff, eqZ_aff]; ring
  have h2 : Deg 1 (fun y => eExt n eh y * pw m r (fun k => y (n + k))) := by
    refine (Deg.sum (range (2 ^ n)) fun key _ =>
      (Deg.prod_two n m (fun k => if key.testBit k then (0 : F) else 1)
        (fun k => if key.testBit k then (1 : F) else -1) (fun _ => 1)
        (fun k => r ^ 2 ^ k - 1)).mul_const (eh key)).congr fun y => ?_
    unfold eExt
    rw [sum_mul]
    refine sum_congr rfl fun key _ => ?_
    rw [eqZ_aff, pw_aff]; ring
  have h3 : ∀ w : F, Deg 1 (fun y => pw m w (fun k => y (n + k)) * pw n (w ^ 2 ^ m) y) := fun w => by
    refine (Deg.prod_two n m (fun _ => 1) (fun k => (w ^ 2 ^ m) ^ 2 ^ k - 1) (fun _ => 1)
      (fun k => w ^ 2 ^ k - 1)).congr fun y => ?_
    rw [pw_aff, pw_aff, mul_comm]
  exact h1.mul (h2.add (Deg.sum _ fun q _ => (h3 (z q)).const_mul _))

def pv (n m : ℕ) (f : ℕ → ℕ → F) (z : F) : F :=
  ∑ key ∈ range (2 ^ n), ∑ l ∈ range (2 ^ m), f key l * z ^ (2 ^ m * key + l)

def bv (n m : ℕ) (f : ℕ → ℕ → F) (eh : ℕ → F) (r : F) : F :=
  ∑ key ∈ range (2 ^ n), ∑ l ∈ range (2 ^ m), f key l * (eh key * r ^ l)

theorem cube_Psi (n m nq : ℕ) (f : ℕ → ℕ → F) (eh : ℕ → F) (r mu : F) (z : ℕ → F) :
    ∑ u ∈ range (2 ^ (n + m)), Psi n m nq f eh r mu z (mix (n + m) u 0) =
      bv n m f eh r + ∑ q ∈ range nq, mu ^ (nq - q) * pv n m f (z q) := by
  have key : ∀ l < 2 ^ m, ∀ i < 2 ^ n, Psi n m nq f eh r mu z (mix (n + m) (2 ^ n * l + i) 0) =
      f i l * (eh i * r ^ l) + ∑ q ∈ range nq, mu ^ (nq - q) * (f i l * z q ^ (2 ^ m * i + l)) := by
    intro l hl i hi
    have lo : ∀ k < n, mix (n + m) (2 ^ n * l + i) (0 : ℕ → F) k = mix n i 0 k := fun k hk => by
      have : k < n + m := by omega
      simp [mix, hk, this, Nat.testBit_two_pow_mul_add l hi]
    have hi' : ∀ k < m, mix (n + m) (2 ^ n * l + i) (0 : ℕ → F) (n + k) = mix m l 0 k := fun k hk => by
      simp [mix, hk, Nat.testBit_two_pow_mul_add l hi]
    unfold Psi fExt eExt
    simp only [eqZ_congr' lo, eqZ_congr' hi', pw_congr _ lo, pw_congr _ hi', sum_eqZ_mix hi,
      sum_eqZ_mix hl, pw_mix hi, pw_mix hl]
    rw [mul_add, mul_sum]
    congr 1
    exact sum_congr rfl fun q _ => by rw [pow_add, pow_mul]; ring
  rw [pow_add, sum_blocks, sum_congr rfl fun l hl => sum_congr rfl fun i hi =>
    key l (mem_range.1 hl) i (mem_range.1 hi), sum_comm]
  simp only [sum_add_distrib, bv, pv, mul_sum]
  congr 1
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]

def fold (V : ValsA F) (R : ℕ → ℕ → ℕ → ℤ) (key l : ℕ) : F :=
  ∑ c ∈ range 69, ∑ h ∈ range 4, V.r ^ (64 * h) * V.wc c * (R key c (64 * h + l) : F)

theorem yq_eq (B : ValsB F) (V : ValsA F) (n q : ℕ) (R : ℕ → ℕ → ℕ → ℤ) (z : F)
    (hl : ∀ c < 69, ∀ h < 4, B.leaf q (leafCol n c h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : F) * z ^ (64 * i + k)) :
    B.yq V n q = pv n 6 (fold V R) z := by
  unfold ValsB.yq pv fold
  rw [sum_congr rfl fun c hc => sum_congr rfl fun h hh => by
    rw [hl c (mem_range.1 hc) h (mem_range.1 hh)], show 2 ^ 6 = 64 from rfl]
  generalize range 69 = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem batch_eq (V : ValsA F) (n : ℕ) (R : ℕ → ℕ → ℕ → ℤ) (eh : ℕ → F) :
    ∑ key ∈ range (2 ^ n), eh key * ∑ c ∈ range 69, V.wc c *
      ∑ u ∈ range 256, (R key c u : F) * V.r ^ u = bv n 6 (fold V R) eh V.r := by
  unfold bv fold
  refine sum_congr rfl fun key _ => ?_
  have e : ∀ c, ∑ u ∈ range 256, (R key c u : F) * V.r ^ u =
      ∑ h ∈ range 4, ∑ l ∈ range 64, (R key c (64 * h + l) : F) * V.r ^ (64 * h + l) :=
    fun c => sum_blocks 64 4 _
  rw [show 2 ^ 6 = 64 from rfl, sum_congr rfl fun c _ => by rw [e c]]
  generalize range 69 = I
  generalize range 4 = J
  generalize range 64 = L
  simp only [mul_sum, sum_mul]
  rw [sum_congr rfl fun c _ => sum_comm, sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [pow_add]; ring

theorem powers_eq (B : ValsB F) (q len a first : ℕ) (w : F)
    (hl : ∀ j, 0 < j → j < 2 ^ len → B.leaf q (first + j - 1) = w ^ j) :
    B.powers q len a first = pw len w (fun k => B.y (a + k)) := by
  rw [pw_eq_sum]
  refine sum_congr rfl fun j hj => ?_
  split
  · rename_i h; rw [h, pow_zero]
  · rename_i h; rw [hl j (by omega) (mem_range.1 hj)]

theorem xq_eq (B : ValsB F) {n : ℕ} (hn : Even n) (q : ℕ) (z : F)
    (hl : ∀ j < np n, B.leaf q (128 + j) = z ^ powExp n j) :
    B.xq n q = pw 6 z (fun k => B.y (n + k)) * pw n (z ^ 2 ^ 6) B.y := by
  obtain ⟨a, rfl⟩ := hn
  have ha : (a + a) / 2 = a := by omega
  have hp : 0 < 2 ^ a := by positivity
  unfold np powExp at hl
  unfold ValsB.xq
  rw [ha] at hl ⊢
  rw [powers_eq B q 3 _ 128 z fun j h0 h1 => by
      rw [show 128 + j - 1 = 128 + (j - 1) by omega, hl _ (by omega), if_pos (by omega),
        show j - 1 + 1 = j by omega],
    powers_eq B q 3 _ 135 (z ^ 2 ^ 3) fun j h0 h1 => by
      rw [show 135 + j - 1 = 128 + (j + 6) by omega, hl _ (by omega), if_neg (by omega),
        if_pos (by omega), Nat.add_sub_cancel, mul_comm, pow_mul],
    powers_eq B q a 0 142 (z ^ 2 ^ 6) fun j h0 h1 => by
      rw [show 142 + j - 1 = 128 + (j + 13) by omega, hl _ (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel, mul_comm, pow_mul],
    powers_eq B q a a _ ((z ^ 2 ^ 6) ^ 2 ^ a) fun j h0 h1 => by
      rw [show 142 + (2 ^ a - 1) + j - 1 = 128 + (j + 13 + (2 ^ a - 1)) by omega, hl _ (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show j + 13 + (2 ^ a - 1) - 13 - (2 ^ a - 1) = j by omega, mul_comm, pow_mul, pow_add,
        pow_mul],
    show pw 6 z (fun k => B.y (a + a + k)) = _ from pw_add 3 3 z _, pw_add a a]
  simp only [Nat.zero_add, Nat.add_assoc]
  ring

def fOf (θ : F) (f : ℕ → ℕ → ℕ → ℕ) (key l : ℕ) : F := ∑ v ∈ range 9, θ ^ v * (f v key l : F)

theorem check4_iff (B : ValsB F) (n : ℕ) (θ : F) (f : ℕ → ℕ → ℕ → ℕ) :
    B.Check4 n θ f ↔ B.f = fExt n 6 (fOf θ f) B.y := by
  have : ∑ l ∈ range 64, eqZ 6 (fun k => B.y (n + k)) l * ∑ v ∈ range 9, θ ^ v * B.lk n f l v =
      fExt n 6 (fOf θ f) B.y := by
    refine sum_congr rfl fun l _ => congrArg _ ?_
    simp only [ValsB.lk, fOf, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold ValsB.Check4
  rw [this]

theorem check2_iff (B : ValsB F) (V : ValsA F) {n : ℕ} (hn : Even n) (nq : ℕ)
    (R : ℕ → ℕ → ℕ → ℤ) (z : ℕ → F) (f : ℕ → ℕ → F) (eh : ℕ → F)
    (h1 : ∀ q < nq, ∀ c < 69, ∀ h < 4, B.leaf q (leafCol n c h) =
      ∑ i ∈ range (2 ^ n), ∑ k ∈ range 64, (R i c (64 * h + k) : F) * z q ^ (64 * i + k))
    (h2 : ∀ q < nq, ∀ j < np n, B.leaf q (128 + j) = z q ^ powExp n j)
    (hu : B.u = eExt n eh B.y) (hf : B.f = fExt n 6 f B.y) :
    B.Check2 V n nq ↔ rounds B.regStep (n + 6)
      (V.batch + ∑ q ∈ range nq, B.mu ^ (nq - q) * pv n 6 (fold V R) (z q)) =
        Psi n 6 nq f eh V.r B.mu z B.y := by
  unfold ValsB.Check2 Psi
  rw [hu, hf, sum_congr rfl fun q hq => by rw [yq_eq B V n q R (z q) (h1 q (mem_range.1 hq))],
    sum_congr (f := fun q => B.mu ^ (nq - q) * B.xq n q) rfl fun q hq => by
      rw [xq_eq B hn q (z q) (h2 q (mem_range.1 hq))]]
  rfl

def stepR (d : ℕ → F) (x c : F) : F := d 0 + x * (c - 2 * d 0 - d 1 + x * d 1)

theorem stepR_poly (d : ℕ → F) (c : F) : ∃ h : F[X], h.natDegree ≤ 2 ∧ h.eval 0 + h.eval 1 = c ∧
    ∀ x, stepR d x c = h.eval x :=
  ⟨C (d 0) + C (c - 2 * d 0 - d 1) * X + C (d 1) * X ^ 2, by compute_degree,
    by simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring,
    fun x => by simp only [stepR, eval_add, eval_mul, eval_C, eval_X, eval_pow]; ring⟩

theorem stepR_true {h : F[X]} (hd : h.natDegree ≤ 2) {d : ℕ → F} (h0 : d 0 = h.coeff 0)
    (h1 : d 1 = h.coeff 2) (x : F) : stepR d x (h.eval 0 + h.eval 1) = h.eval x := by
  have e : ∀ y, h.eval y = h.coeff 0 + h.coeff 1 * y + h.coeff 2 * y ^ 2 := fun y => by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd)]; simp [sum_range_succ]
  rw [stepR, h0, h1, e 0, e 1, e x]; ring

theorem pv_gap {n m : ℕ} (f g : ℕ → ℕ → F) {i l : ℕ} (hi : i < 2 ^ n) (hl : l < 2 ^ m)
    (hne : f i l ≠ g i l) : ∃ G : F[X], G ≠ 0 ∧ G.natDegree < 2 ^ m * 2 ^ n ∧
      ∀ z, G.eval z = pv n m f z - pv n m g z := by
  have hM : 0 < 2 ^ m := by positivity
  have hlt : 2 ^ m * i + l < 2 ^ m * 2 ^ n := by nlinarith
  refine ⟨∑ e ∈ range (2 ^ m * 2 ^ n), C (f (e / 2 ^ m) (e % 2 ^ m) - g (e / 2 ^ m) (e % 2 ^ m)) * X ^ e,
    fun h0 => hne ?_, ?_, fun z => ?_⟩
  · have := congrArg (fun P : F[X] => P.coeff (2 ^ m * i + l)) h0
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, sum_ite_eq,
      mem_range, hlt, if_true, coeff_zero] at this
    rwa [Nat.mul_add_div hM, Nat.mul_add_mod, Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl, add_zero,
      sub_eq_zero] at this
  · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := 2 ^ m * 2 ^ n - 1) _ _ fun e he =>
      (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 he; omega)) (by omega)
  · simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, pv, ← sum_sub_distrib]
    rw [sum_blocks]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    have hb' := mem_range.1 hb
    rw [Nat.mul_add_div hM, Nat.mul_add_mod, Nat.div_eq_of_lt hb', Nat.mod_eq_of_lt hb', add_zero]
    ring

theorem mu_gap (t : ℕ) (g₀ : F) (e : ℕ → F) {q : ℕ} (hq : q < t) (he : e q ≠ 0) :
    ∃ M : F[X], M ≠ 0 ∧ M.natDegree ≤ t ∧
      ∀ mu, M.eval mu = g₀ + ∑ j ∈ range t, mu ^ (t - j) * e j := by
  refine ⟨C g₀ + ∑ j ∈ range t, C (e j) * X ^ (t - j), fun h0 => he ?_, ?_, fun mu => ?_⟩
  · have := congrArg (fun P : F[X] => P.coeff (t - q)) h0
    simp only [coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
    rw [coeff_C, if_neg (by omega), zero_add, sum_eq_single q] at this
    · simpa using this
    · intro j hj hne
      have := mem_range.1 hj
      rw [if_neg (by omega), mul_zero]
    · intro h; exact absurd (mem_range.2 hq) h
  · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
  · simp only [eval_add, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    congr 1
    exact sum_congr rfl fun _ _ => mul_comm _ _

end Aggregate.Iop.Inner.FrontProof
