import SigningProofs.ClassDefinitions
/-! Weight sets; load_test_bound: rows in the exponent are integer equations; ntt_stage_iff: the stages give the ring equation and the ranges. -/
namespace EitherOrderSigning.RingIntegerLemmas
open Finset OneMessageSigner RoundingExtraction
/-- value of planes with weights l at bits b -/
def wsum (l : List ℤ) (b : ℕ → Bool) : ℤ := ∑ p ∈ range l.length, l.getD p 0 * (b p).toInt
def Reach (l : List ℤ) (lo hi : ℤ) : Prop := ∀ v, (∃ b, wsum l b = v) ↔ lo ≤ v ∧ v ≤ hi
theorem Reach.snoc {l lo hi} (h : Reach l lo hi) (a : ℤ) (c : |a| ≤ hi - lo + 1) : Reach (l ++ [a]) (lo + min a 0) (hi + max a 0) := by
  have e : ∀ b, wsum (l ++ [a]) b = wsum l b + a * (b l.length).toInt := fun b => by
    simp only [wsum, List.length_append, List.length_singleton, sum_range_succ]
    rw [sum_congr rfl fun p m => by rw [List.getD_append _ _ _ _ (mem_range.1 m)]]; simp
  have u : ∀ b t, wsum l (Function.update b l.length t) = wsum l b := fun b t =>
    sum_congr rfl fun p m => by rw [Function.update_of_ne (mem_range.1 m).ne]
  rw [abs_le] at c
  refine fun v => ⟨fun ⟨b, q⟩ => ?_, fun q => ?_⟩
  · have := (h _).1 ⟨b, rfl⟩; rw [e] at q; cases t : b l.length <;> simp [t] at q <;> omega
  · by_cases r : lo ≤ v ∧ v ≤ hi
    · obtain ⟨b, rfl⟩ := (h v).2 r; exact ⟨Function.update b l.length false, by simp [e, u]⟩
    · obtain ⟨b, s⟩ := (h (v - a)).2 (by omega); exact ⟨Function.update b l.length true, by simp [e, u, s]⟩
def bin (n : ℕ) : List ℤ := (List.range n).map (2 ^ ·)
theorem bin_reach (n) : Reach (bin n) 0 (2 ^ n - 1) := by
  induction n with
  | zero => intro v; simp [wsum, bin]; omega
  | succ n ih =>
    have p : (0 : ℤ) < 2 ^ n := by positivity
    have := ih.snoc (2 ^ n) (by rw [abs_of_pos p]; omega)
    rwa [min_eq_right p.le, max_eq_left p.le, show bin n ++ [2 ^ n] = bin (n + 1) by simp [bin, List.range_succ],
      show (2 : ℤ) ^ n - 1 + 2 ^ n = 2 ^ (n + 1) - 1 by ring] at this
def wr : List ℤ := bin 12 ++ [-4096]
def we : List ℤ := bin 12 ++ [1024] ++ [-5120]
/-- the sets are exact: no range row -/
theorem weights : Reach wr (-4096) 4095 ∧ Reach we (-5120) 5119 ∧ Reach (bin 10) 0 1023 ∧ Reach (bin 12) 0 4095 :=
  ⟨(bin_reach 12).snoc _ (by decide), ((bin_reach 12).snoc _ (by decide)).snoc _ (by decide), bin_reach 10, bin_reach 12⟩
/-- c quotient planes in two's complement -/
theorem quotient (c) : Reach (bin c ++ [-2 ^ c]) (-2 ^ c) (2 ^ c - 1) := by
  have p : (0 : ℤ) < 2 ^ c := by positivity
  simpa [min_eq_left (neg_nonpos.2 p.le), max_eq_right (neg_nonpos.2 p.le)] using (bin_reach c).snoc (-2 ^ c) (by rw [abs_neg, abs_of_pos p]; omega)

/-! load_test_bound -/
theorem digits (s : Fin 4 → ℤ) (h : ∀ o, |s o| < 2 ^ 32 - 1) (d : (2 ^ 128 - 1 : ℤ) ∣ ∑ o, 2 ^ (32 * o.val) * s o) : ∀ o, s o = 0 := by
  have a := abs_lt.1 (h 0); have b := abs_lt.1 (h 1); have c := abs_lt.1 (h 2); have e := abs_lt.1 (h 3)
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl] at d
  obtain ⟨k, d⟩ := d
  obtain rfl : k = 0 := by omega
  have : s 0 = 0 := by omega
  have : s 1 = 0 := by omega
  have : s 2 = 0 := by omega
  intro o; fin_cases o <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
/-- the load bound is needed: lane errors of 2^32 - 1 wrap -/
theorem digits_sharp : (2 ^ 128 - 1 : ℤ) ∣ ∑ o : Fin 4, 2 ^ (32 * o.val) * (2 ^ 32 - 1) := by decide +kernel
theorem load_bound {ι} (s : Finset ι) (t : ι → ℤ) (b : ι → Bool) :
    -∑ i ∈ s, max (-t i) 0 ≤ ∑ i ∈ s, t i * (b i).toInt ∧ ∑ i ∈ s, t i * (b i).toInt ≤ ∑ i ∈ s, max (t i) 0 :=
  ⟨by rw [← sum_neg_distrib]; exact sum_le_sum fun i _ => by cases b i <;> simp <;> omega,
   sum_le_sum fun i _ => by cases b i <;> simp⟩
section
variable {K ι : Type} [CommRing K] [CharP K 2] (x : Kˣ)
def leaf (e : ℤ) (b : Bool) : K := 1 + (b.toNat : K) * (((x ^ e : Kˣ) : K) + 1)
theorem leaf_prod (s : Finset ι) (e : ι → ℤ) (b : ι → Bool) : ∏ i ∈ s, leaf x (e i) (b i) = (x ^ ∑ i ∈ s, e i * (b i).toInt : Kˣ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    rw [prod_insert n, sum_insert n, ih, zpow_add, Units.val_mul]; congr 1
    cases b a <;> simp [leaf, add_left_comm (1 : K), CharTwo.add_self_eq_zero]
/-- L, R: the leaves of the two sides; T: table entries; the hypotheses are the load tests. -/
theorem load_test_bound (ord : orderOf x = 2 ^ 128 - 1) (L R : Finset ι) (T : ι → Fin 4 → ℤ) (b : ι → Bool)
    (pos : ∀ o, ∑ i ∈ L, max (T i o) 0 + ∑ i ∈ R, max (-T i o) 0 < 2 ^ 32 - 1)
    (neg : ∀ o, ∑ i ∈ L, max (-T i o) 0 + ∑ i ∈ R, max (T i o) 0 < 2 ^ 32 - 1) :
    ∏ i ∈ L, leaf x (∑ o, 2 ^ (32 * o.val) * T i o) (b i) = ∏ i ∈ R, leaf x (∑ o, 2 ^ (32 * o.val) * T i o) (b i) ↔
    ∀ o, ∑ i ∈ L, T i o * (b i).toInt = ∑ i ∈ R, T i o * (b i).toInt := by
  have e : ∀ s : Finset ι, ∑ i ∈ s, (∑ o, 2 ^ (32 * o.val) * T i o) * (b i).toInt = ∑ o : Fin 4, 2 ^ (32 * o.val) * ∑ i ∈ s, T i o * (b i).toInt :=
    fun s => by simp only [sum_mul, mul_sum, mul_assoc]; exact sum_comm
  rw [leaf_prod, leaf_prod, Units.val_inj, e, e]
  refine ⟨fun h o => ?_, fun h => by simp only [h]⟩
  have d := (zpow_eq_zpow_iff_modEq.1 h).dvd
  rw [ord, ← sum_sub_distrib] at d
  simp only [← mul_sub] at d
  refine (sub_eq_zero.1 (digits _ (fun o => ?_) (by simpa using d) o)).symm
  have := load_bound L (T · o) b; have := load_bound R (T · o) b; have := pos o; have := neg o
  rw [abs_lt]; omega
end

/-! ntt_stage_iff -/
abbrev H := Fin 16
def idx (h m : H) : N := (16 * h.val + m.val : ℕ)
theorem idx_val (h m) : (idx h m).val = 16 * h.val + m.val := ZMod.val_cast_of_lt (by omega)
def dv (n : N) : H := ⟨n.val / 16, by have := n.val_lt; omega⟩
def md (n : N) : H := ⟨n.val % 16, by omega⟩
theorem idx_dv (n) : idx (dv n) (md n) = n := by simp [idx, dv, md, Nat.div_add_mod]
theorem dv_idx (h m) : dv (idx h m) = h ∧ md (idx h m) = m := by
  constructor <;> ext <;> simp only [dv, md, idx_val] <;> omega
section
variable {F : Type} [Field F] {ψ : F} (hψ : ψ ^ 256 = -1) (two : (2 : F) ≠ 0)
theorem sum_idx (g : N → F) : ∑ n, g n = ∑ h, ∑ m, g (idx h m) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp ⟨fun p : H × H => idx p.1 p.2, fun n => (dv n, md n),
    fun p => Prod.ext (dv_idx ..).1 (dv_idx ..).2, idx_dv⟩]; rfl
/-- a(psi^(2e+1)) -/
def hat (ψ : F) (a : N → F) (e : ℕ) : F := ∑ n, a n * (ψ ^ (2 * e + 1)) ^ n.val
include hψ
theorem pw512 (a k : ℕ) : ψ ^ (a + 512 * k) = ψ ^ a := by
  rw [pow_add, pow_mul, show ψ ^ 512 = 1 by rw [show 512 = 256 * 2 from rfl, pow_mul, hψ]; ring]; ring
theorem hat_nm (a b : N → F) (e) : hat ψ (nm a b) e = hat ψ a e * hat ψ b e :=
  nm_ev _ (by rw [← pow_mul, show (2 * e + 1) * 256 = 256 + 512 * e by ring, pw512 hψ, hψ]) a b
include two
theorem orth (n n' : N) : ∑ h : H, ∑ s : H, (ψ ^ (2 * (h.val + 16 * s.val) + 1)) ^ n'.val * ψ⁻¹ ^ ((2 * (h.val + 16 * s.val) + 1) * n.val) =
    if n' = n then 256 else 0 := by
  have z : ψ ≠ 0 := fun e => by simp [e] at hψ
  set ρ := ψ ^ n'.val * ψ⁻¹ ^ n.val with hρ
  have e : ∀ k, (ψ ^ (2 * k + 1)) ^ n'.val * ψ⁻¹ ^ ((2 * k + 1) * n.val) = ρ * (ρ ^ 2) ^ k := fun k => by rw [hρ]; ring
  simp only [e]
  rw [sum_comm, show ∑ s : H, ∑ h : H, ρ * (ρ ^ 2) ^ (h.val + 16 * s.val) = ρ * ∑ k ∈ range 256, (ρ ^ 2) ^ k by
    rw [← Fin.sum_univ_eq_sum_range, mul_sum]; refine Eq.trans ?_ (sum_idx fun n : N => ρ * (ρ ^ 2) ^ n.val).symm
    simp only [idx_val, add_comm]]
  split
  · next q => rw [show ρ = 1 by rw [hρ, q, ← mul_pow, mul_inv_cancel₀ z, one_pow]]; simp
  · next q =>
    have o : orderOf ψ = 2 ^ (8 + 1) := orderOf_eq_prime_pow (fun c => two (by
      rw [show ψ ^ 2 ^ 8 = -1 from hψ] at c; linear_combination -c)) (by simpa using pw512 hψ 0 1)
    have r1 : ρ ^ 2 ≠ 1 := fun c => q (by
      have : ψ ^ (2 * n'.val) = ψ ^ (2 * n.val) := by
        rw [hρ, inv_pow, ← div_eq_mul_inv, div_pow, div_eq_one_iff_eq (by positivity), ← pow_mul, ← pow_mul] at c; simpa [mul_comm] using c
      have := pow_injOn_Iio_orderOf (by have := n'.val_lt; simp [o]; omega) (by have := n.val_lt; simp [o]; omega) this
      exact ZMod.val_injective _ (by omega))
    have r2 : (ρ ^ 2) ^ 256 = 1 := by
      have a := pw512 hψ 0 n'.val; have b := pw512 hψ 0 n.val
      rw [hρ, inv_pow, ← pow_mul, mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n'.val, mul_comm n.val]; simp_all
    rw [geom_sum_eq r1, r2]; simp
/-- mod q: given the first four stages, the fifth holds iff y = A x. z = psi^16, w = psi^32. -/
theorem ntt_stage_iff {I J : Type} [Fintype J] (A : I → J → N → F) (x : J → N → F) (y : I → N → F) (u r : J → H → H → F) (v u' : I → H → H → F)
    (s1 : ∀ j s m, ∑ h : H, ψ ^ (16 * (2 * s.val + 1) * h.val) * x j (idx h m) = u j s m)
    (s2 : ∀ j h s, ∑ m : H, ψ ^ ((2 * h.val + 1 + 32 * s.val) * m.val) * u j h m = r j h s)
    (s3 : ∀ i h s, ∑ j, hat ψ (A i j) (h.val + 16 * s.val) * 256⁻¹ * r j h s = v i h s)
    (s4 : ∀ i h m, ∑ s : H, ψ⁻¹ ^ (32 * s.val * m.val) * v i h s = u' i h m) :
    (∀ i s m, ∑ h : H, ψ⁻¹ ^ ((2 * h.val + 1) * m.val + 32 * h.val * s.val) * u' i h m = ψ ^ (16 * s.val) * y i (idx s m)) ↔
    ∀ i n, y i n = ∑ j, nm (A i j) (x j) n := by
  have z : ψ ≠ 0 := fun e => by simp [e] at hψ
  have hi : ψ⁻¹ ^ 256 = -1 := by rw [inv_pow, hψ]; norm_num
  have n256 : (256 : F) ≠ 0 := by rw [show (256 : F) = 2 ^ 8 by norm_num]; exact pow_ne_zero _ two
  have a : ∀ j h s, r j h s = hat ψ (x j) (h.val + 16 * s.val) := fun j h s => by
    rw [← s2, hat, sum_idx, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [← s1, mul_sum]
    refine sum_congr rfl fun h' _ => ?_
    rw [idx_val, ← pow_mul, show (2 * (h.val + 16 * s.val) + 1) * (16 * h'.val + m.val) =
      ((2 * h.val + 1 + 32 * s.val) * m.val + 16 * (2 * h.val + 1) * h'.val) + 512 * (s.val * h'.val) by ring, pw512 hψ]; ring
  have b : ∀ i h s, v i h s = 256⁻¹ * hat ψ (fun n => ∑ j, nm (A i j) (x j) n) (h.val + 16 * s.val) := fun i h s => by
    rw [← s3, hat]; simp only [sum_mul]; rw [sum_comm, mul_sum]
    exact sum_congr rfl fun j _ => by rw [a, ← hat, hat_nm hψ]; ring
  have c : ∀ i s m, ∑ h : H, ψ⁻¹ ^ ((2 * h.val + 1) * m.val + 32 * h.val * s.val) * u' i h m =
      ψ ^ (16 * s.val) * ∑ j, nm (A i j) (x j) (idx s m) := fun i s m => by
    simp only [← s4, b]
    generalize eg : (fun n => ∑ j, nm (A i j) (x j) n) = g
    have : g (idx s m) = 256⁻¹ * ∑ n, g n * if n = idx s m then 256 else 0 := by simp; field_simp
    rw [congrFun eg, this]
    simp only [← orth hψ two, hat, mul_sum]
    rw [sum_comm (s := (univ : Finset N))]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm (s := (univ : Finset N))]
    refine sum_congr rfl fun s' _ => sum_congr rfl fun n _ => ?_
    rw [idx_val, show (2 * (h.val + 16 * s'.val) + 1) * (16 * s.val + m.val) =
      (16 * s.val + (((2 * h.val + 1) * m.val + 32 * h.val * s.val) + 32 * s'.val * m.val)) + 512 * (s.val * s'.val) by ring, pw512 hi,
      pow_add _ (16 * s.val), pow_add _ (_ + _), inv_pow _ (16 * s.val)]
    have := pow_ne_zero (16 * s.val) z
    field_simp
  simp only [c]
  exact ⟨fun h i n => by rw [← idx_dv n]; exact (mul_left_cancel₀ (pow_ne_zero _ z) (h ..)).symm, fun h i s m => by rw [h]⟩
end
instance : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩
/-- sum of centred table entries times bits -/
def tsum {ι} [Fintype ι] (a : ι → Fq) (w : List ℤ) (b : ι → ℕ → Bool) : ℤ :=
  ∑ i, ∑ p ∈ range w.length, (a i * (w.getD p 0 : ℤ)).valMinAbs * (b i p).toInt
theorem tsum_cast {ι} [Fintype ι] (a w) (b : ι → ℕ → Bool) : (tsum a w b : Fq) = ∑ i, a i * (wsum w (b i) : ℤ) := by
  simp [tsum, wsum, mul_sum, mul_assoc]
theorem wsum_map (c : ℤ) (l b) : wsum (l.map (c * ·)) b = c * wsum l b := by
  simp only [wsum, List.length_map, mul_sum]
  exact sum_congr rfl fun p m => by simp [List.getD_eq_getElem?_getD, mem_range.1 m, mul_assoc]
abbrev Pl (k : ℕ) := Fin k → H → H → ℕ → Bool
/-- all planes of one copy; quotients are any integers -/
structure Planes where
  (r u rh : Pl 7)
  (vh u' t1 h e : Pl 8)
structure Stages (A : Mat) (ψ : Fq) (B : Planes) : Prop where
  s1 : ∀ j s m, ∃ k, tsum (fun h : H => ψ ^ (16 * (2 * s.val + 1) * h.val)) wr (B.r j · m) = wsum (bin 23) (B.u j s m) + 8380417 * k
  s2 : ∀ j h s, ∃ k, tsum (fun m : H => ψ ^ ((2 * h.val + 1 + 32 * s.val) * m.val)) (bin 23) (B.u j h) = wsum (bin 23) (B.rh j h s) + 8380417 * k
  s3 : ∀ i h s, ∃ k, tsum (fun j => hat ψ (A i j) (h.val + 16 * s.val) * 256⁻¹) (bin 23) (B.rh · h s) = wsum (bin 23) (B.vh i h s) + 8380417 * k
  s4 : ∀ i h m, ∃ k, tsum (fun s : H => ψ⁻¹ ^ (32 * s.val * m.val)) (bin 23) (B.vh i h) = wsum (bin 23) (B.u' i h m) + 8380417 * k
  s5 : ∀ i s m, ∃ k, let o w b := tsum (fun _ : Unit => ψ ^ (16 * s.val)) w fun _ => b
    tsum (fun h : H => ψ⁻¹ ^ ((2 * h.val + 1) * m.val + 32 * h.val * s.val)) (bin 23) (B.u' i · m) =
    o ((bin 10).map (8192 * ·)) (B.t1 i s m) + o ((bin 12).map (-2048 * ·)) (B.h i s m) + o we (B.e i s m) + 8380417 * k
def rd {k} (w : List ℤ) (b : Pl k) : Vec k ℤ := fun p => wsum w (b p.1 (dv p.2) (md p.2))
def rdF (n : ℕ) (b : Pl 8) : Vec 8 (Fin (2 ^ n)) := fun p => ⟨(rd (bin n) b p).toNat, by
  have := (bin_reach n _).1 ⟨_, (rfl : _ = rd (bin n) b p)⟩; zify; omega⟩
/-- the stage equations, for ANY bits, give the ring equation and the ranges of the relation -/
theorem stages_link {A ψ B} (hψ : ψ ^ 256 = -1) (h : Stages A ψ B) :
    (clsOne A).lift (rdF 10 B.t1) = (clsOne A).up (rdF 12 B.h) + (clsOne A).f (rd wr B.r, -rd we B.e) ∧ (clsOne A).P (rd wr B.r, -rd we B.e) = true := by
  have q : ∀ {a b k : ℤ}, a = b + 8380417 * k → (a : Fq) = b := fun e => by
    rw [e]; push_cast; rw [show (8380417 : Fq) = 0 from ZMod.natCast_self 8380417]; ring
  have := (ntt_stage_iff hψ (by decide) A (fun j n => (rd wr B.r (j, n) : ℤ))
    (fun i n => (8192 * rd (bin 10) B.t1 (i, n) + -2048 * rd (bin 12) B.h (i, n) + rd we B.e (i, n) : ℤ)) _ _ _ _
    (fun j s m => by simpa only [tsum_cast, rd, dv_idx] using q (h.s1 j s m).choose_spec)
    (fun j s m => by simpa only [tsum_cast] using q (h.s2 j s m).choose_spec)
    (fun j s m => by simpa only [tsum_cast] using q (h.s3 j s m).choose_spec)
    (fun j s m => by simpa only [tsum_cast] using q (h.s4 j s m).choose_spec)).1 fun j s m => by
      have := q (h.s5 j s m).choose_spec
      simpa only [tsum_cast, rd, dv_idx, Int.cast_add, wsum_map, Fintype.sum_unique, ← mul_add] using this
  refine ⟨funext fun p => ?_, decide_eq_true ⟨fun p => (weights.1 _).1 ⟨_, rfl⟩, fun p => by rw [neg_neg]; exact (weights.2.1 _).1 ⟨_, rfl⟩⟩⟩
  have e : ∀ n b, ((rdF n b p).val : ℤ) = rd (bin n) b p := fun n b => Int.toNat_of_nonneg ((bin_reach n _).1 ⟨_, rfl⟩).1
  show scale 8192 (rdF 10 B.t1) p = scale 2048 (rdF 12 B.h) p + (Av A (rd wr B.r) p + mq (-rd we B.e) p)
  simp only [scale, mq, e, Av, ← this p.1 p.2, Pi.neg_apply]; push_cast; ring
theorem psi : (1753 : Fq) ^ 256 = -1 := by decide +kernel
theorem res (v : Fq) : ∃ b, ((wsum (bin 23) b : ℤ) : Fq) = v :=
  let ⟨b, e⟩ := (bin_reach 23 v.val).2 (by have := v.val_lt; omega); ⟨b, by rw [e]; simp⟩
theorem lift {a b : ℤ} (e : (a : Fq) = b) : ∃ k, a = b + 8380417 * k :=
  let ⟨k, h⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub b a 8380417).1 e.symm; ⟨k, by push_cast at h; omega⟩
/-- conversely, bits for r, t1, h and e' that meet the ring equation extend to bits that meet the stages -/
theorem stages_fill {A ψ} (hψ : ψ ^ 256 = -1) (r : Pl 7) (t1 h e : Pl 8)
    (eq : (clsOne A).lift (rdF 10 t1) = (clsOne A).up (rdF 12 h) + (clsOne A).f (rd wr r, -rd we e)) : ∃ u rh vh u', Stages A ψ ⟨r, u, rh, vh, u', t1, h, e⟩ := by
  choose b hb using res
  let x j n : Fq := (rd wr r (j, n) : ℤ)
  let U j (s m : H) := ∑ g : H, ψ ^ (16 * (2 * s.val + 1) * g.val) * x j (idx g m)
  let R j (g s : H) := ∑ m : H, ψ ^ ((2 * g.val + 1 + 32 * s.val) * m.val) * U j g m
  let V i (g s : H) := ∑ j, hat ψ (A i j) (g.val + 16 * s.val) * 256⁻¹ * R j g s
  refine ⟨fun j s m => b (U j s m), fun j g s => b (R j g s), fun i g s => b (V i g s), fun i g m => b (∑ s : H, ψ⁻¹ ^ (32 * s.val * m.val) * V i g s),
    fun j s m => lift ?_, fun j g s => lift ?_, fun i g s => lift ?_, fun i g m => lift ?_, fun i s m => lift ?_⟩
  · simp only [tsum_cast, hb, U, x, rd, dv_idx]
  · simp only [tsum_cast, hb, R]
  · simp only [tsum_cast, hb, V]
  · simp only [tsum_cast, hb]
  · have := (ntt_stage_iff hψ (by decide) A x (fun i n => (8192 * rd (bin 10) t1 (i, n) + -2048 * rd (bin 12) h (i, n) + rd we e (i, n) : ℤ)) U R V _
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)).2 (fun i n => by
        have c : ∀ n b p, ((rdF n b p).val : ℤ) = rd (bin n) b p := fun n b p => Int.toNat_of_nonneg ((bin_reach n _).1 ⟨_, rfl⟩).1
        have : scale 8192 (rdF 10 t1) (i, n) = scale 2048 (rdF 12 h) (i, n) + (Av A (rd wr r) (i, n) + mq (-rd we e) (i, n)) := congrFun eq (i, n)
        simp only [scale, mq, c, Av, Pi.neg_apply] at this; push_cast at this ⊢; linear_combination this) i s m
    simpa only [tsum_cast, hb, rd, dv_idx, Int.cast_add, wsum_map, Fintype.sum_unique, ← mul_add] using this
/-- completeness of a stage: under the load range test a residue and a quotient exist -/
theorem fill (c : ℕ) (S : ℤ) (h : -8380417 * 2 ^ c ≤ S ∧ S < 8380417 * 2 ^ c) :
    ∃ b k, S = wsum (bin 23) b + 8380417 * wsum (bin c ++ [-2 ^ c]) k := by
  obtain ⟨b, e⟩ := (bin_reach 23 (S % 8380417)).2 (by omega)
  obtain ⟨k, f⟩ := (quotient c (S / 8380417)).2 (by omega)
  exact ⟨b, k, by omega⟩
end EitherOrderSigning.RingIntegerLemmas
#print axioms EitherOrderSigning.RingIntegerLemmas.weights
#print axioms EitherOrderSigning.RingIntegerLemmas.load_test_bound
#print axioms EitherOrderSigning.RingIntegerLemmas.digits_sharp
#print axioms EitherOrderSigning.RingIntegerLemmas.ntt_stage_iff
#print axioms EitherOrderSigning.RingIntegerLemmas.stages_link
#print axioms EitherOrderSigning.RingIntegerLemmas.stages_fill
#print axioms EitherOrderSigning.RingIntegerLemmas.fill
#print axioms EitherOrderSigning.RingIntegerLemmas.psi
