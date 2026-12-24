import Aggregate.Inner.Proof.RingCheckBase.Lib
open Aggregate.Iop.Decode

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

variable {F : Type} [CommRing F]

def ev (f : ℕ → ℤ) (r : F) : F := ∑ u ∈ range 256, (f u : F) * r ^ u

def Red (f : F → F) (c : ℕ → F) : Prop :=
  ∃ Q : F[X], Q.natDegree ≤ 255 ∧ ∀ r, f r = ∑ u ∈ range 256, c u * r ^ u + (r ^ 256 + 1) * Q.eval r

namespace Red
variable {f g : F → F} {c d : ℕ → F}

theorem congr (h : Red f c) (hf : ∀ r, g r = f r) (hc : ∀ u < 256, d u = c u) : Red g d := by
  obtain ⟨Q, hQ, he⟩ := h
  refine ⟨Q, hQ, fun r => ?_⟩
  rw [hf, he]
  congr 1
  exact sum_congr rfl fun u hu => by rw [hc u (mem_range.1 hu)]

theorem add (h : Red f c) (h' : Red g d) : Red (fun r => f r + g r) (fun u => c u + d u) := by
  obtain ⟨Q, hQ, he⟩ := h
  obtain ⟨Q', hQ', he'⟩ := h'
  refine ⟨Q + Q', (natDegree_add_le _ _).trans (max_le hQ hQ'), fun r => ?_⟩
  simp only [he, he', add_mul, sum_add_distrib, eval_add]; ring

theorem smul (h : Red f c) (a : F) : Red (fun r => a * f r) (fun u => a * c u) := by
  obtain ⟨Q, hQ, he⟩ := h
  refine ⟨C a * Q, (natDegree_C_mul_le _ _).trans hQ, fun r => ?_⟩
  simp only [he, mul_assoc, ← mul_sum, eval_mul, eval_C]; ring

theorem sub (h : Red f c) (h' : Red g d) : Red (fun r => f r - g r) (fun u => c u - d u) :=
  (h.add (h'.smul (-1))).congr (fun _ => by ring) (fun _ _ => by ring)

theorem sum {ι : Type} (I : Finset ι) {G : ι → F → F} {e : ι → ℕ → F}
    (h : ∀ i ∈ I, Red (G i) (e i)) : Red (fun r => ∑ i ∈ I, G i r) (fun u => ∑ i ∈ I, e i u) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem self (c : ℕ → F) : Red (fun r => ∑ u ∈ range 256, c u * r ^ u) c := ⟨0, by simp, by simp⟩

theorem shift (g : ℕ → ℤ) {x : ℕ} (hx : x < 256) :
    Red (fun r : F => r ^ x * ev g r)
      (fun c => ((if x ≤ c then g (c - x) else -g (c + 256 - x) : ℤ) : F)) := by
  obtain ⟨a, ha⟩ : ∃ a, 256 = a + x := ⟨256 - x, by omega⟩
  refine ⟨∑ c ∈ range x, C (g (a + c) : F) * X ^ c, ?_, fun r => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_C_mul_X_pow_le _ _).trans ?_
    have := mem_range.1 hc; omega
  · have h1 : ev g r = ∑ v ∈ range a, (g v : F) * r ^ v +
        r ^ a * ∑ c ∈ range x, (g (a + c) : F) * r ^ c := by
      unfold ev; rw [ha, sum_range_add, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ => by ring
    have h2 : ∑ c ∈ range 256, ((if x ≤ c then g (c - x) else -g (c + 256 - x) : ℤ) : F) * r ^ c =
        -∑ c ∈ range x, (g (a + c) : F) * r ^ c + r ^ x * ∑ v ∈ range a, (g v : F) * r ^ v := by
      rw [show range 256 = range (x + a) by rw [ha, add_comm], sum_range_add, ← sum_neg_distrib,
        mul_sum]
      congr 1
      · refine sum_congr rfl fun c hc => ?_
        have := mem_range.1 hc
        rw [if_neg (by omega), show c + 256 - x = a + c by omega]; push_cast; ring
      · refine sum_congr rfl fun v _ => ?_
        rw [if_pos (by omega), Nat.add_sub_cancel_left]; ring
    have h3 : r ^ 256 = r ^ a * r ^ x := by rw [ha, pow_add]
    beta_reduce
    rw [h2, h1, h3]
    simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    ring

theorem mulX (f g : ℕ → ℤ) :
    Red (fun r : F => ev f r * ev g r) (fun u => (Decode.mulX 256 f g u : F)) := by
  refine (sum (range 256) fun x hx => (shift (F := F) g (mem_range.1 hx)).smul (f x : F)).congr
    (fun r => ?_) (fun u _ => ?_)
  · rw [show ev f r = ∑ u ∈ range 256, (f u : F) * r ^ u from rfl, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [Decode.mulX, Int.cast_sum, Int.cast_mul]

theorem wrap (M : ℕ) (f : ℕ → ℤ) (r : F) :
    ∑ u ∈ range (M + 1), ((if u = 0 then -f M else f (u - 1) : ℤ) : F) * r ^ u =
      r * ∑ u ∈ range M, (f u : F) * r ^ u - (f M : F) := by
  rw [sum_range_succ', mul_sum, sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun u _ => by simp; ring
  · simp

theorem turn (R : ℕ → ℕ → ℤ) (o k i : ℕ) (g : ℕ → ℤ) :
    Red (fun r : F => (if i ≤ k then ev (R (o + k - i)) r else r * ev (R (o + 16 + k - i)) r) * ev g r)
      (fun u => (Decode.mulX 256 (Decode.turn R o k i) g u : F)) := by
  by_cases h : i ≤ k
  · have e : Decode.turn R o k i = R (o + k - i) := by funext u; simp [Decode.turn, h]
    simpa only [h, if_true, e] using mulX (F := F) (R (o + k - i)) g
  · have e : ∀ r : F, r * ev (R (o + 16 + k - i)) r =
        ev (Decode.turn R o k i) r + (r ^ 256 + 1) * (R (o + 16 + k - i) 255 : F) := fun r => by
      have a1 : ev (R (o + 16 + k - i)) r = ∑ u ∈ range 255, (R (o + 16 + k - i) u : F) * r ^ u +
          (R (o + 16 + k - i) 255 : F) * r ^ 255 := sum_range_succ _ 255
      have a2 : ev (Decode.turn R o k i) r = r * ∑ u ∈ range 255, (R (o + 16 + k - i) u : F) * r ^ u -
          (R (o + 16 + k - i) 255 : F) := by
        have e : Decode.turn R o k i = fun u => if u = 0 then -R (o + 16 + k - i) 255
            else R (o + 16 + k - i) (u - 1) := funext fun u => by unfold Decode.turn; rw [if_neg h]
        rw [e]
        exact wrap 255 (R (o + 16 + k - i)) r
      rw [a1, a2]; ring
    obtain ⟨Q, hQ, he⟩ := mulX (F := F) (Decode.turn R o k i) g
    refine ⟨Q + C (R (o + 16 + k - i) 255 : F) * ∑ u ∈ range 256, C (g u : F) * X ^ u,
      (natDegree_add_le _ _).trans (max_le hQ ((natDegree_C_mul_le _ _).trans
        (natDegree_sum_le_of_forall_le _ _ fun u hu => (natDegree_C_mul_X_pow_le _ _).trans
          (by have := mem_range.1 hu; omega)))), fun r => ?_⟩
    have he' := he r
    beta_reduce at he' ⊢
    rw [if_neg h, e, add_mul, he']
    simp only [eval_add, eval_mul, eval_C, eval_finsetSum, eval_pow, eval_X]
    unfold ev; ring

theorem gap_aux [Nontrivial F] (M : ℕ) (c m : ℕ → F) (Q : F[X]) (hQ : Q.natDegree ≤ M) {u : ℕ}
    (hu : u < M + 1) (hc : c u ≠ 0) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ M + 1 + M ∧
      ∀ r, P.eval r = ∑ u ∈ range (M + 1), c u * r ^ u + (r ^ (M + 1) + 1) * Q.eval r -
        (r ^ (M + 1) + 1) * ∑ u ∈ range (M + 1), m u * r ^ u := by
  have hdeg : ∀ e : ℕ → F, (∑ u ∈ range (M + 1), C (e u) * X ^ u : F[X]).natDegree ≤ M := fun e =>
    natDegree_sum_le_of_forall_le _ _ fun u hu => (natDegree_C_mul_X_pow_le _ _).trans
      (by have := mem_range.1 hu; omega)
  have hmon : (X ^ (M + 1) + 1 : F[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : F) (Nat.succ_ne_zero M)
  have hnd : (X ^ (M + 1) + 1 : F[X]).natDegree = M + 1 := by
    simpa using natDegree_X_pow_add_C (n := M + 1) (r := (1 : F))
  refine ⟨∑ u ∈ range (M + 1), C (c u) * X ^ u +
    (X ^ (M + 1) + 1) * (Q - ∑ u ∈ range (M + 1), C (m u) * X ^ u), fun h0 => hc ?_, ?_, fun r => ?_⟩
  · have hdv : (X ^ (M + 1) + 1 : F[X]) ∣ ∑ u ∈ range (M + 1), C (c u) * X ^ u :=
      ⟨-(Q - ∑ u ∈ range (M + 1), C (m u) * X ^ u), by
        rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h0⟩
    have hz : (∑ u ∈ range (M + 1), C (c u) * X ^ u : F[X]) = 0 := by
      by_contra hn
      exact hmon.not_dvd_of_natDegree_lt hn (by rw [hnd]; exact Nat.lt_succ_of_le (hdeg c)) hdv
    have := congrArg (fun P : F[X] => P.coeff u) hz
    simpa [finsetSum_coeff, coeff_C_mul, coeff_X_pow, Nat.lt_succ_iff.1 hu] using this
  · refine (natDegree_add_le _ _).trans (max_le ((hdeg c).trans (by omega))
      (natDegree_mul_le.trans ?_))
    have := (natDegree_sub_le Q _).trans (max_le hQ (hdeg m))
    omega
  · simp only [eval_add, eval_mul, eval_sub, eval_C, eval_finsetSum, eval_pow, eval_X, eval_one]
    ring

theorem gap [Nontrivial F] (h : Red f c) {u : ℕ} (hu : u < 256) (hc : c u ≠ 0) (m : ℕ → F) :
    ∃ P : F[X], P ≠ 0 ∧ P.natDegree ≤ 511 ∧
      ∀ r, P.eval r = f r - (r ^ 256 + 1) * ∑ u ∈ range 256, m u * r ^ u := by
  obtain ⟨Q, hQ, he⟩ := h
  obtain ⟨P, h0, hd, hP⟩ := gap_aux 255 c m Q hQ hu hc
  exact ⟨P, h0, hd, fun r => by rw [he]; exact hP r⟩

end Red

def mk (wR : F) (tf : ℕ → F) (r : F) (xs v : ℕ → F) : ValsA F := ⟨wR, r, 0, tf, 0, xs, v, 0⟩

def rhs (V : ValsA F) (n s : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) : F :=
  ∑ l ∈ range 64, V.r ^ l * ∑ m ∈ range 19, V.ws n on i32 m * V.ls n T m l +
    V.et n on * (V.wR ^ 6 * V.v 17 - (∑ j ∈ range s, eqZ n V.xs j) * (∑ u ∈ range 256, V.r ^ u) *
      (524091 * ∑ p ∈ range 5, V.v (11 + p) + ∑ k ∈ range 6, V.wR ^ k * i32))

def gv (wR r : F) (E : ℕ → F) (v : ℕ) : F :=
  if v < 11 then
    ∑ k ∈ range 16, wR ^ (7 + k) * (if v ≤ k then E (37 + k - v) else r * E (37 + 16 + k - v)) +
      ∑ k ∈ range 11, wR ^ (7 + (16 + k)) * (if v ≤ k then E (53 + k - v) else r * E (53 + 16 + k - v))
  else if v < 16 then ∑ k ∈ range 6, wR ^ k * E (5 * k + (v - 11))
  else if v = 16 then ∑ k ∈ range 6, wR ^ k * E (30 + k)
  else if v = 17 then E 36 else 0

theorem oa_sum (V : ValsA F) (E : ℕ → F) {v : ℕ} (hv : v < 11) :
    ∑ c ∈ range 16, V.oa (c + v) * E (37 + c) = ∑ k ∈ range 16,
      V.wR ^ (7 + k) * (if v ≤ k then E (37 + k - v) else V.r * E (37 + 16 + k - v)) := by
  have : ∀ k, V.wR ^ (7 + k) = V.o k := fun _ => rfl
  simp only [this]
  interval_cases v <;> simp [sum_range_succ, ValsA.oa] <;> ring

theorem ob_sum (V : ValsA F) (E : ℕ → F) {v : ℕ} (hv : v < 11) :
    ∑ c ∈ range 16, V.ob (c + v) * E (53 + c) = ∑ k ∈ range 11,
      V.wR ^ (7 + (16 + k)) * (if v ≤ k then E (53 + k - v) else V.r * E (53 + 16 + k - v)) := by
  have : ∀ k, V.wR ^ (7 + k) = V.o k := fun _ => rfl
  simp only [this]
  interval_cases v <;> simp [sum_range_succ, ValsA.ob] <;> ring

theorem wc_sum (V : ValsA F) (E : ℕ → F) :
    ∑ c ∈ range 69, V.wc c * E c = ∑ v ∈ range 18, V.phi ^ v * gv V.wR V.r E v := by
  have a1 : ∑ c ∈ range 37, V.wc c * E c =
      ∑ v ∈ range 7, V.phi ^ (11 + v) * gv V.wR V.r E (11 + v) := by
    simp [sum_range_succ, ValsA.wc, gv]
    ring
  have a2 : ∑ c ∈ range 16, V.wc (37 + c) * E (37 + c) =
      ∑ v ∈ range 11, V.phi ^ v * ∑ c ∈ range 16, V.oa (c + v) * E (37 + c) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    have := mem_range.1 hc
    unfold ValsA.wc
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), sum_mul,
      Nat.add_sub_cancel_left]
    exact sum_congr rfl fun _ _ => by ring
  have a3 : ∑ c ∈ range 16, V.wc (37 + 16 + c) * E (37 + 16 + c) =
      ∑ v ∈ range 11, V.phi ^ v * ∑ c ∈ range 16, V.ob (c + v) * E (53 + c) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun c hc => ?_
    unfold ValsA.wc
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), sum_mul,
      show 37 + 16 + c - 53 = c by omega]
    exact sum_congr rfl fun _ _ => by ring
  rw [show range 69 = range (37 + 16 + 16) from rfl, sum_range_add, sum_range_add, a1, a2, a3,
    show range 18 = range (11 + 7) from rfl, sum_range_add, add_assoc, ← sum_add_distrib, add_comm]
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hv' := mem_range.1 hv
  rw [oa_sum V E hv', ob_sum V E hv', ← mul_add, gv, if_pos hv']

def tv (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : F) (p : ℕ → F) (v : ℕ) : F :=
  ∑ j ∈ range (2 ^ n), eqZ n p j * gv wR r (fun c => ev (Rs j c) r) v

def Phi (n s : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F)
    (r : F) (p : ℕ → F) : F := rhs (mk wR tf r p (tv n Rs wR r p)) n s on i32 T

theorem ls_sum (V : ValsA F) (n : ℕ) (T : ℕ → ℕ → BitVec 64) (w : ℕ → F) :
    ∑ l ∈ range 64, V.r ^ l * ∑ m ∈ range 19, w m * V.ls n T m l =
      ∑ m ∈ range 19, w m * ∑ j ∈ range (2 ^ n), eqZ n V.xs j * ev (seg (blk (T j)) m) V.r := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => ?_
  simp only [ValsA.ls, ValsA.e, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  unfold ev
  rw [show range 256 = range (64 + 64 + 64 + 64) from rfl, sum_range_add, sum_range_add, sum_range_add]
  simp only [sum_range_succ (n := 3), sum_range_succ (n := 2), sum_range_succ (n := 1),
    sum_range_one, mul_add, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  norm_num [pow_add]
  ring

theorem deg_tv (n : ℕ) (Rs : ℕ → ℕ → ℕ → ℤ) (wR r : F) (v : ℕ) :
    Deg 1 (fun p => tv n Rs wR r p v) := Deg.sum _ fun j _ => (Deg.eqZ n j).mul_const _

theorem deg_Phi {n s e : ℕ} {on i32 : F} (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F)
    (tf : ℕ → F) (r : F) (he : e = 1 ∨ on = 0) : Deg (e + 2) (Phi n s on i32 T Rs wR tf r) := by
  have het : Deg e (fun p => (mk wR tf r p (tv n Rs wR r p)).et n on) := by
    rcases he with rfl | rfl
    · have := (Deg.prod_affine n (fun k => 1 - tf k) (fun k => 2 * tf k - 1)).const_mul on
      refine fun p k => (this p k).imp fun h hh => ⟨hh.1, fun y => ?_⟩
      rw [← hh.2]
      exact congrArg (on * ·) (prod_congr rfl fun i _ => by simp only [mk]; ring)
    · simpa [ValsA.et] using Deg.const e (0 : F)
  have hv := deg_tv n Rs wR r
  have h1 : Deg 1 (fun p => (mk wR tf r p (tv n Rs wR r p)).sw1 n) :=
    Deg.sum _ fun k _ => ((Deg.eqZ n k).mul_const (r ^ (64 * 0))).const_mul (wR ^ (7 + k))
  have h2 : Deg 1 (fun p => (mk wR tf r p (tv n Rs wR r p)).sw2 n) :=
    Deg.sum _ fun k _ => ((Deg.eqZ n k).mul_const (r ^ (64 * 0))).const_mul (wR ^ (7 + (16 + k)))
  have hsl : ∀ i, Deg 1 (fun p => (mk wR tf r p (tv n Rs wR r p)).sl n i) := fun i => by
    rcases i with _ | _ | _ | _ | _ | i
    exacts [h1, h1.const_mul _, h1.const_mul _, h2.const_mul _, h2.const_mul _, Deg.const 1 0]
  have hsh : ∀ i, Deg 1 (fun p => (mk wR tf r p (tv n Rs wR r p)).sh n i) := fun i => by
    unfold ValsA.sh; split
    exacts [h2, (hsl i).const_mul _]
  have up : ∀ {G : (ℕ → F) → F}, Deg 1 G → Deg (e + 1) G := fun h => h.mono (by omega)
  have up' : ∀ {G : (ℕ → F) → F}, Deg e G → Deg (e + 1) G := fun h => h.mono (by omega)
  have hws : ∀ m, Deg (e + 1) (fun p => (mk wR tf r p (tv n Rs wR r p)).ws n on i32 m) := fun m => by
    unfold ValsA.ws
    split_ifs
    · exact ((het.mul (hv _)).add (up (hv _))).sub (up (hsl _))
    · exact het.mul (hv _)
    · exact up (hv _)
    · exact up' ((het.mul_const (wR ^ (m - 7))).mul_const i32).neg
    · exact up' (het.mul_const (wR ^ 6)).neg
    · exact (((het.const_mul _).mul (hv _)).add (up (hv _))).sub (up (hsh _))
  have e1 : Phi n s on i32 T Rs wR tf r = fun p =>
      (∑ m ∈ range 19, (mk wR tf r p (tv n Rs wR r p)).ws n on i32 m *
        ∑ j ∈ range (2 ^ n), eqZ n p j * ev (seg (blk (T j)) m) r) +
      (mk wR tf r p (tv n Rs wR r p)).et n on * (wR ^ 6 * tv n Rs wR r p 17 -
        (∑ j ∈ range s, eqZ n p j) * (∑ u ∈ range 256, r ^ u) *
        (524091 * ∑ q ∈ range 5, tv n Rs wR r p (11 + q) + ∑ k ∈ range 6, wR ^ k * i32)) := by
    funext p; unfold Phi rhs; rw [ls_sum]; rfl
  rw [e1]
  refine (Deg.sum _ fun m _ => (hws m).mul (e := 1)
    (Deg.sum _ fun j _ => (Deg.eqZ n j).mul_const _)).add (het.mul (e := 2) ?_)
  exact (((hv 17).const_mul _).mono (by norm_num)).sub
    (((Deg.sum _ fun j _ => Deg.eqZ n j).mul_const _).mul
      (((Deg.sum _ fun q _ => hv _).const_mul _).add (Deg.const 1 _)))

end Aggregate.Iop.Inner.FrontProof
