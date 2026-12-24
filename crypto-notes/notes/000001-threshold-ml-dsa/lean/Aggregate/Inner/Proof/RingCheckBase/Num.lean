import Aggregate.Inner.Proof.RingCheckBase.Alg
open Aggregate.Iop.Decode

open Finset Polynomial
open scoped Classical

namespace Aggregate.Iop.Inner.FrontProof

variable {F : Type} [CommRing F]

theorem ev_add (f g : ℕ → ℤ) (r : F) : ev (fun u => f u + g u) r = ev f r + ev g r := by
  simp [ev, add_mul, sum_add_distrib]

theorem ev_mul (k : ℤ) (f : ℕ → ℤ) (r : F) : ev (fun u => k * f u) r = k * ev f r := by
  simp [ev, mul_sum, mul_assoc]

theorem ev_const (k : ℤ) (r : F) : ev (fun _ => k) r = k * ∑ u ∈ range 256, r ^ u := by
  simp [ev, mul_sum]

theorem Z_eq (L : ℕ → BitVec 64) (m u : ℕ) : Z L m u = loD L m u + 1024 * hiD L m u := by
  simp only [Z, loD, hiD, bits, sum_range_succ, sum_range_zero, Nat.add_assoc]
  norm_num
  ring

theorem ev_Z (L : ℕ → BitVec 64) (m : ℕ) (r : F) :
    ev (Z L m) r = ev (loD L m) r + 1024 * ev (hiD L m) r := by
  have : Z L m = fun u => loD L m u + 1024 * hiD L m u := funext (Z_eq L m)
  rw [this, ev_add, ev_mul]; norm_num

theorem ev_c1 (L : ℕ → BitVec 64) (r : F) : ev (c1 L) r =
    ev (loD L 0) r + 64 * ev (Z L 1) r + (RX : F) * ev (Z L 2) r := by
  have : c1 L = fun u => (loD L 0 u + 64 * Z L 1 u) + RX * Z L 2 u := rfl
  rw [this, ev_add, ev_add, ev_mul, ev_mul]; norm_num

theorem ev_c2 (L : ℕ → BitVec 64) (r : F) : ev (c2 L) r =
    ev (hiD L 0) r + 64 * ev (Z L 3) r + (RX : F) * ev (Z L 4) r := by
  have : c2 L = fun u => (hiD L 0 u + 64 * Z L 3 u) + RX * Z L 4 u := rfl
  rw [this, ev_add, ev_add, ev_mul, ev_mul]; norm_num

def zc (L : ℕ → BitVec 64) (σ : ℤ) (m : ℕ) : ℕ → ℤ := fun u => Z L m u + -524091 * σ
def cc (L : ℕ → BitVec 64) : ℕ → ℤ := fun u => plane L 250 u + (8380417 - 1) * plane L 251 u

theorem ev_zc (L : ℕ → BitVec 64) (σ : ℤ) (m : ℕ) (r : F) : ev (zc L σ m) r =
    ev (loD L m) r + 1024 * ev (hiD L m) r - 524091 * σ * ∑ u ∈ range 256, r ^ u := by
  unfold zc; rw [ev_add, ev_Z, ev_const]; push_cast; ring

def ringT (L : ℕ → BitVec 64) (R : ℕ → ℕ → ℤ) (σ : ℤ) (i32 wR r : F) : F :=
  ∑ k ∈ range 6, wR ^ k * (∑ m ∈ range 5, ev (R (5 * k + m)) r * ev (zc L σ m) r +
    ev (R (30 + k)) r * ev (cc L) r - ev (fun u => yv L k u + σ) r * i32) +
    wR ^ 6 * (ev (R 36) r - ev (bits L 252 4) r)

def ringD (L : ℕ → BitVec 64) (R : ℕ → ℕ → ℤ) (σ : ℤ) (i32 : F) (k u : ℕ) : F :=
  if k < 6 then ∑ m ∈ range 5, (mulX 256 (R (5 * k + m)) (zc L σ m) u : F) +
    (mulX 256 (R (30 + k)) (cc L) u : F) - ((yv L k u + σ : ℤ) : F) * i32
  else (R 36 u : F) - (bits L 252 4 u : F)

theorem red_ev (f : ℕ → ℤ) : Red (fun r : F => ev f r) (fun u => (f u : F)) := Red.self _

theorem red_ringT (L : ℕ → BitVec 64) (R : ℕ → ℕ → ℤ) (σ : ℤ) (i32 wR : F) :
    Red (ringT L R σ i32 wR) (fun u => ∑ k ∈ range 7, wR ^ k * ringD L R σ i32 k u) := by
  refine ((Red.sum (range 6) fun k _ => (((Red.sum (range 5) fun m _ =>
    Red.mulX (R (5 * k + m)) (zc L σ m)).add (Red.mulX (R (30 + k)) (cc L))).sub
      ((red_ev fun u => yv L k u + σ).smul i32)).smul (wR ^ k)).add
    (((red_ev (R 36)).sub (red_ev (bits L 252 4))).smul (wR ^ 6))).congr (fun r => ?_) (fun u _ => ?_)
  · unfold ringT; simp only [mul_comm i32]
  · rw [sum_range_succ]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [ringD, if_pos (mem_range.1 hk), mul_comm i32]

def digestD (n : ℕ) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (k u : ℕ) : ℤ :=
  if k < 16 then ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11,
    mulX 256 (turn (Rs j) 37 k v) (digit (blk (T j)) v) u - c1 (blk (T k)) u
  else ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11,
    mulX 256 (turn (Rs j) 53 (k - 16) v) (digit (blk (T j)) v) u -
      c2 (blk (T (k - 16))) u

def coef (n s : ℕ) (on i32 : F) (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F)
    (u : ℕ) : F :=
  on * ∑ j ∈ range (2 ^ n), eqZ n tf j * ∑ k ∈ range 7,
      wR ^ k * ringD (blk (T j)) (Rs j) (if j < s then 1 else 0) i32 k u +
    ∑ k ∈ range 27, wR ^ (7 + k) * (digestD n T Rs k u : F)

theorem sum_eqZ_lt {n j a : ℕ} (hj : j < 2 ^ n) (ha : a ≤ 2 ^ n) (w : ℕ → F) :
    ∑ k ∈ range a, w k * eqZ n (mix n j 0) k = if j < a then w j else 0 := by
  rw [sum_congr rfl fun k hk => by rw [eqZ_mix hj ((mem_range.1 hk).trans_le ha)]]
  simp

theorem Phi_bool {n s j : ℕ} (hj : j < 2 ^ n) (hs : s ≤ 2 ^ n) (h16 : 16 ≤ 2 ^ n) (on i32 : F)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F) (r : F) :
    Phi n s on i32 T Rs wR tf r (mix n j 0) =
      on * (eqZ n tf j * ringT (blk (T j)) (Rs j) (if j < s then 1 else 0) i32 wR r) +
        ∑ v ∈ range 11, gv wR r (fun c => ev (Rs j c) r) v * ev (digit (blk (T j)) v) r -
        (if j < 16 then wR ^ (7 + j) else 0) * ev (c1 (blk (T j))) r -
        (if j < 11 then wR ^ (7 + (16 + j)) else 0) * ev (c2 (blk (T j))) r := by
  have hv : tv n Rs wR r (mix n j 0) = gv wR r (fun c => ev (Rs j c) r) :=
    funext fun v => sum_eqZ_mix hj _ _
  set V := mk wR tf r (mix n j 0) (gv wR r fun c => ev (Rs j c) r) with hV
  have het : V.et n on = on * eqZ n tf j := congrArg (on * ·) (prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    by_cases hb : j.testBit k <;> simp [hV, mk, mix, this, hb] <;> ring)
  have h1 : V.sw1 n = if j < 16 then wR ^ (7 + j) else 0 := by
    rw [← sum_eqZ_lt hj h16 fun k => wR ^ (7 + k)]
    exact sum_congr rfl fun k _ => by simp [hV, mk, ValsA.o, ValsA.e]
  have h2 : V.sw2 n = if j < 11 then wR ^ (7 + (16 + j)) else 0 := by
    rw [← sum_eqZ_lt hj (by omega : 11 ≤ 2 ^ n) fun k => wR ^ (7 + (16 + k))]
    exact sum_congr rfl fun k _ => by simp [hV, mk, ValsA.o, ValsA.e]
  have hsel : ∑ i ∈ range s, eqZ n V.xs i = ((if j < s then 1 else 0 : ℤ) : F) := by
    have := sum_eqZ_lt hj hs fun _ => (1 : F)
    simp only [one_mul] at this
    rw [show V.xs = mix n j 0 from rfl, this]; split <;> simp
  have hX : ∀ m, ∑ i ∈ range (2 ^ n), eqZ n V.xs i * ev (seg (blk (T i)) m) V.r =
      ev (seg (blk (T j)) m) r := fun m => sum_eqZ_mix hj _ _
  unfold Phi rhs
  rw [hv, ← hV, ls_sum, hsel, ← h1, ← h2]
  simp only [hX]
  generalize blk (T j) = L
  generalize (if j < s then 1 else 0 : ℤ) = σ
  have s0 : ∀ m < 5, seg L m = loD L m := fun m hm => funext fun u => by simp [seg, hm]
  have s5 : seg L 5 = cc L := rfl
  have s6 : seg L 6 = hc L := rfl
  have s7 : ∀ k < 6, seg L (7 + k) = yv L k := fun k hk => funext fun u => by
    unfold seg
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  have s13 : seg L 13 = bits L 252 4 := rfl
  have s14 : ∀ k, seg L (14 + k) = hiD L k := fun k => funext fun u => by
    unfold seg
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), Nat.add_sub_cancel_left]
  have d0 : ∀ m < 5, digit L m = loD L m := fun m hm => funext fun u => by
    simp [digit, hm]
  have d5 : ∀ m < 5, digit L (5 + m) = hiD L m := fun m hm => funext fun u => by
    unfold digit
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have d10 : digit L 10 = hc L := rfl
  have hy : ∀ k, ev (fun u => yv L k u + σ) r =
      ev (yv L k) r + σ * ∑ u ∈ range 256, r ^ u := fun k => by rw [ev_add, ev_const]
  have hv11 : ∀ q < 5, V.v (11 + q) = ∑ k ∈ range 6, wR ^ k * ev (Rs j (5 * k + q)) r := fun q hq => by
    show gv wR r (fun c => ev (Rs j c) r) (11 + q) = _
    unfold gv
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hv16 : V.v 16 = ∑ k ∈ range 6, wR ^ k * ev (Rs j (30 + k)) r := rfl
  have hv17 : V.v 17 = ev (Rs j 36) r := rfl
  have hvv : ∀ v, gv wR r (fun c => ev (Rs j c) r) v = V.v v := fun _ => rfl
  have hw : V.wR = wR := rfl
  have hr : V.r = r := rfl
  have hring : ringT L (Rs j) σ i32 wR r = ∑ q ∈ range 5, V.v (11 + q) * ev (zc L σ q) r +
      V.v 16 * ev (cc L) r - ∑ k ∈ range 6, wR ^ k * i32 * ev (fun u => yv L k u + σ) r +
      wR ^ 6 * (V.v 17 - ev (bits L 252 4) r) := by
    have e := fun q hq => hv11 q hq
    simp only [sum_range_succ (n := 4), sum_range_succ (n := 3), sum_range_succ (n := 2),
      sum_range_succ (n := 1), sum_range_one]
    rw [e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
      e 4 (by norm_num), hv16, hv17]
    simp only [ringT, sum_range_succ, sum_range_zero]
    ring
  rw [hring]
  clear_value V
  simp only [hvv, hy, ev_zc, ev_c1, ev_c2, ev_Z, hw, hr]
  generalize ∑ u ∈ range 256, r ^ u = S
  simp only [sum_range_succ, sum_range_zero]
  rw [show seg L 0 = _ from s0 0 (by norm_num),
    show seg L 1 = _ from s0 1 (by norm_num),
    show seg L 2 = _ from s0 2 (by norm_num),
    show seg L 3 = _ from s0 3 (by norm_num),
    show seg L 4 = _ from s0 4 (by norm_num),
    show seg L 7 = _ from s7 0 (by norm_num),
    show seg L 8 = _ from s7 1 (by norm_num),
    show seg L 9 = _ from s7 2 (by norm_num),
    show seg L 10 = _ from s7 3 (by norm_num),
    show seg L 11 = _ from s7 4 (by norm_num),
    show seg L 12 = _ from s7 5 (by norm_num),
    show seg L 14 = _ from s14 0,
    show seg L 15 = _ from s14 1,
    show seg L 16 = _ from s14 2,
    show seg L 17 = _ from s14 3,
    show seg L 18 = _ from s14 4,
    show digit L 0 = _ from d0 0 (by norm_num),
    show digit L 1 = _ from d0 1 (by norm_num),
    show digit L 2 = _ from d0 2 (by norm_num),
    show digit L 3 = _ from d0 3 (by norm_num),
    show digit L 4 = _ from d0 4 (by norm_num),
    show digit L 5 = _ from d5 0 (by norm_num),
    show digit L 6 = _ from d5 1 (by norm_num),
    show digit L 7 = _ from d5 2 (by norm_num),
    show digit L 8 = _ from d5 3 (by norm_num),
    show digit L 9 = _ from d5 4 (by norm_num),
    s5, s6, s13, d10]
  simp [ValsA.ws, ValsA.sl, ValsA.sh, het, hw]
  ring

theorem red_cube {n s : ℕ} (hs : s ≤ 2 ^ n) (h16 : 16 ≤ 2 ^ n) (on i32 : F)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F) :
    Red (fun r => ∑ j ∈ range (2 ^ n), Phi n s on i32 T Rs wR tf r (mix n j 0))
      (coef n s on i32 T Rs wR tf) := by
  have A := (Red.sum (range (2 ^ n)) fun j _ => (red_ringT (blk (T j)) (Rs j)
    (if j < s then 1 else 0) i32 wR).smul (eqZ n tf j)).smul on
  have B := Red.sum (range 16) fun k _ => ((Red.sum (range (2 ^ n)) fun j _ => Red.sum (range 11)
    fun v _ => Red.turn (F := F) (Rs j) 37 k v (digit (blk (T j)) v)).sub
      (red_ev (c1 (blk (T k))))).smul (wR ^ (7 + k))
  have Cc := Red.sum (range 11) fun k _ => ((Red.sum (range (2 ^ n)) fun j _ => Red.sum (range 11)
    fun v _ => Red.turn (F := F) (Rs j) 53 k v (digit (blk (T j)) v)).sub
      (red_ev (c2 (blk (T k))))).smul (wR ^ (7 + (16 + k)))
  have cutsum : ∀ (a : ℕ) (w e : ℕ → F), a ≤ 2 ^ n →
      ∑ j ∈ range (2 ^ n), (if j < a then w j else 0) * e j = ∑ j ∈ range a, w j * e j :=
    fun a w e ha => by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
      rw [hb, sum_range_add, sum_eq_zero (s := range b) fun x _ => by simp, add_zero]
      exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
  have swap : ∀ (a : ℕ) (w : ℕ → F) (G : ℕ → ℕ → ℕ → F) (e : ℕ → ℕ → F),
      ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11, (∑ k ∈ range a, w k * G j k v) * e j v =
        ∑ k ∈ range a, w k * ∑ j ∈ range (2 ^ n), ∑ v ∈ range 11, G j k v * e j v :=
    fun a w G e => by
      simp only [sum_mul, mul_sum]
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  refine (A.add (B.add Cc)).congr (fun r => ?_) (fun u _ => ?_)
  · rw [sum_congr rfl fun j hj => Phi_bool (mem_range.1 hj) hs h16 on i32 T Rs wR tf r]
    simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, mul_sub]
    rw [cutsum 16 _ _ h16, cutsum 11 _ _ (by omega), ← swap, ← swap,
      sum_congr rfl fun j _ => sum_congr rfl fun v hv => by
        rw [gv, if_pos (mem_range.1 hv), add_mul]]
    simp only [sum_add_distrib]
    ring
  · unfold coef
    rw [show range 27 = range (16 + 11) from rfl, sum_range_add]
    congr 2
    · exact sum_congr rfl fun k hk => by
        rw [digestD, if_pos (mem_range.1 hk)]; push_cast; rfl
    · exact sum_congr rfl fun k _ => by
        rw [digestD, if_neg (by omega), Nat.add_sub_cancel_left]; push_cast; rfl

end Aggregate.Iop.Inner.FrontProof
