import Aggregate.Inner.Proof.RingCheck.Alg
open Aggregate.Iop.Decode Aggregate.Iop.Inner.FrontProof

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open Aggregate.Iop.Inner hiding Count Middle Filled IsClear linkAt link1 FrontAStmt LinkOneStmt LinkWeightStmt FrontLiveStmt LinesStmt
open Aggregate.Iop.Inner.FrontProof hiding coef gv tv Phi rhs mix mk
open scoped Classical

namespace Aggregate.Iop.Mod.FrontA

variable {s : Shape} {F : Type} [CommRing F]

theorem Phi_bool {n m j : ℕ} (hj : j < 2 ^ n) (hs : m ≤ 2 ^ n) (hE : (s.E + 1) / 2 ≤ 2 ^ n) (on i32 : F)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F) (r : F) :
    Phi s n m on i32 T Rs wR tf r (FrontProof.mix n j 0) =
      on * (eqZ n tf j * ringT (blk (T j)) (Rs j) (if j < m then 1 else 0) i32 wR r) +
        ∑ v ∈ range 11, gv s wR r (fun c => ev (Rs j c) r) v * ev (digit (blk (T j)) v) r -
        (if j < (s.E + 1) / 2 then wR ^ (7 + 2 * j) else 0) * ev (c1 (blk (T j))) r -
        (if j < s.E / 2 then wR ^ (7 + (2 * j + 1)) else 0) * ev (c2 (blk (T j))) r := by
  have hv : tv s n Rs wR r (FrontProof.mix n j 0) = gv s wR r (fun c => ev (Rs j c) r) :=
    funext fun v => sum_eqZ_mix hj _ _
  set V := FrontProof.mk wR tf r (FrontProof.mix n j 0) (gv s wR r fun c => ev (Rs j c) r) with hV
  have het : V.et n on = on * eqZ n tf j := congrArg (on * ·) (prod_congr rfl fun k hk => by
    have := mem_range.1 hk
    by_cases hb : j.testBit k <;> simp [hV, FrontProof.mk, FrontProof.mix, this, hb] <;> ring)
  have h1 : sw1 s V n = if j < (s.E + 1) / 2 then wR ^ (7 + 2 * j) else 0 := by
    rw [← sum_eqZ_lt hj hE fun k => wR ^ (7 + 2 * k)]
    exact sum_congr rfl fun k _ => by simp [hV, FrontProof.mk, ValsA.o, ValsA.e]
  have h2 : sw2 s V n = if j < s.E / 2 then wR ^ (7 + (2 * j + 1)) else 0 := by
    rw [← sum_eqZ_lt hj (by omega : s.E / 2 ≤ 2 ^ n) fun k => wR ^ (7 + (2 * k + 1))]
    exact sum_congr rfl fun k _ => by simp [hV, FrontProof.mk, ValsA.o, ValsA.e]
  have hsel : ∑ i ∈ range m, eqZ n V.xs i = ((if j < m then 1 else 0 : ℤ) : F) := by
    have := sum_eqZ_lt hj hs fun _ => (1 : F)
    simp only [one_mul] at this
    rw [show V.xs = FrontProof.mix n j 0 from rfl, this]; split <;> simp
  have hX : ∀ x, ∑ i ∈ range (2 ^ n), eqZ n V.xs i * ev (seg (blk (T i)) x) V.r =
      ev (seg (blk (T j)) x) r := fun x => sum_eqZ_mix hj _ _
  unfold Phi rhs
  rw [hv, ← hV, ls_sum, hsel, ← h1, ← h2]
  simp only [hX]
  generalize blk (T j) = L
  generalize (if j < m then 1 else 0 : ℤ) = σ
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
    show gv s wR r (fun c => ev (Rs j c) r) (11 + q) = _
    rw [gv_high _ _ _ (by omega)]
    unfold FrontProof.gv
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  have hv16 : V.v 16 = ∑ k ∈ range 6, wR ^ k * ev (Rs j (30 + k)) r := rfl
  have hv17 : V.v 17 = ev (Rs j 36) r := rfl
  have hvv : ∀ v, gv s wR r (fun c => ev (Rs j c) r) v = V.v v := fun _ => rfl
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
  simp [ws, sl, sh, ValsA.ws, het, hw]
  ring

theorem cube_numerator {n m : ℕ} (hs : m ≤ 2 ^ n) (hE : (s.E + 1) / 2 ≤ 2 ^ n) (on i32 : F)
    (T : ℕ → ℕ → BitVec 64) (Rs : ℕ → ℕ → ℕ → ℤ) (wR : F) (tf : ℕ → F) (r : F) :
    ∑ j ∈ range (2 ^ n), Phi s n m on i32 T Rs wR tf r (FrontProof.mix n j 0) =
      numerator s n m on i32 wR tf T Rs r := by
  have cutsum : ∀ (a : ℕ) (w e : ℕ → F), a ≤ 2 ^ n →
      ∑ j ∈ range (2 ^ n), (if j < a then w j else 0) * e j = ∑ j ∈ range a, w j * e j :=
    fun a w e ha => by
      obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le ha
      rw [hb, sum_range_add, sum_eq_zero (s := range b) fun x _ => by simp, add_zero]
      exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]
  have e1 : ∀ x, held (blk (T (2 * x / 2))) (2 * x) = c1 (blk (T x)) := fun x => by
    rw [held, if_pos (by omega), show 2 * x / 2 = x by omega]
  have e2 : ∀ x, held (blk (T ((2 * x + 1) / 2))) (2 * x + 1) = c2 (blk (T x)) :=
    fun x => by rw [held, if_neg (by omega), show (2 * x + 1) / 2 = x by omega]
  have e3 : ∀ j, ∑ v ∈ range 11, gv s wR r (fun c => ev (Rs j c) r) v *
      ev (digit (blk (T j)) v) r =
      ∑ i ∈ range 11, factorAt s wR r (Rs j) i * valueAt r (digit (blk (T j)) i) :=
    fun j => sum_congr rfl fun v hv => by rw [gv, if_pos (mem_range.1 hv)]; rfl
  rw [sum_congr rfl fun j hj => Phi_bool (mem_range.1 hj) hs hE on i32 T Rs wR tf r, numerator,
    sum_parity _ s.E]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, e1, e2, e3, ringAt_eq]
  rw [cutsum _ _ _ hE, cutsum _ _ _ (by omega : s.E / 2 ≤ 2 ^ n), sub_sub]
  rfl

end Aggregate.Iop.Mod.FrontA
