import Refine.Nunatak.Proof.Check.Lanes
import Refine.Nunatak.Proof.Check.Middle
import Refine.Nunatak.Proof.Check.Parts
/-! # The model's vectors, as the code folds them -/
noncomputable section
namespace Refine.Nunatak.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Refine.Mldsa Finset
open _root_.Nunatak.Engine.Check (rel width blocks count offset vecAt IsNode lag ext takeAt block least before)

variable {F B : Type} {fi : nunatak.field.Field F B} {R : Reading F B}
open _root_.Nunatak.Engine.Check (fold₁ pt lanes value nodeAt sum_Icc_one takeAt_congr vecAt_two vecAt_zero width_pos
  len_vecAt before_le_width le_mul_blocks len_le_width)

variable {pr : List ℕ} {C : Coins R} {first : Bool} {t : List B}
theorem levels_val : nunatak.params.LEVELS.val = 5 := by simp [nunatak.params.LEVELS]
theorem ended_spec : nunatak.proof.ENDED ⦃ i => i.val = 6 ⦄ := by
  have := levels_val
  unfold nunatak.proof.ENDED
  step as ⟨i, h⟩
  omega
theorem vec_zero (k e : ℕ) (h : (vec first pr t C k).2 ≤ e) : (vec first pr t C k).1 e = 0 := vecAt_zero _ _ _ _ _ _ k e h
theorem vec_next (k : ℕ) : vec first pr t C (k + 2) = (Nunatak.Engine.Check.fold R.nd (width pr.sum (k + 1))
    (blocks (vec first pr t C (k + 1)).2 (width pr.sum (k + 1))) (vec first pr t C (k + 1)).1 (pt C.pts (k + 1)),
    blocks (vec first pr t C (k + 1)).2 (width pr.sum (k + 1))) := rfl
theorem vec_len (f f' : Bool) (t' : List B) (k : ℕ) : (vec f pr t C k).2 = (vec f' pr t' C k).2 := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k _ ih => rw [vec_next, vec_next, ih]
theorem blocks_le {n L : ℕ} (h : 1 ≤ L) : blocks n L ≤ max n 1 := by
  unfold blocks
  refine Nat.div_le_of_le_mul ?_
  have := le_max_right n 1
  nlinarith [Nat.sub_add_cancel (show 1 ≤ max n 1 + L by omega)]
theorem vec_le (h : pr.sum ≤ 2 ^ 24) (k : ℕ) : (vec first pr t C k).2 ≤ 2 ^ 24 := by
  induction k using Nat.twoStepInduction with
  | zero => exact Nat.zero_le _
  | one => exact h
  | more k _ ih => rw [vec_next]; exact (blocks_le (width_pos _ _)).trans (max_le ih (by norm_num))
theorem blocks_last : blocks (vec first pr t C 4).2 (width pr.sum 4) = 1 := by
  have a : (vec first pr t C 4).2 ≤ width pr.sum 4 := len_le_width ..
  have b := width_pos pr.sum 4
  unfold blocks
  exact Nat.div_eq_of_lt_le (by omega) (by omega)
theorem block_lt {L b y e : ℕ} (hy : y ∈ Icc 1 L) (he : e < b) : (y - 1) * b + e < L * b := by
  obtain ⟨a, c⟩ := mem_Icc.1 hy
  calc (y - 1) * b + e < (y - 1) * b + b := by omega
    _ = (y - 1 + 1) * b := by ring
    _ ≤ L * b := Nat.mul_le_mul_right _ (by omega)
theorem block_congr {g U : ℕ → R.E} {L b e : ℕ} (h : ∀ j < L * b, g j = U j) (he : e < b) (z : R.E) :
    takeAt R.nd 1 L (block g b e) z = takeAt R.nd 1 L (block U b e) z :=
  takeAt_congr _ _ _ (fun _ hy => h _ (block_lt hy he)) z
/-- The fold at a basis of L nodes. -/
theorem fold_eq {c : List F} {g U : ℕ → R.E} {L b : ℕ} {z : R.E} (hc : Held R c L fun x => lag R.nd 1 L (1 + x) z)
    (h : ∀ j < L * b, g j = U j) {i : ℕ} (hi : i < b) :
    ∑ k ∈ range L, rd R c k * g (k * b + i) = Nunatak.Engine.Check.fold R.nd L b U z i := by
  unfold Nunatak.Engine.Check.fold
  rw [if_pos hi, ← block_congr h hi, takeAt, sum_Icc_one]
  exact sum_congr rfl fun k hk => by rw [hc.2.2 k (mem_range.1 hk), add_comm k 1]; simp [block]
theorem wide_at {l : List B} {n x i : ℕ} (w : Wide (R := R) l t n) (hx : x < 16) (hi : i < stride n) :
    tab R l (x * stride n + i) = if i < n then tab R t (x * n + i) else 0 := by
  rw [w.2.2 _ (by nlinarith), widened, Nat.mul_add_mod_of_lt hi, Nat.add_comm (x * _) i,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
/-- The lanes at the first point. -/
theorem laneForm_eq {l : List B} {a : List F} {n : ℕ} {z : R.E} (w : Wide (R := R) l t n) (ha : Held R a 16 (lanesAt z)) {i : ℕ}
    (hi : i < stride n) : laneForm R l a (stride n) i = fold₁ R.φ R.nd n (fun _ => 1) (tab R t) z i := by
  unfold laneForm fold₁
  split
  · rename_i h
    rw [one_mul, takeAt, sum_Icc_one]
    refine sum_congr rfl fun y hy => ?_
    rw [wide_at w (mem_range.1 hy) hi, if_pos h, ha.2.2 y (mem_range.1 hy)]; rfl
  · rename_i h
    exact sum_eq_zero fun y hy => by rw [wide_at w (mem_range.1 hy) hi, if_neg h, map_zero, mul_zero]
theorem rel_lt : ∀ {pr : List ℕ} {s : ℕ}, s < pr.sum → rel pr s < pr.length
  | [], _, h => by simp at h
  | a :: pr, s, h => by
    unfold rel
    split
    · simp
    · have := rel_lt (pr := pr) (s := s - a) (by simp at h; omega)
      simp; omega
theorem Held.pad {v r : List F} {m n : ℕ} {U : ℕ → R.E} (h : Held R v m U) (z : ∀ e, m ≤ e → U e = 0)
    (p : Held R r n (rd R v)) : Held R r n U := p.congr fun i _ => by
  by_cases x : i < m
  · exact h.2.2 i x
  · rw [rd_past (by rw [h.1]; omega), z i (by omega)]
theorem Held.cons {l : List F} {x : F} {U : ℕ → R.E} {n : ℕ} (h : Held R l n U) (w : R.wf x) :
    Held R (x :: l) (n + 1) (ext (R.val x) U) := ⟨by simp [h.1], .cons w h.2.1, fun i hi => by
  rw [rd_cons]; unfold Nunatak.Engine.Check.ext
  split
  exacts [rfl, h.2.2 _ (by omega)]⟩
theorem blocks_at {n : ℕ} (v : alloc.vec.Vec Usize) (h : nats v.val = widths n) (i : Usize) (hi : i.val < 4) :
    alloc.vec.Vec.index_usize v i ⦃ l => l.val = width n (i.val + 1) ⦄ := by
  have l : v.val.length = 4 := by simpa [nats, widths] using congrArg List.length h
  step as ⟨x, hx⟩
  have := congrArg (·[i.val]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < v.val.length by omega), ← hx] at this
  obtain ⟨k, hk⟩ : ∃ k, i.val = k := ⟨_, rfl⟩
  rw [hk] at hi this ⊢
  interval_cases k <;> simpa [widths] using this
theorem sent_at {n : ℕ} (v : alloc.vec.Vec Usize) (h : nats v.val = (List.range 5).map (count n)) (i : Usize) (hi : i.val < 5) :
    alloc.vec.Vec.index_usize v i ⦃ l => l.val = count n i.val ⦄ := by
  have l : v.val.length = 5 := by simpa [nats] using congrArg List.length h
  step as ⟨x, hx⟩
  have := congrArg (·[i.val]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show i.val < v.val.length by omega), ← hx] at this
  simpa [List.getElem?_range hi] using this
theorem count_le {n : ℕ} (h : n ≤ 2 ^ 24) {k : ℕ} (hk : k < 5) : count n k ≤ 128 := by
  unfold count
  split_ifs with a b
  · norm_num
  · have := width_le h (k := 4) (by norm_num) le_rfl; omega
  · have := width_le h (k := k) (by omega) (by omega); omega

variable (L : Laws fi R)
include L
/-- The basis of l nodes from node 1. -/
theorem basis_one (l : Usize) (pos : 1 ≤ l.val) (hl : l.val ≤ 64) (z : F) (w : R.wf z) :
    nunatak.proof.basis fi 1#u32 (UScalar.cast .U32 l) z ⦃ r => Held R r.val l.val fun x => lag R.nd 1 l.val (1 + x) (R.val z) ⦄ := by
  have e : (UScalar.cast .U32 l).val = l.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  refine spec_mono (basis_spec L 1#u32 _ z (by rw [e]; exact pos) (by omega) w) fun r h => ?_
  rw [e] at h
  simpa [Nat.sub_add_cancel pos] using h
theorem basis_lanes (z : F) (w : R.wf z) : nunatak.proof.basis fi 1#u32 (UScalar.cast .U32 nunatak.params.LANES) z ⦃ r =>
    Held R r.val 16 (lanesAt (R.val z)) ⦄ := by
  refine spec_mono (basis_one L _ (by simp [nunatak.params.LANES]) (by simp [nunatak.params.LANES]) z w) fun r h => ?_
  simp only [nunatak.params.LANES] at h
  exact Held.congr h fun i _ => by rw [add_comm]; rfl
/-- V₁'s vector of level 1, from the table. -/
theorem weigh_vec (v : Slice F) (p : Slice U32) (ω : Slice F) {l : List B} {a : List F} (hp : nats p.val = pr)
    (cap : Capped pr) (hω : Held R ω.val pr.length C.w) (w : Wide (R := R) l t pr.sum) (ha : Held R a 16 (lanesAt (C.pts 0)))
    (hv : Held R v.val (stride pr.sum) (laneForm R l a (stride pr.sum))) :
    nunatak.proof.weigh fi v p ω ⦃ r => Held R r.val (stride pr.sum) (vec true pr t C 1).1 ⦄ := by
  refine spec_mono (weigh_spec L v p ω (by rw [hp, hv.1]; exact (stride_le cap.1).1) (by rw [hω.1, ← hp]; simp [nats]) hv.2.1
    hω.2.1) fun r h => ?_
  rw [hv.1, hp] at h
  refine h.congr fun s hs => ?_
  rw [hv.2.2 s hs, laneForm_eq w ha hs]
  show _ = fold₁ R.φ R.nd pr.sum (fun s => C.w (rel pr s)) (tab R t) (C.pts 0) s
  unfold fold₁
  split_ifs with x
  · rw [hω.2.2 _ (rel_lt x), one_mul, mul_comm]
  · rfl
theorem fold_vec (v c : Slice F) (j : ℕ) (hv : Padded v.val (vec first pr t C (j + 1)) (width pr.sum (j + 1)))
    (hc : Held R c.val (width pr.sum (j + 1)) fun x => lag R.nd 1 (width pr.sum (j + 1)) (1 + x) (pt C.pts (j + 1))) :
    nunatak.proof.fold fi v c ⦃ r => Held R r.val (vec first pr t C (j + 2)).2 (vec first pr t C (j + 2)).1 ⦄ := by
  refine spec_mono (fold_spec L v c _ (by rw [hc.1]; exact width_pos _ _) (by rw [hc.1]; exact hv.1) hv.2.1 hc.2.1) fun r h => ?_
  rw [hc.1] at h
  exact h.congr fun i hi => fold_eq hc hv.2.2 hi
theorem fold_lanes_vec (v : Slice B) (a c : Slice F) (w : Wide (R := R) v.val t pr.sum) (ha : Held R a.val 16 (lanesAt (C.pts 0)))
    (hc : Held R c.val (width pr.sum 1) fun x => lag R.nd 1 (width pr.sum 1) (1 + x) (pt C.pts 1)) :
    nunatak.proof.fold_lanes fi v a c ⦃ r => Held R r.val (vec false pr t C 2).2 (vec false pr t C 2).1 ⦄ := by
  refine spec_mono (fold_lanes_spec L v a c (blocks pr.sum (width pr.sum 1)) (by rw [hc.1]; exact width_pos _ _)
    (by rw [hc.1]; exact w.1) ha.1 w.2.1 ha.2.1 hc.2.1) fun r h => ?_
  rw [hc.1] at h
  exact h.congr fun i hi => fold_eq hc (fun j hj => laneForm_eq w ha hj) hi
theorem pad_vec (v : alloc.vec.Vec F) (n : Usize) (k W : ℕ) (pos : 1 ≤ W)
    (hv : Held R v.val (vec first pr t C k).2 (vec first pr t C k).1) (hn : n.val = W * blocks (vec first pr t C k).2 W) :
    nunatak.proof.pad fi v n ⦃ r => Padded r.val (vec first pr t C k) W ⦄ :=
  spec_mono (pad_spec L v n (by rw [hv.1, hn]; exact le_mul_blocks _ _ pos) hv.2.1) fun _ h => hv.pad (vec_zero k) (hn ▸ h)

end Refine.Nunatak.Check
