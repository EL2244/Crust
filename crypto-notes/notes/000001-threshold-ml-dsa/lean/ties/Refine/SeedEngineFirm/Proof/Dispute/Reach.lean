import Refine.SeedEngineFirm.Proof.Dispute.Sums
/-! # The factor of an entry after the last level -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

/-- One entry c at place k among n zeros. -/
def spike (n k : ℕ) (c : R) : List R := (List.range n).map fun i => if i = k then c else 0
@[simp] theorem spike_length (n k : ℕ) (c : R) : (spike n k c).length = n := by simp [spike]
theorem spike_getD (n k : ℕ) (c : R) (i : ℕ) : (spike n k c).getD i 0 = if i = k ∧ i < n then c else 0 := by
  rw [spike, getD_range_map]; by_cases i = k <;> by_cases i < n <;> simp [*]
theorem spike_none {n k : ℕ} (h : n ≤ k) (c : R) (j : ℕ) : spike n k c = spike n j 0 :=
  List.map_congr_left fun i hi => by have := List.mem_range.1 hi; rw [if_neg (by omega), ite_self]
theorem spike_zero (n k j : ℕ) : spike n k (0 : R) = spike n j 0 := by simp [spike]
theorem blend_spike (w : List R) {B n k : ℕ} (c : R) (hk : k < n) (h : n ≤ w.length * B) :
    blend w B (spike n k c) = spike B (k % B) (w.getD (k / B) 0 * c) := by
  have b0 : 0 < B := Nat.pos_of_ne_zero fun e => by rw [e] at h; omega
  refine ext_getD (by simp) fun j hj => ?_
  rw [blend_length] at hj
  rw [blend_getD _ _ hj, spike_getD]
  by_cases e : j = k % B
  · rw [if_pos ⟨e, hj⟩, sum_eq_single (k / B)]
    · rw [spike_getD, if_pos ⟨by rw [e, Nat.div_add_mod'], by rw [e, Nat.div_add_mod']; exact hk⟩]
    · intro m _ hm
      rw [spike_getD, if_neg, mul_zero]
      rintro ⟨rfl, -⟩
      exact hm (by rw [Nat.add_comm, Nat.add_mul_div_right _ _ b0, Nat.div_eq_of_lt hj, zero_add])
    · exact fun k' => absurd (mem_range.2 ((Nat.div_lt_iff_lt_mul b0).2 (by omega))) k'
  · rw [if_neg fun k => e k.1]
    refine sum_eq_zero fun m _ => ?_
    rw [spike_getD, if_neg, mul_zero]
    rintro ⟨rfl, -⟩
    exact e (by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj])
theorem blend_zero (w : List R) (B n k j : ℕ) : blend w B (spike n k 0) = spike B j 0 :=
  ext_getD (by simp) fun i hi => by simp only [blend_getD _ _ (show i < B by simpa using hi), spike_getD, ite_self, mul_zero, sum_const_zero]
theorem spike_left {a k : ℕ} (h : k < a) (n j : ℕ) (c : R) : spike a k c ++ spike n j 0 = spike (a + n) k c := by
  simp only [spike, List.range_add, List.map_append, List.map_map, ite_self]
  exact congrArg _ (List.map_congr_left fun i _ => by simp [show a + i ≠ k by omega])
theorem spike_right (a k n j : ℕ) (c : R) : spike a k 0 ++ spike n j c = spike (a + n) (a + j) c := by
  simp only [spike, List.range_add, List.map_append, List.map_map, ite_self]
  exact congrArg₂ _ (List.map_congr_left fun i hi => by have := List.mem_range.1 hi; simp [show i ≠ a + j by omega]) (by simp [Function.comp_def])

/-- The entries that the levels N leave of n, and the factor of entry i in the one entry that is left. -/
def leftOf (N : List (List R)) (n : ℕ) : ℕ := N.foldl (fun n w => upto n w.length) n
def backAt : List (List R) → ℕ → ℕ → R
  | [], _, _ => 1
  | w :: N, n, i => w.getD (i / upto n w.length) 0 * backAt N (upto n w.length) (i % upto n w.length)
/-- The weights of the blocks at the coin of level l, and at all coins. -/
def nearAt (C : Dead R T) (v : View R) (l : ℕ) : List R := basisAt C.toChecks (Slots.blocks v.t l) (v.z l)
def nears (C : Dead R T) (v : View R) : List (List R) := (List.range v.t.levels.val.length).map (nearAt C v)
@[simp] theorem nearAt_length (l : ℕ) : (nearAt C v l).length = Slots.blocks v.t l := by simp [nearAt, basisAt]
def level (C : Dead R T) (v : View R) (p : Check.Parts R) (l : ℕ) : Check.Parts R := p.next C.toChecks (Slots.blocks v.t l) (v.t.split && l == 0) [] (v.z l)
theorem folded_add (p : Check.Parts R) (e n : ℕ) : folded C v p (e + n) = (List.range' e n).foldl (level C v) (folded C v p e) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← add_assoc, folded, ih, List.range'_concat, List.foldl_concat, one_mul]; rfl
theorem level_x (p : Check.Parts R) (l : ℕ) : let b := Slots.blocks v.t l
    let x := blend (nearAt C v l) (C.pack * upto (p.xs.length / C.pack) b) p.xs; let y := blend (nearAt C v l) (upto p.xw.length b) p.xw
    ((level C v p l).xs, (level C v p l).xw) = if v.t.split ∧ l = 0 then (x, y) else ([], x ++ y) := by
  unfold level
  dsimp only
  by_cases c : v.t.split ∧ l = 0
  · rw [if_pos c, show (v.t.split && l == 0) = true by simpa using c, next_apart]; rfl
  · rw [if_neg c, show (v.t.split && l == 0) = false by simpa using c, next_joined]; rfl
theorem joined_fold (ls : List ℕ) (h : ∀ l ∈ ls, 0 < Slots.blocks v.t l) : ∀ (p : Check.Parts R) n k c, p.xs = [] → p.xw = spike n k c → k < n →
    ∃ j < leftOf (ls.map (nearAt C v)) n, (ls.foldl (level C v) p).xw = spike (leftOf (ls.map (nearAt C v)) n) j (backAt (ls.map (nearAt C v)) n k * c) := by
  induction ls with
  | nil => exact fun p n k c _ e hk => ⟨k, hk, by simpa [leftOf, backAt] using e⟩
  | cons l ls ih =>
    intro p n k c e1 e2 hk
    have b0 := h l (by simp)
    have := level_x (C := C) (v := v) p l
    simp only [e1, e2, List.length_nil, Nat.zero_div, upto_zero b0, mul_zero, spike_length, show ∀ w u : List R, blend w 0 u = [] from fun _ _ => rfl,
      List.nil_append, ite_self, Prod.mk.injEq] at this
    rw [blend_spike _ _ hk (by simpa using le_mul_upto n b0)] at this
    obtain ⟨j, j1, j2⟩ := ih (fun l hl => h l (by simp [hl])) _ _ _ _ this.1 this.2 (Nat.mod_lt _ (upto_pos (by omega) b0))
    refine ⟨j, by simpa [leftOf] using j1, ?_⟩
    simp only [List.foldl_cons, j2, List.map_cons, leftOf, backAt, nearAt_length]
    congr 1; ring

/-- How G groups and W whole entries go through the levels. -/
structure Staged (C : Dead R T) (v : View R) (G W early size kept : ℕ) : Prop where
  pack : 0 < C.pack
  blocks : ∀ l < v.t.levels.val.length, 2 ≤ Slots.blocks v.t l ∧ Slots.blocks v.t l ≤ 8
  first : early = if G = 0 then 0 else 1 + v.t.split.toNat
  some : early ≤ v.t.levels.val.length ∧ ∀ l < early, Slots.blocks v.t l = 8
  sizes : size = upto G 8 ∧ kept = if early = 2 then upto size 8 else size
  ends : leftOf ((nears C v).drop early) (C.pack * kept + leftOf ((nears C v).take early) W) = 1
/-- The factor of a group and of a whole entry in the early levels, with the place of the latter after them. -/
def scaleAt (N : List (List R)) (early size kept e : ℕ) : R := N[0]!.getD (e / size) 0 * if early = 2 then N[1]!.getD (e % size / kept) 0 else 1
def throughAt (N : List (List R)) (W early j : ℕ) : R × ℕ := (List.range early).foldl (init := (1, j)) fun a l =>
  (a.1 * N[l]!.getD (a.2 / leftOf (N.take (l + 1)) W) 0, a.2 % leftOf (N.take (l + 1)) W)
def jointAt (C : Dead R T) (v : View R) (W early kept i : ℕ) : R :=
  backAt ((nears C v).drop early) (C.pack * kept + leftOf ((nears C v).take early) W) i
variable {G W early size kept : ℕ}
theorem nears_at {l : ℕ} (h : l < v.t.levels.val.length) : (nears C v)[l]! = nearAt C v l := by simp [nears, h]
theorem nears_take {l : ℕ} (h : l ≤ v.t.levels.val.length) : (nears C v).take l = (List.range l).map (nearAt C v) := by
  rw [nears, ← List.map_take, List.take_range, min_eq_left h]
theorem Staged.finish (h : Staged C v G W early size kept) (p : Check.Parts R) {k c} (e1 : (folded C v p early).xs = [])
    (e2 : (folded C v p early).xw = spike (C.pack * kept + leftOf ((nears C v).take early) W) k c)
    (hk : k < C.pack * kept + leftOf ((nears C v).take early) W) :
    (folded C v p v.t.levels.val.length).xw.getD 0 0 = c * jointAt C v W early kept k := by
  have e : (nears C v).drop early = (List.range' early (v.t.levels.val.length - early)).map (nearAt C v) := by
    rw [nears, ← List.map_drop, List.range_eq_range', List.drop_range', zero_add, mul_one]
  obtain ⟨j, j1, j2⟩ := joined_fold (C := C) (v := v) (List.range' early (v.t.levels.val.length - early)) (fun l hl => by
    have := List.mem_range'_1.1 hl; have := h.some.1; have := (h.blocks l (by omega)).1; omega) _ _ _ _ e1 e2 hk
  rw [← folded_add, Nat.add_sub_cancel' h.some.1, ← e, h.ends] at j2
  rw [← e, h.ends] at j1
  rw [j2, spike_getD, if_pos (by omega), mul_comm, jointAt]
theorem ones_spike (g n k : ℕ) : ((List.range' g n).map fun i => if i = k then (1 : R) else 0) = spike n (k - g) (if g ≤ k then 1 else 0) := by
  rw [List.range'_eq_map_range, List.map_map]
  exact List.map_congr_left fun i _ => by by_cases g ≤ k <;> by_cases g + i = k <;> simp [*] <;> omega
theorem div_lane {p s e c : ℕ} (hc : c < p) : (p * e + c) / (p * s) = e / s ∧ (p * e + c) % (p * s) = p * (e % s) + c := by
  have e1 : (p * e + c) / p = e := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc, add_zero]
  rw [← Nat.div_div_eq_div_mul, e1, Nat.mod_mul, e1, Nat.mul_add_mod, Nat.mod_eq_of_lt hc, add_comm]
  exact ⟨rfl, rfl⟩
theorem lane_lt {p s e c : ℕ} (hc : c < p) (he : e < s) : p * e + c < p * s := by nlinarith
theorem Staged.cases (h : Staged C v G W early size kept) (hG : 0 < G) : 0 < size ∧ 0 < kept ∧ G ≤ 8 * size ∧
    (early = 1 ∧ v.t.split = false ∧ kept = size ∨ early = 2 ∧ v.t.split = true ∧ kept = upto size 8 ∧ size ≤ 8 * kept) := by
  have s0 : 0 < size := h.sizes.1 ▸ upto_pos hG (by norm_num)
  have e := h.first
  have k := h.sizes.2
  rw [if_neg hG.ne'] at e
  cases c : v.t.split <;> simp only [c, Bool.toNat_false, Bool.toNat_true] at e <;> subst e <;> simp only [reduceIte, Nat.reduceAdd, Nat.reduceEqDiff] at k
  · exact ⟨s0, k ▸ s0, h.sizes.1 ▸ le_mul_upto G (by norm_num), .inl ⟨rfl, rfl, k⟩⟩
  · exact ⟨s0, k ▸ upto_pos s0 (by norm_num), h.sizes.1 ▸ le_mul_upto G (by norm_num), .inr ⟨rfl, rfl, k, k ▸ le_mul_upto size (by norm_num)⟩⟩
theorem Staged.one (h : Staged C v G W early size kept) (e : 0 < early) : (nears C v)[0]! = nearAt C v 0 ∧ leftOf ((nears C v).take 1) W = upto W 8 := by
  have := h.some.1
  exact ⟨nears_at (by omega), by rw [nears_take (by omega)]; simp [leftOf, h.some.2 0 e]⟩
theorem Staged.two (h : Staged C v G W 2 size kept) : (nears C v)[1]! = nearAt C v 1 ∧ leftOf ((nears C v).take 2) W = upto (upto W 8) 8 :=
  ⟨nears_at h.some.1, by rw [nears_take h.some.1]; simp [leftOf, h.some.2 0, h.some.2 1, List.range_succ]⟩
/-- The factor of lane c of group e. -/
theorem Staged.group (h : Staged C v G W early size kept) {e c : ℕ} (he : e < G) (hc : c < C.pack) : reach C v (C.pack * G) W (C.pack * e + c) =
    scaleAt (nears C v) early size kept e * jointAt C v W early kept (C.pack * (e % size % kept) + c) := by
  obtain ⟨s0, k0, g8, cases⟩ := h.cases (by omega)
  have lt := lane_lt hc he
  have l0 := level_x (C := C) (v := v) ⟨spike (C.pack * G) (C.pack * e + c) 1, spike (C.pack * G) (C.pack * e + c) 1, spike W 0 0, spike W 0 0, 0⟩ 0
  have e0 : 0 < early := by rcases cases with k | k <;> omega
  have b0 := h.some.2 0 e0
  have := h.some.1
  simp only [spike_length, Nat.mul_div_cancel_left _ h.pack, b0, ← h.sizes.1, and_true] at l0
  rw [blend_spike _ _ lt (by rw [nearAt_length, b0]; nlinarith), (div_lane hc).1, (div_lane hc).2, blend_zero _ _ _ _ 0] at l0
  simp only [reach, ones_spike, tsub_zero, zero_le, if_true, if_neg (not_le.2 lt), spike_zero W _ 0]
  rcases cases with ⟨rfl, sp, rfl⟩ | ⟨rfl, sp, ek, s8⟩
  · rw [if_neg (by simp [sp]), Prod.mk.injEq, spike_left (lane_lt hc (Nat.mod_lt _ s0))] at l0
    rw [h.finish _ l0.1 (l0.2.trans (by rw [(h.one e0).2])) (Nat.lt_add_right _ (lane_lt hc (Nat.mod_lt _ s0))), scaleAt, (h.one e0).1, Nat.mod_mod]
    rfl
  · rw [if_pos sp, Prod.mk.injEq] at l0
    have l1 := level_x (C := C) (v := v) (level C v ⟨spike (C.pack * G) (C.pack * e + c) 1, spike (C.pack * G) (C.pack * e + c) 1, spike W 0 0,
      spike W 0 0, 0⟩ 0) 1
    have b1 := h.some.2 1 (by omega)
    simp only [l0.1, l0.2, spike_length, Nat.mul_div_cancel_left _ h.pack, b1, ← ek, one_ne_zero, and_false, if_false, Prod.mk.injEq] at l1
    rw [blend_spike _ _ (lane_lt hc (Nat.mod_lt _ s0)) (by rw [nearAt_length, b1]; nlinarith), (div_lane hc).1, (div_lane hc).2,
      blend_zero _ _ _ _ 0, spike_left (lane_lt hc (Nat.mod_lt _ k0))] at l1
    rw [h.finish _ l1.1 (l1.2.trans (by rw [h.two.2])) (Nat.lt_add_right _ (lane_lt hc (Nat.mod_lt _ k0)))]
    simp only [scaleAt, (h.one e0).1, h.two.1, if_true]; ring
/-- The factor of whole entry j. -/
theorem Staged.whole (h : Staged C v G W early size kept) {j : ℕ} (hj : j < W) : reach C v (C.pack * G) W (C.pack * G + j) =
    (throughAt (nears C v) W early j).1 * jointAt C v W early kept (C.pack * kept + (throughAt (nears C v) W early j).2) := by
  simp only [reach, ones_spike, tsub_zero, zero_le, if_true, Nat.le_add_right, Nat.add_sub_cancel_left, spike_none (Nat.le_add_right _ j) _ 0]
  rcases Nat.eq_zero_or_pos G with rfl | hG
  · obtain rfl : early = 0 := h.first
    obtain rfl : kept = 0 := by simpa [h.sizes.1, upto] using h.sizes.2
    rw [h.finish _ (k := j) (c := 1) rfl (by simp [folded, leftOf]) (by simpa [leftOf] using hj)]
    simp [throughAt]
  obtain ⟨s0, k0, g8, cases⟩ := h.cases hG
  have l0 := level_x (C := C) (v := v) ⟨spike (C.pack * G) 0 0, spike (C.pack * G) 0 0, spike W j 1, spike W j 1, 0⟩ 0
  have e0 : 0 < early := by rcases cases with k | k <;> omega
  have b0 := h.some.2 0 e0
  have := h.some.1
  have f0 : 0 < upto W 8 := upto_pos (by omega) (by norm_num)
  simp only [spike_length, Nat.mul_div_cancel_left _ h.pack, b0, ← h.sizes.1, and_true] at l0
  rw [blend_spike _ _ hj (by rw [nearAt_length, b0]; exact le_mul_upto _ (by norm_num)), blend_zero _ _ _ _ 0] at l0
  rcases cases with ⟨rfl, sp, rfl⟩ | ⟨rfl, sp, ek, s8⟩
  · rw [if_neg (by simp [sp]), Prod.mk.injEq, spike_right] at l0
    have r := (h.one e0).2
    rw [h.finish _ l0.1 (l0.2.trans (by rw [r])) (by rw [r]; exact Nat.add_lt_add_left (Nat.mod_lt _ f0) _)]
    simp only [throughAt, List.range_one, List.foldl_cons, List.foldl_nil, zero_add, r, (h.one e0).1, mul_one, one_mul]
  · rw [if_pos sp, Prod.mk.injEq] at l0
    have l1 := level_x (C := C) (v := v) (level C v ⟨spike (C.pack * G) 0 0, spike (C.pack * G) 0 0, spike W j 1, spike W j 1, 0⟩ 0) 1
    have b1 := h.some.2 1 (by omega)
    simp only [l0.1, l0.2, spike_length, Nat.mul_div_cancel_left _ h.pack, b1, ← ek, one_ne_zero, and_false, if_false, Prod.mk.injEq] at l1
    rw [blend_spike _ _ (Nat.mod_lt _ f0) (by rw [nearAt_length, b1]; exact le_mul_upto _ (by norm_num)), blend_zero _ _ _ _ 0, spike_right] at l1
    have r := (h.one e0).2
    have r' := h.two.2
    rw [h.finish _ l1.1 (l1.2.trans (by rw [r'])) (by rw [r']; exact Nat.add_lt_add_left (Nat.mod_lt _ (upto_pos f0 (by norm_num))) _)]
    simp only [throughAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, zero_add, r,
      Nat.reduceAdd, r', (h.one e0).1, h.two.1]
    ring

end Refine.SeedEngineFirm.Dispute
