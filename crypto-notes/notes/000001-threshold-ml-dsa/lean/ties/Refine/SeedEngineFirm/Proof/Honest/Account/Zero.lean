import Refine.SeedEngineFirm.Proof.Honest.Account.First
import Refine.SeedEngine.Proof.Honest.CheckBase
/-! # True rows give claims with no error -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Batch.Check.Proof Finset
open _root_.SeedEngine.Proof.Check (sum_blocks)
variable {R : Type} [CommRing R]

/-- A claim with n whole products, and one with no error. -/
def Long (n : ℕ) (p : Check.Parts R) : Prop := p.xs = [] ∧ p.xw.length = n ∧ p.yw.length = n
def Clean (p : Check.Parts R) : Prop := dot p.xw p.yw = p.z

theorem dot_left (a a' b : List R) : dot (a ++ a') b = dot a b + dot a' (b.drop a.length) := by
  induction a generalizing b with
  | nil => simp [dot]
  | cons x a ih => cases b <;> simp_all [dot, add_assoc]
theorem rows_weigh {r : Rows R} (o : r.Ok) (c : r.Closed) (w : List R) : Long r.left.length (r.weigh w) ∧ (r.Zero → Clean (r.weigh w)) := by
  have up (i) (hi : i < r.lin.length) : r.start i ≤ r.start (i + 1) := by
    rcases i with _ | i
    · exact Nat.zero_le _
    · have := List.pairwise_iff_getElem.1 (List.pairwise_append.1 o.2.2.2.1).1 i (i + 1) (by rw [o.1]; omega) (by rw [o.1]; omega) (by omega)
      simpa [Rows.start, o.1, hi, show i < r.lin.length by omega] using this
  have key (n) (hn : n ≤ r.lin.length) : let X := (List.range n).flatMap fun i =>
      (List.range' (r.start i) (r.start (i + 1) - r.start i)).map fun k => w.getD i 0 * r.left.getD k 0
      X.length = r.start n ∧ dot X r.right = ∑ i ∈ range n, w.getD i 0 * ∑ k ∈ Ico (r.start i) (r.start (i + 1)), r.left.getD k 0 * r.right.getD k 0 := by
    induction n with
    | zero => simp [Rows.start, dot]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have := up n hn
      simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, h1, dot_left, h2, sum_range_succ]
      refine ⟨by simp; omega, congrArg _ ?_⟩
      rw [List.range'_eq_map_range, List.map_map, dot_getD _ _ (n := r.start (n + 1) - r.start n) (by simp), sum_Ico_eq_sum_range, mul_sum]
      exact sum_congr rfl fun k hk => by rw [getD_range_map, if_pos (mem_range.1 hk)]; simp [mul_assoc]
  obtain ⟨h1, h2⟩ := key _ le_rfl
  refine ⟨⟨rfl, h1.trans c, o.2.1.symm⟩, fun z => h2.trans (eq_neg_of_add_eq_zero_left ?_)⟩
  rw [dot_getD _ _ (n := r.lin.length) (by simp), ← sum_add_distrib]
  exact sum_eq_zero fun i hi => by rw [← mul_add]; exact mul_eq_zero_of_right _ (z i (mem_range.1 hi))

theorem place {a b m : ℕ} (hb : b < m) : (a * m + b) / m = a ∧ (a * m + b) % m = b :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, Nat.zero_add], by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]⟩
theorem grid_sum (x : R) (w L Q lin : ℕ → R) {outer rows cols inner : ℕ} (z : ∀ u < outer, ∀ r < rows, ∀ k < cols,
    ∑ b ∈ range inner, L ((r * inner + b) * outer + u) * Q ((k * inner + b) * outer + u) + lin ((r * cols + k) * outer + u) = 0) :
    ∑ n ∈ range (inner * outer), (∑ r ∈ range rows, w (r * outer + n % outer) * L ((r * inner + n / outer) * outer + n % outer)) *
      ∑ k ∈ range cols, x ^ k * Q ((k * inner + n / outer) * outer + n % outer) =
    -∑ n ∈ range (rows * outer), w n * ∑ k ∈ range cols, x ^ k * lin ((n / outer * cols + k) * outer + n % outer) := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [sum_blocks, sum_blocks, sum_comm, sum_comm (s := range rows), ← sum_add_distrib]
  refine sum_eq_zero fun u hu => ?_
  have hu := mem_range.1 hu
  simp only [(place hu).1, (place hu).2, sum_mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_eq_zero fun r hr => ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_eq_zero fun k hk => ?_
  rw [← mul_zero (w (r * outer + u) * x ^ k), ← z u hu r (mem_range.1 hr) k (mem_range.1 hk), mul_add, mul_sum, mul_assoc]
  exact congrArg (· + _) (sum_congr rfl fun b _ => by ring)
theorem grid_weigh {g : Grid} {k} (o : g.Ok k) (w : List P26) {n c} (h : Long n c) :
    Long (n + g.outer * g.inner) (g.weigh w c) ∧ ((∀ v : Fs, v ∈ g.values → v = 0) → Clean c → Clean (g.weigh w c)) := by
  refine ⟨⟨h.1, ?_, ?_⟩, fun z e => ?_⟩
  · simp only [Grid.weigh, List.length_append, List.length_map, List.length_range, h.2.1, Nat.mul_comm]
  · simp only [Grid.weigh, List.length_append, List.length_map, List.length_range, h.2.2, Nat.mul_comm]
  simp only [Clean, Grid.weigh] at e ⊢
  rw [dot_append (h.2.1.trans h.2.2.symm), e, dot_range, sub_eq_add_neg c.z]
  refine congrArg _ (grid_sum genP (w.getD · 0) (inP <| g.left.getD · 0) (inP <| g.right.getD · 0) (inP <| g.lin.getD · 0) fun u hu r hr k hk => ?_)
  have lt : (r * g.cols + k) * g.outer + u < g.lin.length := by
    rw [o.2.2.2.2.2.1]
    have : r * g.cols + k + 1 ≤ g.rows * g.cols := by nlinarith
    nlinarith
  have := congrArg (AdjoinRoot.of _ : Fs →+* P26) (z _ (List.mem_map_of_mem (List.mem_range.2 lt)))
  simp only [Grid.value, (place hu).1, (place hu).2, (place hk).1, (place hk).2, map_add, map_sum, map_mul, map_zero] at this
  exact this

theorem sum_list_map_range (n : ℕ) (f : ℕ → R) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := rfl
theorem sum_swap' {α : Type} (l : List α) (s : Finset ℕ) (f : α → ℕ → R) : (l.map fun a => ∑ i ∈ s, f a i).sum = ∑ i ∈ s, (l.map (f · i)).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem sum_zipIdx {α : Type} (l : List α) (d : α) (f : α × ℕ → R) : (l.zipIdx.map f).sum = ∑ n ∈ range l.length, f (l.getD n d, n) := by
  rw [← sum_list_map_range]
  exact congrArg _ (List.ext_getElem (by simp) fun i h _ => by simp at h; simp [h])
theorem star_sum (W : ℕ → R) (x y : List R) (h : 256 ∣ y.length) : ∑ b ∈ range y.length,
    (∑ i ∈ range 256, W i * ((if b % 256 + i < 256 then 1 else -1) * x.getD (b - b % 256 + (b + i) % 256) 0)) * y.getD b 0 =
    ∑ i ∈ range 256, W i * (starOf 256 x y).getD i 0 := by
  obtain ⟨p, e⟩ := h
  rw [sum_congr rfl (s₂ := range 256) (g := fun i => W i * starAt p (x.getD · 0) (y.getD · 0) 0 i) fun i hi => by
    rw [starOf, getD_range_map, if_pos (mem_range.1 hi), e, Nat.mul_div_cancel_left _ (by omega), Nat.div_eq_of_lt (mem_range.1 hi),
      Nat.mod_eq_of_lt (mem_range.1 hi)], e, Nat.mul_comm 256, sum_blocks]
  simp only [starAt, sum_mul, mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
  have hb := mem_range.1 hb
  rw [show (l * 256 + b) % 256 = b by omega, show l * 256 + b - b = 256 * (p * 0 + l) by omega, show (l * 256 + b + i) % 256 = (b + i) % 256 by omega,
    show l * 256 + b = 256 * l + b by omega]
  ring
theorem star_weigh {s : Star} (o : s.Ok) (w : List (Lam 17)) {n c} (h : Long n c) : Long (n + s.rights.flatten.length) (s.weigh w c) ∧
    (IsUnit (1 + w.getD 0 0 ^ 256) → (∀ p < s.lin.length, s.value p = 0) → Clean c → Clean (s.weigh w c)) := by
  have fl : s.rights.flatten = s.rights.zipIdx.flatMap (·.1) := by rw [List.flatMap_def, List.zipIdx_map_fst]
  refine ⟨⟨h.1, by simp [Star.weigh, h.2.1, fl, List.length_flatMap], by simp [Star.weigh, h.2.2]⟩, fun u z e => ?_⟩
  simp only [Clean, Star.weigh, u, if_true, add_zero] at e ⊢
  rw [dot_append (h.2.1.trans h.2.2.symm), e, fl, dot_flatMap _ _ _ (by simp), sum_zipIdx _ [], sub_eq_add_neg]
  refine congrArg _ (eq_neg_of_add_eq_zero_left (Eq.trans ?_ (sum_eq_zero (s := range s.lin.length) (f := fun p => Star.point w p * s.value p)
    fun p hp => by rw [z p (mem_range.1 hp), mul_zero])))
  simp only [Star.value, mul_add, sum_add_distrib]
  rw [add_comm]
  refine congrArg _ ?_
  rw [sum_congr rfl fun r _ => by rw [dot_getD _ _ (n := (s.rights.getD r []).length) (by simp),
    sum_congr rfl fun b hb => by rw [getD_range_map, if_pos (mem_range.1 hb), Star.left, sum_filter', ← List.sum_map_mul_right], ← sum_swap']]
  simp only [← List.sum_map_mul_left, ← sum_swap']
  refine congrArg _ (List.map_congr_left fun a ha => ?_)
  obtain ⟨-, a2, a3⟩ := o.2.2.2.2 a ha
  have d : 256 ∣ (s.rights.getD a.2.1 []).length := (o.2.2.2.1 _ (by simp [a2])).2
  rw [sum_eq_single a.2.1 (fun r _ ne => by simp [ne.symm]) (by simp [a2])]
  simp only [decide_true, if_true, star_sum _ _ _ d, mul_sum]
  rw [← sum_fiberwise_of_maps_to (s := range 256) (t := range s.lin.length) (g := fun i => (a.1 + i) % s.lin.length)
    fun i _ => mem_range.2 (Nat.mod_lt _ o.2.1)]
  exact sum_congr rfl fun p _ => sum_congr rfl fun i hi => by rw [Star.lane, (mem_filter.1 hi).2, mul_assoc]

end Refine.SeedEngineFirm.Honest.Account
