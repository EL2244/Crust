import MoulinMajority.Proof.Packed.SizePlaces
import MoulinMajority.Witness.PackedControls.Spec
open Moulin MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Packed.Ablation
open Classical Finset Function Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G)

def lone (p n : ℕ) : List SlotRelation := ⟨[], cell false p, 0⟩ :: List.replicate n ⟨[], 0, 0⟩
def splitAt (p : ℕ) (e : Fp) : Dealt := fun b n =>
  if b then 0 else if n = t.slots * p then e else if n = t.slots * p + 1 then -e else 0

theorem cell_apply (v : Dealt) (b : Bool) (n : ℕ) : cell b n v = v b n := by simp [cell]
theorem read_cell (v : Dealt) (b : Bool) (n : ℕ) : read v (cell b n) = v b n := cell_apply v b n
theorem read_zero (v : Dealt) : read v (0 : Affine) = 0 := rfl

theorem mem_lone {p n : ℕ} {x : SlotRelation} (h : x ∈ lone p n) : x = ⟨[], cell false p, 0⟩ ∨ x = ⟨[], 0, 0⟩ := by
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · exact .inr (List.eq_of_mem_replicate h)

theorem pairs_lone (p n : ℕ) : ((lone p n).map (·.pairs.length)).sum = 0 :=
  List.sum_eq_zero fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases mem_lone hy with rfl | rfl <;> rfl

theorem sum_zipIdx_zero {α M : Type} [AddCommMonoid M] (l : List α) (k : ℕ) (g : α × ℕ → M)
    (hg : ∀ x ∈ l, ∀ i, g (x, i) = 0) : ((l.zipIdx k).map g).sum = 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, hg a (List.mem_cons_self ..) k,
      ih (k + 1) fun x hx => hg x (List.mem_cons_of_mem _ hx), add_zero]

theorem weighed_lone (v : Dealt) (r : Kp) (p n : ℕ) :
    (combined (read v) r ((lone p n).map fun y => ((y.pairs, y.l), 0))).z = -(v false p • r) := by
  simp only [combined, lone, List.map_cons, List.map_replicate, List.zipIdx_cons, List.map_cons, List.sum_cons]
  rw [sum_zipIdx_zero _ _ _ fun x hx i => by rw [List.eq_of_mem_replicate hx]; simp [read_zero]]
  simp [read_cell]

variable {t} (F : Facts t)
include F

theorem read_mixed (e : Fp) {s q : ℕ} (hs : s < t.slots) (hq : q < polysPerVector t) :
    read (atSlot t (splitAt t (rest t false) e) s) (mixed t q) = 0 := by
  have h1 : t.slots * mixAt t q + t.slots ≤ t.slots * rest t false := by
    have := Nat.mul_le_mul_left t.slots (F.mixAt_lt hq); rwa [Nat.mul_succ] at this
  have h5 : rest t false + 2 ≤ place t false 5 + q := by simp [place_false_5, count]; omega
  have h2 : t.slots * (rest t false + 2) ≤ t.slots * (place t false 5 + q) := Nat.mul_le_mul_left _ h5
  have hk := F.k2
  simp only [mixed, given, read, AffineMap.coe_add, Pi.add_apply, cell_apply, atSlot, splitAt, Bool.false_eq_true, if_false]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by nlinarith), if_neg (by nlinarith), add_zero]

theorem prods_lone (e : Fp) (y : Course) (N : ℕ) (hy : y.l = lone (rest t false) N) {s : ℕ} (hs : s < t.slots) {K : ℕ} (hK : 0 < K) :
    ∑ i ∈ Ico 0 K, (c₁ t y (atSlot t (splitAt t (rest t false) e) s) (slotAt s)).x i *
      (c₁ t y (atSlot t (splitAt t (rest t false) e) s) (slotAt s)).y i =
      splitAt t (rest t false) e false (t.slots * rest t false + s) • y.r₀.1 := by
  have hc := F.c_pos
  rw [sum_eq_single 0 ?_ (fun h => absurd (mem_Ico.2 ⟨le_rfl, hK⟩) h)]
  · simp only [c₁, packedPart, hy, pairs_lone, weighed_lone, lt_irrefl, if_false, if_true, mul_one, neg_neg]
    simp [atSlot]
  · intro i _ hi
    simp only [c₁, packedPart, hy, pairs_lone, Nat.not_lt_zero, if_false, if_neg hi]
    split_ifs with h
    · have hz : ∀ u ∈ range (11 * t.attempts), read (atSlot t (splitAt t (rest t false) e) s) (mixed t (polysPerUnit t * u + i - 0 - 1)) •
          y.r₀.1 ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) = 0 := fun u hu => by
        have hq : polysPerUnit t * u + i - 0 - 1 < polysPerVector t := by
          have h3 : polysPerUnit t * (u + 1) ≤ polysPerUnit t * (11 * t.attempts) := Nat.mul_le_mul_left _ (mem_range.1 hu)
          have hB : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by simp only [polysPerVector]; ring
          rw [Nat.mul_succ] at h3; rw [hB]; omega
        rw [read_mixed F e hs hq, zero_smul]
      rw [sum_eq_zero hz, neg_zero, zero_mul]
    · rw [zero_mul]

omit F in
theorem second_lone (V : Dealt) (y : Course) (N : ℕ) (hy : y.l = lone (rest t false) N) (hy' : y.l' = []) :
    (plan t).second.gap (c₁' t y V) = 0 := by
  have hz : ((y.l.zipIdx).map fun x => ∑ s ∈ range t.slots, read V (x.1.z s) • (y.r₀.1 ^ (x.2 + 1) * y.σ ^ (s + 1))).sum = 0 := by
    rw [hy]
    exact sum_zipIdx_zero _ _ _ fun x hx i => by rcases mem_lone hx with rfl | rfl <;> simp [read_zero]
  simp only [c₁', plainPart, hy', combined, List.zipIdx_nil, List.flatMap_nil, List.map_nil, List.sum_nil, hz]
  simp [Fold.gap, InnerProduct.gap]

theorem gap1_lone (hs : Sized t) (e : Fp) (y : Course) (N : ℕ) (hy : y.l = lone (rest t false) N) (hy' : y.l' = []) :
    gap1 t y (splitAt t (rest t false) e) = -(y.σ * (e • y.r₀.1) - y.σ ^ 2 * (e • y.r₀.1)) := by
  have hK : 0 < (plan t).k1 * (plan t).k2 := by
    have := hs.check.1; have : 1 ≤ (plan t).products := by simp only [plan]; omega
    omega
  unfold gap1 gapOf
  rw [second_lone _ y N hy hy', zero_sub]
  have e1 : ∀ s ∈ range t.slots, y.σ ^ (s + 1) * ∑ i ∈ Ico ((plan t).second.first * (plan t).second.size)
      ((plan t).second.len * (plan t).second.size),
      (c₁ t y (atSlot t (splitAt t (rest t false) e) s) (slotAt s)).x i * (c₁ t y (atSlot t (splitAt t (rest t false) e) s) (slotAt s)).y i =
      y.σ ^ (s + 1) * (splitAt t (rest t false) e false (t.slots * rest t false + s) • y.r₀.1) := fun s hs' => by
    rw [show (plan t).second.first * (plan t).second.size = 0 from Nat.zero_mul _,
      prods_lone F e y N hy (mem_range.1 hs') (show 0 < (plan t).second.len * (plan t).second.size from hK)]
  rw [sum_congr rfl e1]
  obtain ⟨k', hk'⟩ : ∃ k', t.slots = k' + 2 := ⟨t.slots - 2, by have := F.k2; omega⟩
  have h2 : ∀ s, splitAt t (rest t false) e false (t.slots * rest t false + (s + 1 + 1)) = 0 := fun s => by
    simp only [splitAt, Bool.false_eq_true, if_false]; rw [if_neg (by omega), if_neg (by omega)]
  rw [hk', sum_range_succ', sum_range_succ', ← hk']
  simp only [h2, zero_smul, mul_zero, sum_const_zero, zero_add]
  simp only [splitAt, Bool.false_eq_true, if_false, add_zero, if_true]
  simp only [Algebra.smul_def]
  split_ifs with hne
  · omega
  · rw [map_neg]; ring

omit F in
theorem two_ne4 : (2 : Kp) ≠ 0 := by
  have h : (2 : Fp) ≠ 0 := by decide
  rw [show (2 : Kp) = algebraMap Fp Kp 2 from (map_ofNat _ 2).symm]
  exact (map_ne_zero _).2 h

omit F in
theorem lists_lone (F : Facts t) (y : Course) (hy : y.l = lone (rest t false) (2 * roots t + zeroed t 4 + polysPerVector t))
    (hy' : y.l' = []) : Lists t y := by
  have hT := F.T_le.1
  have htop : rest t false < top t false := by simp only [top, count]; simp; omega
  have h11 : rest t false < place t false 11 := by simp [place_false_11, count]; omega
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hy, pairs_lone, zero_add]; simp only [plan]; exact le_max_of_le_left (by omega)
  · rw [hy']; simp [products]
  · rw [hy]; simp [lone]
  · intro x hx
    rw [hy] at hx
    rcases mem_lone hx with rfl | rfl
    · refine ⟨fun v v' h => ?_, fun s _ v v' _ => rfl, fun p hp => by simp at hp⟩
      show read v' (cell false (rest t false)) = read v (cell false (rest t false))
      rw [read_cell, read_cell]; exact h _ h11 (.inl htop)
    · exact ⟨fun v v' _ => rfl, fun s _ v v' _ => rfl, fun p hp => by simp at hp⟩
  · intro x hx; rw [hy'] at hx; simp at hx

omit F in
theorem not_met_lone (F : Facts t) (e : Fp) (he : e ≠ 0) (N : ℕ) :
    ¬ Met t (splitAt t (rest t false) e) (lone (rest t false) N) [] := by
  intro h
  have hk := F.k2
  have hr : 0 < 2 * roots t + zeroed t 4 := by have := F.T_le.1; simp [roots]; omega
  have := h.1 (⟨[], cell false (rest t false), 0⟩, 0) (by simp [lone, List.zipIdx_cons]) 0 (by omega)
  simp only [onPoints, List.map_nil, List.sum_nil, zero_add, read_cell, atSlot, Bool.false_eq_true, if_false,
    splitAt, add_zero, if_true, Pi.zero_apply] at this
  rw [rightOf, if_neg (by omega), add_zero] at this
  exact he this

omit F in
theorem oneSigma : OneSigma := fun G t ht hs => by
  have F := ht.facts
  have he : (1 : Fp) ≠ 0 := one_ne_zero
  let e : Fp := 1
  refine ⟨lone (rest t false) (2 * roots t + zeroed t 4 + polysPerVector t), splitAt t (rest t false) e, not_met_lone F e he _,
    fun y hy hy' => ⟨lists_lone F y hy hy', fun r => ?_, ?_⟩⟩
  · rw [gap1_lone F hs e { y with r₀ := (r, y.r₀.2), σ := 1 } _ hy hy']; ring
  · rw [gap1_lone F hs e { y with r₀ := (1, y.r₀.2), σ := 2 } _ hy hy']
    have : -((2 : Kp) * (e • (1 : Kp)) - 2 ^ 2 * (e • 1)) = 2 * algebraMap Fp Kp e := by rw [Algebra.smul_def, mul_one]; ring
    rw [this]
    exact mul_ne_zero two_ne4 ((map_ne_zero _).2 he)
end MoulinMajority.Packed.Ablation
