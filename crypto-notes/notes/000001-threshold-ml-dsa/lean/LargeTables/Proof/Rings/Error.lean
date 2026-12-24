import LargeTables.Proof.Rings.Claim

/-! # The error of the claim, and the point of the test of form -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine SeedEngine.Proof.Check
open scoped TensorProduct Polynomial
namespace Kind
variable {H σ : Type} (k : Kind H σ)
/-- G(z) for one slot. -/
def part (b B : ℕ) (X Y : ℕ → k.Wide) (z : k.Λ) : k.Λ := k.T (∑ n ∈ range B, k.fold b B X z n * k.fold b B Y z n)
theorem fold_node {b m : ℕ} (hb : b ≤ 15) (hm : m < b) (B : ℕ) (X : ℕ → k.Wide) (n : ℕ) : k.fold b B X (k.node m) n = X (m * B + n) := by
  rw [fold, sum_eq_single m (fun m' h ne => by rw [lag_eq, wt_other _ (mem_range.2 hm) ne.symm, zero_smul]) (fun h => absurd (mem_range.2 hm) h),
    lag_eq, wt_self (apart_range k.nodes hb) (mem_range.2 hm), one_smul]
theorem part_poly (b B : ℕ) (X Y : ℕ → k.Wide) : ∃ g : k.Λ[X], g.natDegree ≤ 2 * b - 2 ∧ ∀ z, g.eval z = k.part b B X Y z := by
  refine ⟨∑ n ∈ range B, ∑ m ∈ range b, ∑ m' ∈ range b, basis (range b) k.node m * basis (range b) k.node m' *
    Polynomial.C (k.T (X (m * B + n) * Y (m' * B + n))), ?_, fun z => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun n _ => Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun m' hm' => (Polynomial.natDegree_mul_C_le _ _).trans (Polynomial.natDegree_mul_le.trans ?_)
    refine (add_le_add (natDegree_basis _ _ hm) (natDegree_basis _ _ hm')).trans ?_
    rw [card_range]; omega
  · simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, eval_basis, Polynomial.eval_C, part, fold, sum_mul_sum, map_sum, smul_mul_smul_comm,
      map_smul, smul_eq_mul, lag_eq]
theorem part_interpolate {b : ℕ} (h1 : 1 ≤ b) (h8 : b ≤ 8) (B : ℕ) (X Y : ℕ → k.Wide) (z : k.Λ) :
    k.part b B X Y z = ∑ m ∈ range (2 * b - 1), lag k.node (2 * b - 1) m z * k.part b B X Y (k.node m) := by
  obtain ⟨g, hd, hg⟩ := k.part_poly b B X Y
  simp only [← hg]
  exact (interpolate (apart_range k.nodes (by omega)) (by rw [card_range]; omega) z).symm
theorem sum_part {b : ℕ} (hb : b ≤ 15) (B : ℕ) (X Y : ℕ → k.Wide) :
    ∑ m ∈ range b, k.part b B X Y (k.node m) = k.T (∑ n ∈ range (b * B), X n * Y n) := by
  rw [sum_blocks, map_sum]
  exact sum_congr rfl fun m hm => by simp only [part, k.fold_node hb (mem_range.1 hm)]
end Kind
theorem sum_nodes {M : Type} [AddCommMonoid M] {n : ℕ} (hn : n ≤ 14) (f : ℕ → M) : ∑ m : Fin 14 with m.val < n, f (m + 1) = ∑ m ∈ Ico 1 (n + 1), f m := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun m => if m < n then f (m + 1) else 0), ← sum_filter, sum_Ico_eq_sum_range]
  exact sum_congr (by ext m; simp; omega) fun m _ => by rw [add_comm]

namespace Setting
variable {G : Setting} {ρ : G.Rg} {w : G.Slotted}
namespace Program
variable {P : G.Program}
/-- **The first error** is the weighted sum of the rows. -/
theorem error_zero (hL : P.Laid ρ) (w : G.Slotted) (v : G.Seen) :
    P.error w v ρ 0 = ∑ z, P.rowValue w z • ((v.coins 0).weigh (P.pair ρ z) * P.scale ρ z) := by
  obtain ⟨hX, hY, ne, lX, lY, lay⟩ := hL
  have lay' (y : G.Pts) (z : G.Row ρ) (t : G.Symbol ρ × ℕ) (ht : t ∈ (P.symbols z).zipIdx) : P.entry ρ z t.2 < (P.blocks ρ).prod ∧
      (P.first ρ y (v.coins 0)).Y (P.entry ρ z t.2) = (G.kind ρ).right (t.1.2.2.2 y) ∧ P.entry ρ z t.2 ≠ P.atY ρ := by
    obtain ⟨a, -, c, t', e, e'⟩ := lay y z t.2 (t.1.at y) (by rw [row_eq, List.getElem?_map, List.mem_zipIdx_iff_getElem?.1 ht]; rfl)
    exact ⟨a, by simp only [first, e, if_neg c, Option.map_some, Option.getD_some, add_zero, e']; rfl, c⟩
  have yX (y : G.Pts) : (P.first ρ y (v.coins 0)).Y (P.atX ρ) = 0 := by simp [first, lX, ne]
  simp only [error, folded, List.drop_zero, first_X, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_range, hX, if_true, yX, mul_zero, add_zero,
    show ∀ s, (P.first ρ (w s) (v.coins 0)).Z s = 0 from fun _ => rfl, sub_zero, sum_mul, rowValue_symbols]
  simp only [sum_comm (s := range _), map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  have key (L : List (G.Symbol ρ × ℕ)) (hL : ∀ t ∈ L, t ∈ (P.symbols z).zipIdx) : ∑ s, ∑ n ∈ range (P.blocks ρ).prod, (G.kind ρ).T ((L.map fun t =>
      if P.entry ρ z t.2 = n ∧ t.1.2.1 = s then (((v.coins 0).weigh (P.pair ρ z) * P.scale ρ z) ⊗ₜ (t.1.1 * t.1.2.2.1 (w s)) : (G.kind ρ).Wide) else 0).sum *
      (P.first ρ (w s) (v.coins 0)).Y n) = ((L.map (·.1)).map fun e => (G.kind ρ).tr (e.1 * (e.2.2.1 (w e.2.1) * e.2.2.2 (w e.2.1)))).sum •
      ((v.coins 0).weigh (P.pair ρ z) * P.scale ρ z) := by
    induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, map_add, sum_add_distrib, add_smul, ih fun t ht => hL t (by simp [ht])]
      congr 1
      rw [sum_eq_single t.1.2.1 (fun s _ hs => by simp [hs.symm]) (by simp), sum_eq_single (P.entry ρ z t.2) (fun n _ hn => by simp [hn.symm])
        fun c => absurd (mem_range.2 (lay' 0 z t (hL t (by simp))).1) c]
      rw [if_pos ⟨rfl, rfl⟩, (lay' _ z t (hL t (by simp))).2.1, Kind.tmul_mul_right, Kind.T_tmul, mul_assoc]
  simpa only [List.zipIdx_map_fst] using key _ fun _ h => h
/-- **The error after a level,** from the error before it and the slips, which are true reply less reply. -/
theorem error_succ {i : ℕ} (hi : i < (P.blocks ρ).length) (hb : ∀ b ∈ P.blocks ρ, 1 ≤ b ∧ b ≤ 8) (w : G.Slotted) (v : G.Seen) :
    let k := G.kind ρ; let b := (P.blocks ρ).getD i 0; let ζ := (v.coins (i + 1) ρ).2
    P.error w v ρ (i + 1) = lag k.node (2 * b - 1) 0 ζ * P.error w v ρ i + ∑ m : Fin 14 with m.val < 2 * b - 2,
      (lag k.node (2 * b - 1) (m + 1) ζ - if m.val + 1 < b then lag k.node (2 * b - 1) 0 ζ else 0) * (P.trueLevel w v ρ i m - v.level i ρ m) := by
  intro k b ζ
  obtain ⟨h1, h8⟩ : 1 ≤ b ∧ b ≤ 8 := hb _ (by simp only [b, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  set B := ((P.blocks ρ).drop (i + 1)).prod
  have eB : ((P.blocks ρ).drop i).prod = b * B := by rw [List.drop_eq_getElem_cons hi, List.prod_cons]; simp only [b, List.getD_eq_getElem _ _ hi]; rfl
  let g (z : G.Λ ρ) := ∑ s, k.part b B ((P.folded ρ (w s) v i).X s) (P.folded ρ (w s) v i).Y z
  let c (m : ℕ) := lag k.node (2 * b - 1) m ζ - if m < b then lag k.node (2 * b - 1) 0 ζ else 0
  have e0 : g ζ = lag k.node (2 * b - 1) 0 ζ * ∑ s, k.T (∑ n ∈ range (b * B), (P.folded ρ (w s) v i).X s n * (P.folded ρ (w s) v i).Y n) +
      ∑ m : Fin 14 with m.val < 2 * b - 2, c (m + 1) * g (k.node (m + 1)) := by
    have s1 : ∑ m ∈ Ico 1 (2 * b - 1), (if m < b then g (k.node m) else 0) = ∑ m ∈ Ico 1 b, g (k.node m) := by
      rw [← sum_filter]; exact sum_congr (by ext m; simp; omega) fun _ _ => rfl
    have s2 : g ζ = ∑ m ∈ range (2 * b - 1), lag k.node (2 * b - 1) m ζ * g (k.node m) := by
      simp only [g, mul_sum]; rw [sum_comm]; exact sum_congr rfl fun s _ => k.part_interpolate h1 h8 ..
    rw [sum_nodes (by omega) fun m => c m * g (k.node m), show 2 * b - 2 + 1 = 2 * b - 1 by omega]
    simp only [← k.sum_part (show b ≤ 15 by omega), c, sub_mul, ite_mul, zero_mul, sum_sub_distrib]
    rw [sum_comm, s2, sum_range_split (n := 2 * b - 1) (by omega), sum_range_split h1]
    simp only [← mul_ite_zero, ← mul_sum, s1]
    simp only [g]; ring
  have e1 : P.error w v ρ (i + 1) = g ζ - ∑ s, (lag k.node (2 * b - 1) 0 ζ * (P.folded ρ (w s) v i).Z s + ∑ m : Fin 14 with m.val < 2 * b - 2,
      c (m + 1) * ((if (G.nodeAt m).2 = s then mask ρ (w s) i m else 0) + if s = G.base then v.level i ρ m else 0)) := by
    rw [error, sum_sub_distrib]; rfl
  have e2 (m : Fin 14) : P.trueLevel w v ρ i m = g (k.node (m + 1)) - mask ρ (w (G.nodeAt m).2) i m := rfl
  rw [e1, e0, error, eB, sum_add_distrib, sum_comm (s := univ)]
  simp only [e2, ← mul_sum, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_sub_distrib, c, mul_sub, mul_add]
  ring
/-- The points of y lie on a polynomial of degree f', if all tested wires fit their degrees. -/
theorem form_fits {S : Finset G.H} {y : G.H → G.Pts} (h : ∀ x, P.slice x ≠ 0 → (G.kind ρ).Fits S ((P.held x).deg G.f) (y · ρ x)) (c : G.Coins) :
    ∃ m, (G.kind ρ).Has (G.kind ρ).up S G.f' (fun j => P.formPoint j (y j) c ρ) m := by
  by_cases hρ : ρ ∈ P.rings
  swap
  · exact ⟨_, by simpa only [formPoint, hρ, if_false] using Ring.Has.zero _ S G.f'⟩
  choose m hm using fun x hx => Ring.fits_iff.1 (h x hx)
  have le (x : G.Held ρ) : (P.held x).deg G.f ≤ G.f' := Ring.Shape.deg_le ..
  have one (x : G.Held ρ × Bool) : ∃ m, P.Tested x → (G.kind ρ).Has (.id _) S G.f'
      (fun j => (if x.2 then (G.kind ρ).pts.x j ^ (G.f' - (P.held x.1).deg G.f) else 1) * y j ρ x.1) m := by
    by_cases t : P.Tested x
    · cases e : x.2
      · exact ⟨_, fun _ => by simpa using (hm _ t.1).mono (le _)⟩
      · exact ⟨_, fun _ => by simpa using ((Ring.Has.pointPow (.id _) S _).mul (hm _ t.1)).mono (by have := le x.1; omega)⟩
    · exact ⟨0, fun a => absurd a t⟩
  choose m' hm' using one
  simp only [formPoint, hρ, if_true]
  exact ⟨_, (Kind.has_glue fun t => (hm (.form t) (by simp [slice, hρ])).mono (le _)).add
    (Ring.Has.sum _ fun x hx => Kind.has_smul _ (hm' x (mem_filter.1 hx).2))⟩
end Program
end Setting
end LargeTables
