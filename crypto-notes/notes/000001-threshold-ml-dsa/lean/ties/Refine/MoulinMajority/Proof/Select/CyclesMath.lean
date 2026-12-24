import Mathlib
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # Walks on a cycle -/
namespace Refine.Moulin.Plan
open Rust
open Finset
variable {N : ℕ → Finset ℕ} {L : Finset ℕ} {v : ℕ → ℕ} {m : ℕ}

structure Walk (N : ℕ → Finset ℕ) (L : Finset ℕ) (v : ℕ → ℕ) (m : ℕ) : Prop where
  inj : ∀ i < m, ∀ j < m, v i = v j → i = j
  mem : ∀ i < m, v i ∈ L
  next : ∀ i, i + 1 < m → v (i + 1) ∈ N (v i)
theorem two_eq {s : Finset ℕ} {a b : ℕ} (h : #s = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) : s = {a, b} :=
  (eq_of_subset_of_card_le (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
    (by rw [h, card_pair hab])).symm
theorem Walk.closed (w : Walk N L v m) (symm : ∀ u x, x ∈ N u → u ∈ N x) (loop : ∀ u, u ∉ N u)
    (h2 : ∀ u ∈ L, #(N u ∩ L) = 2) (hm : 0 < m) (hl : N (v (m - 1)) ∩ L ⊆ (range m).image v) :
    ∀ i < m, ∀ x ∈ N (v i) ∩ L, ∃ j < m, x = v j ∧ (j = i + 1 ∨ i = j + 1 ∨ (i = 0 ∧ j + 1 = m) ∨ (j = 0 ∧ i + 1 = m)) := by
  have inner : ∀ i, i + 2 < m → N (v (i + 1)) ∩ L = {v i, v (i + 2)} := fun i hi =>
    two_eq (h2 _ (w.mem _ (by omega))) (mem_inter.2 ⟨symm _ _ (w.next i (by omega)), w.mem _ (by omega)⟩)
      (mem_inter.2 ⟨w.next (i + 1) hi, w.mem _ hi⟩) fun e => by have := w.inj i (by omega) (i + 2) hi e; omega
  have last : ∀ x ∈ N (v (m - 1)) ∩ L, ∃ j, j + 1 < m ∧ x = v j ∧ (j + 2 = m ∨ j = 0) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 (hl hx)
    have hj := mem_range.1 hj
    have hne : j ≠ m - 1 := fun e => loop _ (e ▸ (mem_inter.1 hx).1)
    refine ⟨j, by omega, rfl, ?_⟩
    by_contra hc
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have : v (m - 1) ∈ N (v (k + 1)) ∩ L := mem_inter.2 ⟨symm _ _ (mem_inter.1 hx).1, w.mem _ (by omega)⟩
    rw [inner k (by omega), mem_insert, mem_singleton] at this
    rcases this with e | e
    · have := w.inj _ (by omega) _ (by omega) e; omega
    · have := w.inj _ (by omega) _ (by omega) e; omega
  obtain ⟨a, b, hab, e⟩ := card_eq_two.1 (h2 _ (w.mem (m - 1) (by omega)))
  obtain ⟨ja, ha1, rfl, ha2⟩ := last a (by rw [e]; simp)
  obtain ⟨jb, hb1, rfl, hb2⟩ := last b (by rw [e]; simp)
  have hj : ja ≠ jb := fun h => hab (by rw [h])
  have h0 : v 0 ∈ N (v (m - 1)) ∩ L := by
    rw [e]; have : ja = 0 ∨ jb = 0 := by omega
    rcases this with rfl | rfl <;> simp
  have first : N (v 0) ∩ L = {v 1, v (m - 1)} :=
    two_eq (h2 _ (w.mem _ hm)) (mem_inter.2 ⟨w.next 0 (by omega), w.mem _ (by omega)⟩)
      (mem_inter.2 ⟨symm _ _ (mem_inter.1 h0).1, w.mem _ (by omega)⟩) fun e => by have := w.inj 1 (by omega) _ (by omega) e; omega
  intro i hi x hx
  by_cases hi0 : i = 0
  · subst hi0
    rw [first, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, by omega, rfl, by omega⟩
    · exact ⟨m - 1, by omega, rfl, by omega⟩
  by_cases hil : i = m - 1
  · subst hil
    obtain ⟨j, h1, rfl, h3⟩ := last x hx
    exact ⟨j, by omega, rfl, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  rw [inner k (by omega), mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨k, by omega, rfl, by omega⟩
  · exact ⟨k + 2, by omega, rfl, by omega⟩
theorem Walk.card (w : Walk N L v m) : #((range m).image v) = m := by
  rw [card_image_of_injOn fun i hi j hj e => w.inj i (by simpa using hi) j (by simpa using hj) e, card_range]
theorem card_odd (m : ℕ) : #((range m).filter (· % 2 = 1)) = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega
theorem half_le {C W : Finset ℕ} (symm : ∀ u x, x ∈ N u → u ∈ N x) (h2 : ∀ u ∈ C, #(N u ∩ C) = 2)
    (hW : ∀ u ∈ C, ∀ x ∈ N u ∩ C, u ∈ W ∨ x ∈ W) : #C ≤ 2 * #(W ∩ C) := by
  have h := card_mul_le_card_mul (s := C \ W) (t := W ∩ C) (m := 2) (n := 2) (fun a b => b ∈ N a)
    (fun a ha => by
      obtain ⟨hC, hn⟩ := mem_sdiff.1 ha
      rw [← h2 a hC]
      refine card_le_card fun x hx => ?_
      have := hW a hC x hx
      simp only [bipartiteAbove, mem_filter, mem_inter] at hx ⊢
      tauto)
    (fun b hb => by
      rw [← h2 b (mem_inter.1 hb).2]
      refine card_le_card fun x hx => ?_
      simp only [bipartiteBelow, mem_filter, mem_inter, mem_sdiff] at hx ⊢
      exact ⟨symm _ _ hx.2, hx.1.1⟩)
  have := card_sdiff_add_card_inter C W
  rw [inter_comm] at this
  omega
structure Going (N : ℕ → Finset ℕ) (L : Finset ℕ) (s : ℕ) (C T : Finset ℕ) (c m : ℕ) (v : ℕ → ℕ) : Prop where
  walk : Walk N L v m
  passed : C = (range m).image v
  taken : T = ((range m).filter (· % 2 = 1)).image v
  start : v 0 = s
  now : c ≠ 0 → v m = c ∧ c ∈ L ∧ c ∉ C ∧ (0 < m → c ∈ N (v (m - 1)))
  ended : c = 0 → 0 < m ∧ N (v (m - 1)) ∩ L ⊆ C
variable {s c : ℕ} {C T : Finset ℕ}
theorem Going.step (g : Going N L s C T c m v) (hc : c ≠ 0) {c' : ℕ}
    (h : ((N c ∩ L) \ (C ∪ {c}) = ∅ ∧ c' = 0) ∨ (c' ∈ (N c ∩ L) \ (C ∪ {c}) ∧ c' ≠ 0)) :
    Going N L s (C ∪ {c}) (if m % 2 = 1 then T ∪ {c} else T) c' (m + 1) (Function.update v (m + 1) c') := by
  obtain ⟨e, hL, hC, hN⟩ := g.now hc
  have u : ∀ i < m + 1, Function.update v (m + 1) c' i = v i := fun i hi => Function.update_of_ne (by omega) _ _
  have nc : ∀ i < m, v i ≠ v m := fun i hi x => hC (by rw [g.passed, ← e, ← x]; exact mem_image_of_mem _ (mem_range.2 hi))
  refine ⟨⟨fun i hi j hj x => ?_, fun i hi => ?_, fun i hi => ?_⟩, ?_, ?_, by rw [u 0 (by omega), g.start], fun h0 => ?_, fun h0 => ?_⟩
  · rw [u i hi, u j hj] at x
    by_cases a : i = m <;> by_cases b : j = m
    · omega
    · exact absurd (a ▸ x).symm (nc j (by omega))
    · exact absurd (b ▸ x) (nc i (by omega))
    · exact g.walk.inj i (by omega) j (by omega) x
  · rw [u i hi]
    by_cases a : i = m
    · rwa [a, e]
    · exact g.walk.mem i (by omega)
  · rw [u i (by omega), u _ hi]
    by_cases a : i + 1 = m
    · have := hN (by omega); rwa [← e, ← a] at this
    · exact g.walk.next i (by omega)
  · rw [image_congr (g := v) fun i hi => u i (by simpa using hi), range_add_one, image_insert, e, g.passed, union_comm]; rfl
  · rw [image_congr (g := v) fun i hi => u i (mem_range.1 (mem_filter.1 hi).1), range_add_one, filter_insert, g.taken]
    split_ifs
    · rw [image_insert, e, union_comm]; rfl
    · rfl
  · obtain ⟨h1, -⟩ := h.resolve_left fun x => h0 x.2
    obtain ⟨h2, h3⟩ := mem_sdiff.1 h1
    exact ⟨Function.update_self .., (mem_inter.1 h2).2, h3, fun _ => by
      rw [u _ (by omega), Nat.add_sub_cancel, e]; exact (mem_inter.1 h2).1⟩
  · obtain ⟨h1, -⟩ := h.resolve_right fun x => x.2 h0
    exact ⟨by omega, by rw [u _ (by omega), Nat.add_sub_cancel, e]; exact sdiff_eq_empty_iff_subset.1 h1⟩
structure Cycle (N : ℕ → Finset ℕ) (L C T : Finset ℕ) : Prop where
  nonempty : C.Nonempty
  sub : C ⊆ L
  taken : T ⊆ C
  closed : ∀ u ∈ C, N u ∩ L ⊆ C
  covers : ∀ u ∈ C, ∀ x ∈ N u ∩ L, u ∈ T ∨ x ∈ T
  half : 2 * #T ≤ #C + 1
theorem Going.cycle (g : Going N L s C T 0 m v) (symm : ∀ u x, x ∈ N u → u ∈ N x) (loop : ∀ u, u ∉ N u)
    (h2 : ∀ u ∈ L, #(N u ∩ L) = 2) : Cycle N L C (if m % 2 = 1 then T ∪ {s} else T) := by
  obtain ⟨hm, hl⟩ := g.ended rfl
  have k := g.walk.closed symm loop h2 hm (g.passed ▸ hl)
  have hin : ∀ i < m, v i ∈ C := fun i hi => by rw [g.passed]; exact mem_image_of_mem _ (mem_range.2 hi)
  have hT : ∀ i < m, i % 2 = 1 ∨ (i = 0 ∧ m % 2 = 1) → v i ∈ (if m % 2 = 1 then T ∪ {s} else T) := fun i hi h => by
    rcases h with h | ⟨rfl, h⟩
    · have : v i ∈ T := by rw [g.taken]; exact mem_image_of_mem _ (mem_filter.2 ⟨mem_range.2 hi, h⟩)
      split_ifs <;> simp [this]
    · simp [h, g.start]
  have hTC : T ⊆ C := by rw [g.taken, g.passed]; exact image_subset_image (filter_subset _ _)
  have hcT : #T ≤ m / 2 := by rw [g.taken, ← card_odd]; exact card_image_le
  have hall : ∀ u ∈ C, ∃ i < m, v i = u := fun u hu => by simpa [g.passed] using hu
  refine ⟨⟨_, hin 0 hm⟩, fun u hu => ?_, ?_, fun u hu x hx => ?_, fun u hu x hx => ?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := hall u hu; exact g.walk.mem i hi
  · split_ifs
    · exact union_subset hTC (by simpa [← g.start] using hin 0 hm)
    · exact hTC
  · obtain ⟨i, hi, rfl⟩ := hall u hu
    obtain ⟨j, hj, rfl, -⟩ := k i hi x hx; exact hin j hj
  · obtain ⟨i, hi, rfl⟩ := hall u hu
    obtain ⟨j, hj, rfl, h⟩ := k i hi x hx
    by_cases a : i % 2 = 1 ∨ (i = 0 ∧ m % 2 = 1)
    · exact .inl (hT i hi a)
    · exact .inr (hT j hj (by omega))
  · rw [g.passed, g.walk.card]
    split_ifs
    · have := card_union_le T {s}; rw [card_singleton] at this; omega
    · omega
structure Done (N : ℕ → Finset ℕ) (R L U : Finset ℕ) : Prop where
  sub : L ⊆ R
  closed : ∀ u ∈ L, N u ∩ R ⊆ L
  taken : U ⊆ R \ L
  covers : ∀ u ∈ R \ L, ∀ x ∈ N u ∩ R, u ∈ U ∨ x ∈ U
  least : ∀ W, (∀ u ∈ R, ∀ x ∈ N u ∩ R, u ∈ W ∨ x ∈ W) → #U ≤ #(W ∩ (R \ L))
theorem Done.start (N : ℕ → Finset ℕ) (R : Finset ℕ) : Done N R R ∅ :=
  ⟨subset_rfl, fun _ _ => inter_subset_right, by simp, by simp, by simp⟩
variable {R U : Finset ℕ}
theorem Done.same (d : Done N R L U) {u : ℕ} (hu : u ∈ L) : N u ∩ L = N u ∩ R :=
  (inter_subset_inter_left d.sub).antisymm (subset_inter inter_subset_left (d.closed u hu))
theorem Done.step (d : Done N R L U) (symm : ∀ u x, x ∈ N u → u ∈ N x) (h2 : ∀ u ∈ R, #(N u ∩ R) = 2)
    (y : Cycle N L C T) : Done N R (L \ C) (U ∪ T) := by
  have split : R \ (L \ C) = R \ L ∪ C := by
    ext x; have := @y.sub x; have := @d.sub x; simp only [mem_sdiff, mem_union]; tauto
  refine ⟨sdiff_subset.trans d.sub, fun u hu x hx => ?_, ?_, fun u hu x hx => ?_, fun W hW => ?_⟩
  · obtain ⟨h1, h3⟩ := mem_sdiff.1 hu
    exact mem_sdiff.2 ⟨d.closed u h1 hx, fun h => h3 (y.closed x h (mem_inter.2 ⟨symm _ _ (mem_inter.1 hx).1, h1⟩))⟩
  · rw [split]; exact union_subset_union d.taken y.taken
  · rw [split] at hu
    rcases mem_union.1 hu with h | h
    · have := d.covers u h x hx; simp only [mem_union]; tauto
    · have := y.covers u h x (by rwa [d.same (y.sub h)]); simp only [mem_union]; tauto
  · have same : ∀ u ∈ C, N u ∩ C = N u ∩ R := fun u hu => by
      rw [← d.same (y.sub hu)]
      exact (inter_subset_inter_left y.sub).antisymm (subset_inter inter_subset_left (y.closed u hu))
    have h1 := half_le (W := W) symm (fun u hu => by rw [same u hu, h2 u (d.sub (y.sub hu))])
      fun u hu x hx => hW u (d.sub (y.sub hu)) x (by rwa [← same u hu])
    have h3 := d.least W hW
    have h4 := card_union_le U T
    have h5 := y.half
    rw [split, inter_union_distrib_left, card_union_of_disjoint (disjoint_left.2 fun x a b =>
      (mem_sdiff.1 (mem_inter.1 a).2).2 (y.sub (mem_inter.1 b).2))]
    omega
end Refine.Moulin.Plan
