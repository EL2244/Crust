import Refine.Nunatak.EngineField
import Nunatak.Engine.Statement.CheckField
import Nunatak.Engine.Proof.Check.Basics
/-! # The check at the engine's sizes reads few nodes, draws and values -/
noncomputable section
namespace Refine.Nunatak.Engine
open _root_.Nunatak.Engine _root_.Nunatak.Engine.Check Finset

theorem least_le' {e m B : ℕ} (hB : 1 ≤ B) (h : m ≤ B ^ (e + 1)) : least e m ≤ B := Nat.sInf_le ⟨hB, h⟩
theorem before_le' {ns : ℕ} (h : ns ≤ 2 ^ 20) (k : ℕ) (h₁ : 1 ≤ k) (h₄ : k ≤ 4) : before ns k ≤ 32 ^ (5 - k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : k = 0
    · subst e; simp only [before, if_true]; omega
    have b := ih (by omega) (by omega)
    obtain ⟨p, q⟩ := least_spec (4 - k) (before ns k)
    have l : least (4 - k) (before ns k) ≤ 32 := least_le' (by norm_num) (by rwa [show 4 - k + 1 = 5 - k by omega])
    simp only [before, if_neg e]
    generalize least (4 - k) (before ns k) = L at *
    have : L ^ (4 - k) ≤ 32 ^ (4 - k) := Nat.pow_le_pow_left l _
    rw [show 5 - (k + 1) = 4 - k by omega]
    refine le_trans (Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul p).2 ?_)) this
    rw [pow_succ] at q
    rw [Nat.succ_mul]; omega
theorem width_le' {ns : ℕ} (h : ns ≤ 2 ^ 20) {k : ℕ} (h₁ : 1 ≤ k) (h₄ : k ≤ 4) : width ns k ≤ 32 :=
  least_le' (by norm_num) (by rw [show 4 - k + 1 = 5 - k by omega]; exact before_le' h k h₁ h₄)
theorem count_le' {ns : ℕ} (h : ns ≤ 2 ^ 20) {k : ℕ} (h₄ : k ≤ 4) : count ns k ≤ 64 := by
  unfold count
  split_ifs with a b
  · omega
  · have := width_le' h (k := 4) (by omega) le_rfl; omega
  · have := width_le' h (k := k) (by omega) h₄; omega
theorem offset_le {ns : ℕ} (h : ns ≤ 2 ^ 20) {k : ℕ} (h₄ : k ≤ 5) : offset ns k ≤ 64 * k := by
  induction k with
  | zero => rfl
  | succ k ih => have := ih (by omega); have := count_le' h (k := k) (by omega); simp only [offset]; omega

variable {E K : Type} [Field E] [CommRing K] {nd nd' : ℕ → E} (φ : K →+* E) {pr : List ℕ}
theorem takeAt_congr {a b : ℕ} {g g' : ℕ → E} (z : E) (hn : ∀ k ≤ b, nd k = nd' k) (hg : ∀ k, a ≤ k → k ≤ b → g k = g' k) :
    takeAt nd a b g z = takeAt nd' a b g' z := by
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨x, y⟩ := mem_Icc.1 hk
  rw [hg k x y]
  congr 1
  refine prod_congr rfl fun m hm => ?_
  rw [hn k y, hn m (mem_Icc.1 (mem_of_mem_erase hm)).2]
variable (h : pr.sum ≤ 2 ^ 20) (hn : ∀ k ≤ 64, nd k = nd' k)
include h hn
theorem vecAt_nodes (c : ℕ → E) (t : ℕ → K) (pts : Fin 5 → E) (k : ℕ) (hk : k ≤ 4) :
    vecAt φ nd pr c t pts k = vecAt φ nd' pr c t pts k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    simp only [vecAt]; congr 1; funext s; unfold fold₁
    rw [takeAt_congr _ (fun k _ => hn k (by omega)) fun _ _ _ => rfl]
  | more k _ ih =>
    simp only [vecAt]
    rw [ih (by omega)]
    congr 1; funext e; unfold Check.fold
    have := width_le' h (k := k + 1) (by omega) (by omega)
    rw [takeAt_congr _ (fun k _ => hn k (by omega)) fun _ _ _ => rfl]
theorem claimAt_nodes (l : ℕ → K) (w : ℕ → E) {g g' : ℕ → ℕ → E} (pts : Fin 5 → E)
    (hg : ∀ k ≤ 4, ∀ y ≤ 64, g k y = g' k y) (k : ℕ) (hk : k ≤ 4) :
    claimAt φ nd pr l w g pts k = claimAt φ nd' pr l w g' pts k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    simp only [claimAt]
    exact takeAt_congr _ (fun k _ => hn k (by omega)) fun y _ _ => by
      unfold shares₀; rw [hg 0 (by omega) y (by omega)]
  | more k _ ih =>
    simp only [claimAt]
    have := width_le' h (k := k + 1) (by omega) (by omega)
    refine takeAt_congr _ (fun k _ => hn k (by omega)) fun y _ _ => ?_
    unfold sharesL
    rw [ih (by omega), hg (k + 1) (by omega) y (by omega),
      sum_congr rfl fun m hm => hg (k + 1) (by omega) m (by have := (mem_Icc.1 hm).2; omega)]
theorem pairOf_nodes (c : ℕ → E) (t l : ℕ → K) (w : ℕ → E) {g g' : ℕ → ℕ → E} (p₀ : E) (pts : Fin 5 → E)
    (hg : ∀ k ≤ 4, ∀ y ≤ 64, g k y = g' k y) : pairOf φ nd pr c t l w g p₀ pts = pairOf φ nd' pr c t l w g' p₀ pts := by
  have := width_le' h (k := 4) (by omega) le_rfl
  unfold pairOf
  dsimp only
  rw [vecAt_nodes φ h hn c t pts 4 le_rfl, claimAt_nodes φ h hn l w pts hg 4 le_rfl]
  congr 1
  · exact takeAt_congr _ (fun k _ => hn k (by omega)) fun _ _ _ => rfl
  · refine takeAt_congr _ (fun k _ => hn k (by omega)) fun y _ _ => ?_
    unfold sharesL
    rw [hg 4 le_rfl y (by omega), sum_congr rfl fun m hm => hg 4 le_rfl m (by have := (mem_Icc.1 hm).2; omega)]
omit h hn in
theorem posOf_le (ns k y : ℕ) : posOf ns k y ≤ y := by unfold posOf; split_ifs <;> omega
theorem pair₁_congr (u l : ℕ → K) (w : ℕ → E) {st st' : ℕ → E} (pts : Fin 5 → E) (hs : ∀ p < 512, st p = st' p) :
    pair₁ φ nd pr u l w st pts = pair₁ φ nd' pr u l w st' pts := by
  unfold pair₁
  rw [hs _ (by have := offset_le h (k := 4) (by omega); omega)]
  refine pairOf_nodes φ h hn _ _ _ _ _ _ fun k hk y hy => hs _ ?_
  have := offset_le h (k := k) (by omega); have := posOf_le pr.sum k y
  split_ifs <;> omega
theorem pair₂_congr (v l : ℕ → K) (w : ℕ → E) {m m' : Fin 5 → ℕ → E} (pv : E) (pts : Fin 5 → E)
    (hm : ∀ k, ∀ p ≤ 64, m k p = m' k p) : pair₂ φ nd pr v l w m pv pts = pair₂ φ nd' pr v l w m' pv pts := by
  refine pairOf_nodes φ h hn _ _ _ _ _ _ fun k hk y hy => ?_
  unfold given₂
  split
  · exact hm _ _ ((posOf_le _ _ _).trans hy)
  · rfl
theorem level_congr (u v l₁ l₂ l₁' l₂' : ℕ → K) (w : ℕ → E) {st st' : ℕ → E} (pv : E) (pts : Fin 5 → E)
    (hs : ∀ p < 512, st p = st' p) (i : Fin 5) :
    level φ nd pr u v l₁ l₂ w st pv pts i = level φ nd' pr u v l₁' l₂' w st' pv pts i := by
  funext p
  have i4 : i.val ≤ 4 := by omega
  have c := count_le' h i4
  have o := offset_le h (k := i.val) (by omega)
  have o4 := offset_le h (k := 4) (by omega)
  have w4 := width_le' h (k := 4) (by omega) le_rfl
  unfold level
  by_cases e : p < count pr.sum i
  swap; · rw [if_neg e, if_neg e]
  rw [if_pos e, if_pos e, hs _ (by split_ifs <;> omega)]
  have node : nodeAt pr.sum i p ≤ 64 := by
    unfold count at e; unfold nodeAt
    by_cases a : i.val = 0
    · rw [if_pos a] at e ⊢; omega
    rw [if_neg a] at e ⊢
    by_cases b : i.val = 4
    · rw [if_pos b] at e ⊢; split_ifs <;> omega
    · rw [if_neg b] at e ⊢; have := width_le' h (k := i.val) (by omega) i4; split_ifs <;> omega
  rw [hn _ node]
  congr 1
  unfold value
  dsimp only
  rw [vecAt_nodes φ h hn _ u pts i i4, vecAt_nodes φ h hn _ v pts i i4, hs _ (by omega)]
  have t (a b : ℕ) (hb : b ≤ 64) (g : ℕ → E) (z : E) : takeAt nd a b g z = takeAt nd' a b g z :=
    takeAt_congr _ (fun k _ => hn k (by omega)) fun _ _ _ => rfl
  split_ifs with a b
  · simp only [t 1 16 (by omega)]
  · simp only [t 0 _ (by omega : width pr.sum 4 ≤ 64)]
  · have := width_le' h (k := i.val) (by omega) i4
    simp only [t 1 _ (by omega : width pr.sum i ≤ 64)]
omit hn

/-! ## On GF(2^256) -/

/-- A bit as an element of GF(2^256). -/
abbrev gfBit : ZMod 2 →+* GF := ZMod.castHom (dvd_refl 2) GF
omit h in
theorem nodes_gf (k : ℕ) (hk : k ≤ 64) : gfOf k = Field.nodes gfField k := by
  unfold Field.nodes; rw [dif_pos (by omega)]; rfl
theorem pair₁_gf (u l : ℕ → ZMod 2) (w : ℕ → GF) {d : ℕ → GF} {st : Stream gfField} (pts : Fin 5 → GF)
    (hs : ∀ j : Fin 512, st j = d j) : pair₁ gfBit gfOf pr u l w d pts = Field.pair₁ gfField pr u l w st pts :=
  pair₁_congr gfBit h nodes_gf u l w pts fun p hp => by unfold Field.stream; rw [dif_pos hp, hs]
theorem pair₂_gf (v l : ℕ → ZMod 2) (w : ℕ → GF) {m : Fin 5 → ℕ → GF} {M : Fin 5 → LevelVals gfField} (pv : GF)
    (pts : Fin 5 → GF) (hm : ∀ k (p : Fin 128), M k p = m k p) :
    pair₂ gfBit gfOf pr v l w m pv pts = Field.pair₂ gfField pr v l w M pv pts :=
  pair₂_congr gfBit h nodes_gf v l w pv pts fun k p hp => by unfold Field.vals; rw [dif_pos (by omega), hm]
theorem level_gf (u v l₁ l₂ l₁' l₂' : ℕ → ZMod 2) (w : ℕ → GF) {d : ℕ → GF} {st : Stream gfField} (pv : GF) (pts : Fin 5 → GF)
    (hs : ∀ j : Fin 512, st j = d j) (i : Fin 5) (p : Fin 128) :
    level gfBit gfOf pr u v l₁ l₂ w d pv pts i p = Field.level gfField pr u v l₁' l₂' w st pv pts i p :=
  congrFun (level_congr gfBit h nodes_gf u v l₁ l₂ l₁' l₂' w pv pts
    (fun p hp => by unfold Field.stream; rw [dif_pos hp, hs]) i) p
omit h in
theorem point_not_node (z : gfField.Point) : ¬ IsNode gfOf z.1 := fun ⟨k, hk, e⟩ => z.2 ⟨k, hk⟩ e.symm

end Refine.Nunatak.Engine
