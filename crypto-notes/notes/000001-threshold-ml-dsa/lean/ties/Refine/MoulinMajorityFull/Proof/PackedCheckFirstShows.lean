import Refine.MoulinMajorityFull.Proof.PackedCheckFirstCl
open MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

variable {V : View}

def View.showCl (V : View) (k sh : ℕ) : List Cl := (List.range (V.values sh)).flatMap (V.cl k sh)

def ShowsAt (k c : ℕ) (ρ σ : Kp) (V : View) (j : ℕ) : Run :=
  ((List.range j).flatMap (V.showCl k)).foldl (Run.step k c ρ fun s => σ ^ (s + 1)) Run.init

theorem showsAt_succ (k c : ℕ) (ρ σ : Kp) (j : ℕ) :
    ShowsAt k c ρ σ V (j + 1) = ValuesAt c ρ σ V k j (ShowsAt k c ρ σ V j) (V.values j) := by
  unfold ShowsAt ValuesAt View.showCl
  rw [range_flatMap_succ, List.foldl_append]

theorem showsAt_all (k c : ℕ) (ρ σ : Kp) : ShowsAt k c ρ σ V V.shows = Run.of k c ρ σ V := rfl

theorem showCl_side {k sh : ℕ} (h : 0 < (V.kind sh).side) :
    V.showCl k sh = (List.range (V.values sh)).map fun i => ⟨V.kind sh, V.prods sh i, V.v sh i, V.zOf k sh i, V.out sh i⟩ := by
  unfold View.showCl
  have h1 : V.kind sh ≠ .square := fun e => by rw [e] at h; exact absurd h (by decide)
  have h2 : V.kind sh ≠ .masked := fun e => by rw [e] at h; exact absurd h (by decide)
  have e : V.cl k sh = fun i => [⟨V.kind sh, V.prods sh i, V.v sh i, V.zOf k sh i, V.out sh i⟩] :=
    funext fun i => cl_other h1 h2 k i
  rw [e]
  induction (List.range (V.values sh)) with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl
theorem zipIdx_map_range {β : Type} (g : ℕ → β) (n a : ℕ) :
    ((List.range n).map g).zipIdx a = (List.range n).map fun j => (g j, a + j) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp [List.getElem_zipIdx]

theorem sum_map_range (g : ℕ → Kp) (n : ℕ) : ((List.range n).map g).sum = ∑ j ∈ range n, g j := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

theorem show_z (k c : ℕ) (ρ σ : Kp) (sh : ℕ) (q : Run) :
    (ValuesAt c ρ σ V k sh q (V.values sh)).z = q.z + if 0 < (V.kind sh).side then
      ∑ j ∈ range (V.values sh), ρ ^ (q.claims + 1 + j) * ∑ s ∈ range k, V.out sh (k * j + s) • σ ^ (s + 1) else 0 := by
  have e : ValuesAt c ρ σ V k sh q (V.values sh) = (V.showCl k sh).foldl (Run.step k c ρ fun s => σ ^ (s + 1)) q := rfl
  rw [e, fold_z]
  congr 1
  split_ifs with h
  · rw [showCl_side h, zipIdx_map_range, List.map_map, sum_map_range]
    refine sum_congr rfl fun j _ => ?_
    simp only [Function.comp, View.zOf, if_pos h]
    ring_nf
  · have hz : ∀ y ∈ V.showCl k sh, y.z = 0 := by
      intro y hy
      unfold View.showCl at hy
      obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hy
      unfold View.cl at hi
      split at hi
      · simp at hi; rcases hi with rfl | rfl <;> rfl
      · simp at hi; subst hi; rfl
      · simp at hi; subst hi; simp [View.zOf, h]
    rw [List.sum_eq_zero]
    intro a ha
    obtain ⟨⟨y, j⟩, hyj, rfl⟩ := List.mem_map.1 ha
    have hy : y ∈ V.showCl k sh := by
      obtain ⟨-, -, e⟩ := List.mem_zipIdx hyj
      rw [e]; exact List.getElem_mem _
    simp [hz y hy]
theorem fold_grow {k c : ℕ} {ρ : Kp} {f : ℕ → Kp} (L : List Cl) (q : Run) :
    q.x.length ≤ (L.foldl (Run.step k c ρ f) q).x.length ∧ q.y.length ≤ (L.foldl (Run.step k c ρ f) q).y.length ∧
      q.claims ≤ (L.foldl (Run.step k c ρ f) q).claims ∧ q.mixed ≤ (L.foldl (Run.step k c ρ f) q).mixed := by
  induction L generalizing q with
  | nil => simp
  | cons a L ih =>
    rw [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := ih (Run.step k c ρ f q a)
    refine ⟨le_trans (by simp [Run.step]) h1, le_trans (by simp [Run.step]) h2, le_trans (by simp [Run.step]) h3,
      le_trans ?_ h4⟩
    simp only [Run.step]; split_ifs <;> omega

theorem showCl_length (k sh : ℕ) : V.values sh ≤ (V.showCl k sh).length := by
  unfold View.showCl
  rw [List.length_flatMap]
  have : ∀ i, 1 ≤ (V.cl k sh i).length := fun i => by unfold View.cl; split <;> simp
  calc V.values sh = ((List.range (V.values sh)).map fun _ => 1).sum := by simp
    _ ≤ ((List.range (V.values sh)).map fun i => (V.cl k sh i).length).sum :=
      List.sum_le_sum fun i _ => this i
end Refine.MoulinMajorityFull.Packed
