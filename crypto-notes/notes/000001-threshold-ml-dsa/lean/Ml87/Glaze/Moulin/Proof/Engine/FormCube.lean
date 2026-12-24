import Ml87.Glaze.Moulin.Proof.Engine.BaseEach
import Ml87.Glaze.Moulin.Proof.Engine.FormCalcQuiet
import Ml87.Glaze.Moulin.Proof.Engine.FormEnds
-- A copy of `Moulin.Proof.Engine.FormCube`, cut to what is used here, with no constant changed.
open Common Common.Coin Moulin.Base
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} (D : Scene G) (j : Party G)
attribute [local irreducible] family elt hidden poly co size len2 challenge interval lawOf lawD Coin.unif

section
theorem bijective_add {X : Type} [AddGroup X] (s : X) : Function.Bijective fun y => y + s := (Equiv.addRight s).bijective
theorem bijective_sub {X : Type} [AddGroup X] (s : X) : Function.Bijective fun y => y - s := (Equiv.subRight s).bijective
variable {X : Type} (μ : PMF X) {e : X → X} (he : Function.Bijective e) {F F' : X → ℝ≥0∞}
include he
theorem mean_moved (F : X → ℝ≥0∞) : mean μ F = ∑' y, μ (e y) * F (e y) :=
  ((Equiv.ofBijective e he).tsum_eq fun y => μ y * F y).symm
theorem moved_le (P : X → Prop) (h1 : ∀ y, P y → F' y = F (e y) ∧ μ y ≤ μ (e y)) (h0 : ∀ y, ¬ P y → F' y = 0) :
    mean μ F' ≤ mean μ F := by
  rw [mean_moved μ he F]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : P y
  · rw [(h1 y hy).1]; exact mul_le_mul_left (h1 y hy).2 _
  · rw [h0 y hy, mul_zero]; exact zero_le
theorem moved_ge (P : X → Prop) (h1 : ∀ y, P y → F' y = F (e y) ∧ μ (e y) ≤ μ y) (h0 : ∀ y, ¬ P y → F (e y) = 0) :
    mean μ F ≤ mean μ F' := by
  rw [mean_moved μ he F]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases hy : P y
  · rw [(h1 y hy).1]; exact mul_le_mul_left (h1 y hy).2 _
  · rw [h0 y hy, mul_zero]; exact zero_le
end

theorem cube_mono {Λ : ℕ} (hΛ : 0 < Λ) (z : ℤ) {z' : ℤ} (h : -(Λ : ℤ) ≤ z' ∧ z' < Λ) :
    lawOf (portLaw true) (interval (G := G) Λ) z ≤ lawOf (portLaw true) (interval (G := G) Λ) z' := by
  rw [lawOf_cube _ hΛ, lawOf_cube _ hΛ, if_pos h]
  split_ifs
  exacts [le_rfl, zero_le]
theorem cubes_mono {Λ : ℕ} (hΛ : 0 < Λ) {ι κ : Type} [Fintype ι] [Fintype κ] (y y' : ι → κ → ℤ)
    (h : ∀ l d, -(Λ : ℤ) ≤ y' l d ∧ y' l d < Λ) :
    lawD true (family fun _ => family fun _ => interval (G := G) Λ) y ≤
      lawD true (family fun _ => family fun _ => interval (G := G) Λ) y' := by
  rw [lawD_eq, lawOf_family, lawOf_family]
  refine prod_le_prod' fun l _ => ?_
  rw [lawOf_family, lawOf_family]
  exact prod_le_prod' fun d _ => cube_mono hΛ _ (h l d)
theorem elts_mono {Λ d : ℕ} (hΛ : 0 < Λ) (hd : 0 < d) {ι : Type} [Fintype ι] (y y' : ι → O) (hy : ∀ i, In d (y' i))
    (h : ∀ i (n : Fin (16384 / d)), -(Λ : ℤ) ≤ co (y' i) (d * n) ∧ co (y' i) (d * n) < Λ) :
    lawD true (family fun _ => elt d (interval (G := G) Λ)) y ≤ lawD true (family fun _ => elt d (interval (G := G) Λ)) y' := by
  rw [lawD_eq, lawOf_family, lawOf_family]
  refine prod_le_prod' fun i _ => ?_
  rw [lawOf_elt _ hd, lawOf_elt _ hd, if_pos (hy i)]
  split_ifs
  exacts [prod_le_prod' fun n _ => cube_mono hΛ _ (h i n), zero_le]
theorem drawCu_mono (y y' : Fin 3 → Fin 8 → ℤ) (h : ∀ l d, -(9 * 2 ^ 152 : ℤ) ≤ y' l d ∧ y' l d < 9 * 2 ^ 152) :
    lawD true (drawCu (G := G)) y ≤ lawD true (drawCu (G := G)) y' := by
  have hc : ((9 * 2 ^ 152 : ℕ) : ℤ) = 9 * 2 ^ 152 := by norm_num
  have := cubes_mono (G := G) (Λ := 9 * 2 ^ 152) (by norm_num) y y' fun l d => by rw [hc]; exact h l d
  rw [drawCu]
  exact this
/-- The program gives `y'` at least as often as `y`. -/
def Rises {α : Type} (p : PartyProg G α) (y y' : α) : Prop := lawD true p y ≤ lawD true p y'
theorem Rises.le {α : Type} {p : PartyProg G α} {y y' : α} (h : Rises p y y') : lawD true p y ≤ lawD true p y' := h
theorem whole_mono {Λ : ℕ} {L : ℤ} (hΛ : 0 < Λ) (e : (Λ : ℤ) = L) {ι : Type} [Fintype ι] (y y' : ι → O)
    (h : ∀ i, ∀ n < 16384, -L ≤ co (y' i) n ∧ co (y' i) n < L) : Rises (family fun _ => elt 1 (interval (G := G) Λ)) y y' :=
  elts_mono hΛ one_pos y y' (fun _ => (In_iff (one_dvd _)).2 fun i hi => absurd (one_dvd i) hi) fun i n =>
    e ▸ h i (1 * n) (by have := n.isLt; omega)
theorem drawCube_mono (y y' : Fin 2 → O) (h : ∀ i, ∀ n < 16384, -(3 * 2 ^ 47 : ℤ) ≤ co (y' i) n ∧ co (y' i) n < 3 * 2 ^ 47) :
    lawD true (drawCube (G := G)) y ≤ lawD true (drawCube (G := G)) y' := by
  refine Rises.le ?_
  rw [drawCube]
  exact whole_mono (by norm_num) (by norm_num) y y' h

theorem cu_le (s : Fin 3 → Fin 8 → ℤ) (W : (Fin 3 → Fin 8 → ℤ) → ℝ≥0∞) :
    mean (lawD true (drawCu (G := G))) (fun y => if ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d + s l d) then W (y + s) else 0) ≤
      mean (lawD true (drawCu (G := G))) fun y => if ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d) then W y else 0 := by
  refine moved_le _ (bijective_add s) (fun y => ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d + s l d))
    (fun y hy => ⟨?_, drawCu_mono _ _ fun l d => ?_⟩) fun y hy => if_neg hy
  · simp only [Pi.add_apply]
  · have := hy l d; unfold Inner at this; simp only [Pi.add_apply]; omega
theorem cu_ge (s : Fin 3 → Fin 8 → ℤ) (hs : ∀ l d, (s l d).natAbs ≤ 15 * 2 ^ 134) (W : (Fin 3 → Fin 8 → ℤ) → ℝ≥0∞) :
    (mean (lawD true (drawCu (G := G))) fun y => if ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d) then W y else 0) ≤
      mean (lawD true (drawCu (G := G))) fun y =>
        if ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d + s l d) then W (y + s) else 0 := by
  refine moved_ge _ (bijective_add s) (fun y => ∀ l d, Inner (9 * 2 ^ 152) (15 * 2 ^ 134) (y l d + s l d))
    (fun y hy => ⟨?_, drawCu_mono _ _ fun l d => ?_⟩) fun y hy => ?_
  · simp only [Pi.add_apply]
  · have h1 := hy l d; have := hs l d; unfold Inner at h1; omega
  · simp only [Pi.add_apply]; rw [if_neg hy]
theorem cube_le (s : Fin 2 → O) (W : (Fin 2 → O) → ℝ≥0∞) :
    mean (lawD true (drawCube (G := G))) (fun y =>
        if ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i - s i) n) then W (y - s) else 0) ≤
      mean (lawD true (drawCube (G := G))) fun y =>
        if ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i) n) then W y else 0 := by
  refine moved_le _ (bijective_sub s) (fun y => ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i - s i) n))
    (fun y hy => ⟨?_, drawCube_mono _ _ fun i n hn => ?_⟩) fun y hy => ?_
  · simp only [Pi.sub_apply]
  · have := hy i n hn; unfold Inner at this; simp only [Pi.sub_apply]; omega
  · rw [if_neg hy]
theorem cube_ge (s : Fin 2 → O) (hs : ∀ i, size (s i) ≤ 17 * 2 ^ 15) (W : (Fin 2 → O) → ℝ≥0∞) :
    (mean (lawD true (drawCube (G := G))) fun y =>
        if ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i) n) then W y else 0) ≤
      mean (lawD true (drawCube (G := G))) fun y =>
        if ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i - s i) n) then W (y - s) else 0 := by
  refine moved_ge _ (bijective_sub s) (fun y => ∀ i, ∀ n < 16384, Inner (3 * 2 ^ 47) (17 * 2 ^ 15) (co (y i - s i) n))
    (fun y hy => ⟨?_, drawCube_mono _ _ fun i n hn => ?_⟩) fun y hy => ?_
  · simp only [Pi.sub_apply]
  · have h1 := hy i n hn; have := size_le_iff.1 (hs i) n; rw [co_sub] at h1; unfold Inner at h1; omega
  · simp only [Pi.sub_apply]; rw [if_neg hy]

def unrest (x : FirstDraws G) : ℝ≥0∞ := mean (lawD true (Coin.unif (Coins G) : PartyProg G _)) fun c => if Calm D x c then 0 else 1
def tooLong (s : Crs G) (b : Fin 4 → O) (n : Fin 176 → O) : ℝ≥0∞ :=
  if (len2 (fun k => n k - cen π0 (pos Q (s.a k * b 0 + n k))) : ℝ) ≤ (2 ^ (59.05 : ℝ)) ^ 2 ∧ len2 b ≤ 1120 ^ 2 then 0 else 1
def spilt (c : Coin3) (v : Fin 4 → O) : ℝ≥0∞ :=
  if ∀ r : Fin 1, size (challenge c * (v 0 * (v 0))) ≤ 17 * 2 ^ 15 ∧
    size (challenge c * (nth v (3 + r) * v 0 + nth v (2 + r) * v 1)) ≤ 17 * 2 ^ 15 then 0 else 1
attribute [local irreducible] cen pos
theorem long_eq (s : Crs G) : long true s = mean (lawD true (drawList (G := G) 4 1 .small)) fun b =>
    mean (lawD true (drawList (G := G) 176 1 (.wide 16 9062201101803))) fun n => tooLong s b n := by
  unfold long drawList tooLong
  simp only [lawD_bind, lawD_pure, mean_bind, mean_pure]
theorem spill_eq (c : Coin3) : spill (G := G) c = mean (lawD true (drawList (G := G) 4 1 .small)) (spilt c) := by
  unfold spill drawList spilt
  rfl
theorem calm_le (n : Fin 176 → O) (b : Fin 4 → O) (c : Fin 44 → O) (loose : Inputs) (k : Coins G) :
    (if Calm D (sec j n b c loose) k then 0 else 1 : ℝ≥0∞) ≤ tooLong D.s b n + spilt k.2.2 b := by
  split_ifs with hc
  · exact zero_le
  unfold tooLong spilt
  split_ifs with h1 h2
  · refine absurd ⟨h1.1, fun r => ?_⟩ hc
    unfold own
    dsimp only
    split_ifs
    exacts [(h2 0).1, (h2 0).2]
  · exact le_add_self
  · exact le_self_add
  · exact le_self_add
theorem unrest_le (hT : Tails) (σ : Type) (h : Network G σ) (s : σ) :
    worth true h draws s (fun a _ => unrest D (a.sec j)) ≤ long true D.s + pow2 (-139) := by
  have hu : ∀ a : Draws G, unrest D (a.sec j) ≤
      tooLong D.s a.b a.n + mean (lawD true (Coin.unif (Coins G) : PartyProg G _)) fun k => spilt k.2.2 a.b := fun a => by
    rw [← mean_const (lawD true (Coin.unif (Coins G) : PartyProg G _)) (tooLong D.s a.b a.n), ← mean_add]
    exact mean_mono _ fun k _ => calm_le D j _ _ _ _ k
  unfold draws
  rw [worth_quiet_bind h s _ (quiet_drawList _ _ _)]
  simp only [worth_quiet_bind h s _ (quiet_drawList 4 1 .small)]
  refine le_trans (mean_mono _ fun n _ => mean_mono _ fun b _ => (?_ : _ ≤ tooLong D.s b n +
    mean (lawD true (Coin.unif (Coins G) : PartyProg G _)) fun k => spilt k.2.2 b)) ?_
  · refine (worth_mono_of h s (post := fun a => a.n = n ∧ a.b = b) (g' := fun _ _ => tooLong D.s b n +
      mean (lawD true (Coin.unif (Coins G) : PartyProg G _)) fun k => spilt k.2.2 b) ?_ fun a ha _ => ha.1 ▸ ha.2 ▸ hu a).trans
      (mean_le _ fun r _ => ?_)
    · exact ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ => ends_bind (ends_true _) fun _ _ =>
        ends_bind (ends_true _) fun _ _ => ends_pure ⟨rfl, rfl⟩
    · obtain ⟨_ | a, s'⟩ := r
      exacts [zero_le, le_rfl]
  · simp only [mean_add, mean_const]
    rw [mean_comm, ← long_eq, mean_comm]
    exact add_le_add le_rfl (mean_le _ fun k _ => by rw [← spill_eq]; exact (hT G).2 _)
end Moulin.Engine.Hiding
