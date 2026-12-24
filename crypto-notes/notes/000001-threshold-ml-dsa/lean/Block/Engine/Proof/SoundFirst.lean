import Block.Engine.Proof.CoinSpread
import Block.Engine.Proof.SoundRing
import Moulin.Proof.Engine.SoundFirst
open Common
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Sound.co_cen Sound.mean_exists_le Sound.mean_le_of_not Sound.mean_unif_equiv
  Sound.projection Sound.unif_congr co_cen)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Sound
open Classical Finset
open scoped ENNReal
variable {G : Setup}

def rows (c : Fin 256 → Slot G → Fin 16384 → Fin 4) : Fin 256 → Slot G × Fin 16384 → Fin 4 := fun r x => c r x.1 x.2
def rowsEquiv : (Fin 256 → Slot G → Fin 16384 → Fin 4) ≃ (Fin 256 → Slot G × Fin 16384 → Fin 4) where
  toFun := rows
  invFun u r s n := u r (s, n)
  left_inv _ := rfl
  right_inv _ := rfl

theorem proj_eq (D : Scene G) (v : Slot G → O) (i : Fin 3) (r : Fin 256) :
    D.proj v i r = ∑ x : Slot G × Fin 16384, ![0, 0, 1, -1] (rows (spread D.t.old D.c1) r x) *
      (if D.Has i x.1 then co (v x.1) x.2 else 0) := by
  unfold Scene.proj Scene.entry rows spread
  rw [Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with h
  · rw [Finset.sum_range (fun n => nth (fun n => ![0, 0, 1, -1] (D.c1.1 r (column D.t.old s) n)) n * co (v s) n)]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [nth, n.isLt]
  · simp

theorem fullLen_eq (D : Scene G) (V : Field G → O) (w : Part G → O) (i : Fin 3) :
    fullLen D V w i = ∑ x : Slot G × Fin 16384,
      ((if D.Has i x.1 then co (full D V w x.1) x.2 else 0 : ℤ) : ZMod (modOf i)).valMinAbs ^ 2 := by
  unfold fullLen len2
  rw [Fintype.sum_prod_type]
  have h1 : ∀ s : Slot G, ∑ n : Fin 16384,
      ((if D.Has i s then co (full D V w s) n else 0 : ℤ) : ZMod (modOf i)).valMinAbs ^ 2 =
      if D.Has i s then ∑ n ∈ range 16384, co (cen (modOf i) (full D V w s)) n ^ 2 else 0 := by
    intro s
    split_ifs with h
    · rw [Finset.sum_range (fun n => co (cen (modOf i) (full D V w s)) n ^ 2)]
      exact Finset.sum_congr rfl fun n _ => by rw [co_cen _ _ n.isLt]
    · simp
  rw [Fintype.sum_congr _ _ h1, ← Finset.sum_filter]
  exact (Finset.sum_subtype (p := fun s => D.Has i s) (univ.filter fun s => D.Has i s) (fun s => by simp)
    (fun s => ∑ n ∈ range 16384, co (cen (modOf i) (full D V w s)) n ^ 2)).symm

theorem full_c1 (D : Scene G) (V : Field G → O) (w : Part G → O) (c : Coin1 G) :
    full { D with c1 := c } V w = full D V w := by
  funext s; cases s <;> rfl
theorem Has_c1 (D : Scene G) (c : Coin1 G) : Scene.Has { D with c1 := c } = D.Has := by
  funext i s; cases s <;> rfl
theorem mask_c1 (D : Scene G) (V : Field G → O) (w : Part G → O) (c : Coin1 G) :
    mask { D with c1 := c } V w = mask D V w := rfl
theorem fullLen_c1 (D : Scene G) (V : Field G → O) (w : Part G → O) (c : Coin1 G) (i : Fin 3) :
    fullLen { D with c1 := c } V w i = fullLen D V w i := by
  rw [fullLen_eq, fullLen_eq, Has_c1, full_c1]

def vec (D : Scene G) (V : Field G → O) (w : Part G → O) (i : Fin 3) (x : Slot G × Fin 16384) : ℤ :=
  if D.Has i x.1 then co (full D V w x.1) x.2 else 0
def ymv (D : Scene G) (V : Field G → O) (w : Part G → O) (i : Fin 3) (r : Fin 256) : ℤ :=
  ∑ j ∈ range 128, co (nth (mask D V w) (2 * i + r / 128)) (128 * (r % 128) + j)
theorem image_c1 (D : Scene G) (V : Field G → O) (w : Part G → O) (c : Coin1 G) (i : Fin 3) (r : Fin 256) :
    image { D with c1 := c } V w i r = ∑ x, ![0, 0, 1, -1] (rowsEquiv (spread D.t.old c) r x) * vec D V w i x + ymv D V w i r := by
  unfold image; rw [proj_eq, Has_c1, full_c1, mask_c1, add_comm]; rfl
theorem len_le_mod (b : Bool) (i : Fin 3) : Real.sqrt (((128 ^ 2 * theta b i : ℤ) : ℝ) / 25) ≤ (modOf i : ℝ) / 4 := by
  rw [Real.sqrt_le_left (by positivity)]
  cases b <;> fin_cases i <;> norm_num [theta, modOf, projCap]
theorem theta_pos (b : Bool) (i : Fin 3) : (0 : ℝ) < ((128 ^ 2 * theta b i : ℤ) : ℝ) := by
  cases b <;> fin_cases i <;> norm_num [theta, projCap]

theorem firstCoin : FirstCoin := by
  intro G D V w hT
  unfold odds Bad1
  refine (mean_exists_le (ι := Fin 3) (d1 := fun _ => Classical.propDecidable _)
    (d2 := fun _ _ => Classical.propDecidable _) _ _).trans ?_
  rw [show (3 : ℝ≥0∞) * pow2 (-136.66) = ∑ _i : Fin 3, pow2 (-136.66) by simp]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hlong : 128 ^ 2 * theta D.L.block i ≤ 25 * fullLen D V w i
  swap
  · refine le_of_eq_of_le (mean_le_of_not _ ?_) (by positivity)
    intro c h
    exact hlong (fullLen_c1 D V w c.1 i ▸ h.1)
  set b : ℝ := Real.sqrt (((128 ^ 2 * theta D.L.block i : ℤ) : ℝ) / 25) with hb
  let F : (Fin 256 → Slot G × Fin 16384 → Fin 4) → ℝ≥0∞ := fun u =>
    if ((∑ r, ((∑ x, ![0, 0, 1, -1] (u r x) * vec D V w i x + ymv D V w i r : ℤ) : ZMod (modOf i)).valMinAbs ^ 2 : ℤ)
      : ℝ) ≤ 25 * b ^ 2 then 1 else 0
  have hb2 : b ^ 2 = ((128 ^ 2 * theta D.L.block i : ℤ) : ℝ) / 25 := Real.sq_sqrt (div_pos (theta_pos _ i) (by norm_num)).le
  have h25 : 25 * b ^ 2 = ((128 ^ 2 * theta D.L.block i : ℤ) : ℝ) := by rw [hb2]; ring
  refine (congrArg (mean _) (funext fun c => ?_) : _ = mean _ fun c : Coins G => F (rowsEquiv (spread D.t.old c.1))).trans_le ?_
  · unfold F
    split_ifs with h1 h2 h2
    · rfl
    · simp only [image_c1] at h1
      exact absurd (by rw [h25]; exact_mod_cast h1.2) h2
    · rw [h25] at h2
      exact absurd ⟨by rw [fullLen_c1]; exact hlong, by simp only [image_c1]; exact_mod_cast h2⟩ h1
    · rfl
  let i0 : Fintype (Fin 256 → Slot G → Fin 16384 → Fin 4) := Fintype.ofFinite _
  have same (u u' : Fin 256 → Slot G → Fin 16384 → Fin 4) (e : ∀ r s, Among D.t.old s → u r s = u' r s) :
      F (rowsEquiv u) = F (rowsEquiv u') := by
    have (r : Fin 256) : ∑ x, ![0, 0, 1, -1] (rowsEquiv u r x) * vec D V w i x =
        ∑ x, ![0, 0, 1, -1] (rowsEquiv u' r x) * vec D V w i x := Finset.sum_congr rfl fun x _ => by
      unfold vec
      split_ifs with h
      · rw [show rowsEquiv u r x = rowsEquiv u' r x from congrFun (e r x.1 h.among) x.2]
      · rw [mul_zero, mul_zero]
    simp only [F, this]
  rw [mean_spread (rankIn_inj hT) (fun u => F (rowsEquiv u)) same, mean_unif_equiv rowsEquiv F]
  have hP := projection (Slot G × Fin 16384) (modOf i) b (vec D V w i) (ymv D V w i)
    (Real.sqrt_pos.2 (div_pos (theta_pos _ i) (by norm_num))) (by linarith [len_le_mod D.L.block i]) (by
      rw [hb2, div_le_iff₀ (by norm_num)]
      have h : ((128 ^ 2 * theta D.L.block i : ℤ) : ℝ) ≤ 25 * (fullLen D V w i : ℝ) := by exact_mod_cast hlong
      rw [fullLen_eq] at h
      simp only [vec]
      linarith)
  exact le_of_eq_of_le (congrArg₂ mean (unif_congr _ _ _) rfl) hP
end MoulinBlock.Engine.Sound
