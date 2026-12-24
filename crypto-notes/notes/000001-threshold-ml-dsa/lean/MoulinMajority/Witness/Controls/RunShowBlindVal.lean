import MoulinMajority.Witness.Controls.RunShowBlindSteps
import MoulinMajority.Witness.Controls.RunShowBlindSwap
open Common.Hop Shared.Gauss Moulin
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

variable (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair)

theorem avg_fsum' {β ι : Type} (p : PMF β) (s : Finset ι) (f : ι → β → ℝ≥0∞) :
    avg p (fun a => ∑ n ∈ s, f n a) = ∑ n ∈ s, avg p (f n) := by
  unfold avg
  simp only [Finset.mul_sum]
  exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable

theorem stepC_setV (x : Move G3) (w : World G3) (v : Fp) (b : Bool) :
    stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some v, b) : (U1 G3).σ)) =
      (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some 0, b) : (U1 G3).σ))).map
        (fun y => (y.1, y.2.1, ((some v, y.2.2.2) : (U1 G3).σ))) := by
  simp only [stepC, StateT.run]
  rw [(good_answer mem lock T δ x w).1 v b, PMF.map_comp, PMF.map_comp]
  rfl

theorem stepC_state (x : Move G3) (w : World G3) (v : Fp) (b : Bool) :
    ∀ y ∈ (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some v, b) : (U1 G3).σ))).support,
      y.2.2 = ((some v, y.2.2.2) : (U1 G3).σ) ∧ (b = true → y.2.2.2 = true) := by
  intro y hy
  rw [stepC_setV] at hy
  obtain ⟨y', hy', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy'
  exact ⟨rfl, ((good_answer mem lock T δ x w).2 b z hz).2⟩

theorem stepC_prefix (x : Move G3) (w : World G3) (v : Fp) (b : Bool) :
    ∀ y ∈ (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some v, b) : (U1 G3).σ))).support,
      y.2.1.committed = w.committed ++ y.2.1.committed.drop w.committed.length := by
  intro y hy
  have h := stepC_swap mem lock T δ w w.committed rfl x v b
  have hw : ({ w with committed := w.committed } : World G3) = w := rfl
  rw [hw] at h
  rw [h, PMF.support_map] at hy
  obtain ⟨y', -, rfl⟩ := hy
  simp only [swapPassed, List.drop_left']
theorem avg_congr_supp {β : Type} (p : PMF β) (f g : β → ℝ≥0∞) (h : ∀ x ∈ p.support, f x = g x) : avg p f = avg p g := by
  unfold avg
  refine tsum_congr fun x => ?_
  by_cases hx : x ∈ p.support
  · rw [h x hx]
  · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]

theorem valR_lost (A : Prog (Move G3) Move.Reply Fp) :
    ∀ (w : World G3) (v : Fp), valR mem lock T δ A (w, ((some v, true) : (U1 G3).σ)) = 0 := by
  induction A with
  | ret a => intro w v; simp [valR, pay1]
  | draw q k ih =>
    intro w v
    simp only [valR] at ih ⊢
    rw [val_draw]
    simp only [ih]
    exact Tool.Hyb.avg_const _ _
  | ask x k ih =>
    intro w v
    simp only [valR] at ih ⊢
    rw [val_ask]
    refine (avg_congr_supp _ _ (fun _ => 0) fun r hr => ?_).trans (Tool.Hyb.avg_const _ _)
    obtain ⟨h1, h2⟩ := stepC_state mem lock T δ x w v true r hr
    rw [show r.2 = (r.2.1, r.2.2) from rfl, h1, h2 rfl]
    exact ih r.1 r.2.1 v

theorem valR_swap (A : Prog (Move G3) Move.Reply Fp) :
    ∀ (w : World G3) (p : List (SessionId G3 × (Party G3 → OutputShares))), p.map (·.1) = w.committed.map (·.1) → ∀ (v : Fp) (b : Bool),
      valR mem lock T δ A ({ w with committed := p }, ((some v, b) : (U1 G3).σ)) =
        valR mem lock T δ A (w, ((some v, b) : (U1 G3).σ)) := by
  induction A with
  | ret a => intro w p hp v b; simp only [valR, val_ret]
  | draw q k ih =>
    intro w p hp v b
    simp only [valR] at ih ⊢
    rw [val_draw, val_draw]
    simp only [ih _ w p hp v b]
  | ask x k ih =>
    intro w p hp v b
    simp only [valR] at ih ⊢
    rw [val_ask, val_ask, stepC_swap mem lock T δ w p hp x v b, Tool.Hyb.avg_map]
    refine avg_congr_supp _ _ _ fun r hr => ?_
    obtain ⟨h1, -⟩ := stepC_state mem lock T δ x w v b r hr
    have hpre := stepC_prefix mem lock T δ x w v b r hr
    dsimp only [Function.comp]
    rw [show r.2 = (r.2.1, r.2.2) from rfl, h1]
    have hk : (p ++ r.2.1.committed.drop w.committed.length).map (·.1) = r.2.1.committed.map (·.1) := by
      conv_rhs => rw [hpre]
      rw [List.map_append, List.map_append, hp]
    exact ih r.1 r.2.1 _ hk v r.2.2.2

theorem valR_sum (A : Prog (Move G3) Move.Reply Fp) :
    ∀ (w : World G3) (b : Bool), ∑ g : Fp, valR mem lock T δ A (w, ((some g, b) : (U1 G3).σ)) ≤ 1 := by
  induction A with
  | ret a =>
    intro w b
    simp only [valR, val_ret, pay1]
    calc ∑ g : Fp, (if b = false ∧ (some g : Option Fp) = some a then (1 : ℝ≥0∞) else 0)
        ≤ ∑ g : Fp, (if g = a then (1 : ℝ≥0∞) else 0) := Finset.sum_le_sum fun g _ => by
          split_ifs with h1 h2 <;> simp_all
      _ = 1 := by simp
  | draw q k ih =>
    intro w b
    simp only [valR] at ih ⊢
    simp only [val_draw]
    rw [← avg_fsum']
    exact (Tool.Hyb.avg_mono _ fun β => ih β w b).trans (Tool.Hyb.avg_const _ _).le
  | ask x k ih =>
    intro w b
    simp only [valR] at ih ⊢
    simp only [val_ask]
    have e (g : Fp) : avg (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some g, b) : (U1 G3).σ)))
        (fun r => Hop.val (stepC mem lock Task.plan (redrawnMode T δ)) (fun a z => pay1 G3 a z.2) (k r.1) r.2) =
        avg (stepC mem lock Task.plan (redrawnMode T δ) x (w, ((some 0, b) : (U1 G3).σ))) (fun r =>
          Hop.val (stepC mem lock Task.plan (redrawnMode T δ)) (fun a z => pay1 G3 a z.2) (k r.1)
            (r.2.1, ((some g, r.2.2.2) : (U1 G3).σ))) := by
      rw [stepC_setV mem lock T δ x w g b]; erw [Tool.Hyb.avg_map]; rfl
    rw [Finset.sum_congr rfl fun g _ => e g, ← avg_fsum']
    refine le_trans (Tool.Hyb.avg_mono _ ?_) (Tool.Hyb.avg_const _ (1 : ℝ≥0∞)).le
    intro r
    exact ih r.1 r.2.1 r.2.2.2

theorem blind_of : Blind mem lock := by
  intro T δ A w
  refine ⟨fun g => valR mem lock T δ A (w, ((some g, false) : (U1 G3).σ)), valR_sum mem lock T δ A w false,
    fun w' hw v b => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hw' : w' = { w with committed := w'.committed } := by
    rcases w with ⟨r0, g0, t0, p0⟩
    rcases w' with ⟨r1, g1, t1, p1⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    rfl
  rw [hw', valR_swap mem lock T δ A w w'.committed h4.symm v b]
  cases b
  · rfl
  · exact valR_lost mem lock T δ A w v

theorem blind_show' : Blind own false := blind_of own false
theorem blind_lock' : Blind (memberC false true true) true := blind_of (memberC false true true) true
end MoulinMajority.Ablation.Game
