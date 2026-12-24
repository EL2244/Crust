import Graupel.Keygen.Links.Proof.Parts
/-! # Values that are drawn before the run

A value that is drawn before the run and read once, at a new point, has the law of a value that is drawn at that read. -/
noncomputable section
namespace Graupel.Keygen.Links.Plant
open Classical Finset Function Common
open Common.Channels
open scoped ENNReal
variable {X I : Type} {V : X → Type} {W : I → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)]

/-- One coordinate of a uniform vector may be drawn anew. -/
theorem mean_again [Fintype I] [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] (n : I) (F : ((n : I) → W n) → ℝ≥0∞) :
    mean (unif _) F = mean (unif (W n)) fun w => mean (unif _) fun v => F (update v n w) := by
  let f : W n × ((n : I) → W n) → W n × ((n : I) → W n) := fun p => (p.2 n, update p.2 n p.1)
  have hf : Involutive f := fun p => by simp [f]
  refine .symm ((mean_unif_prod fun p : W n × ((n : I) → W n) => F (hf.toPerm f p).2).symm.trans ?_)
  rw [mean_unif_equiv (hf.toPerm f) fun p => F p.2, mean_unif_prod]
  dsimp only
  exact mean_const _ _
/-- The value of a class that is used is not read again. -/
theorem used (v : (n : I) → W n) (n : I) (w : W n) (A : Prog (Call V W) (fun c => V c.x) Prop) {s : Tab V × (I → Prop)}
    (hs : s.2 n) : win (planted (update v n w)) A s = win (planted v) A s := by
  refine congrArg (mean · _) (lawWith_congr (Inv := fun s : Tab V × (I → Prop) => s.2 n) (fun c s hs => ?_) (fun c s hs r hr => ?_) A hs)
  · unfold planted
    split
    · rfl
    · rename_i m _ _
      split_ifs with u
      · rfl
      · rw [update_of_ne fun e : m.1 = n => u (e ▸ hs)]
    · rfl
  · unfold planted at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
    · rename_i m _ _
      split_ifs at hr with u
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hs
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
        show update s.2 m.1 True n
        rwa [update_of_ne fun e : n = m.1 => u (e ▸ hs)]
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact hs
theorem run [Fintype I] [∀ n, Fintype (W n)] [∀ n, Nonempty (W n)] (A : Prog (Call V W) (fun c => V c.x) Prop) (t : Tab V)
    (U : I → Prop) : win real A t = mean (unif ((n : I) → W n)) fun v => win (planted v) A (t, U) := by
  induction A generalizing t U with
  | ret a => simp only [win_ret, mean_const]
  | draw p k ih => simp only [win_draw]; rw [mean_comm]; exact mean_congr _ fun b _ => ih b t U
  | ask c k ih =>
    obtain ⟨x, o⟩ := c
    simp only [win_ask, real, planted, Env.random]
    have plain : mean (unif (V x)) (fun y => win real (k y) (update t x (some y))) = mean (unif ((n : I) → W n)) fun v =>
        mean (unif (V x)) fun y => win (planted v) (k y) (update t x (some y), U) := by
      rw [mean_comm]; exact mean_congr _ fun y _ => ih y _ U
    cases t x with
    | some y => simp only [mean_pure]; exact ih y t U
    | none =>
      rcases o with _ | n
      · simp only [mean_map]; exact plain
      · by_cases u : U n.1
        · simp only [if_pos u, mean_map]; exact plain
        · simp only [if_neg u, mean_map, mean_pure]
          rw [mean_again n.1, ← mean_unif_congr n.2]
          refine mean_congr _ fun w _ => (ih _ _ (update U n.1 True)).trans (mean_congr _ fun v _ => ?_)
          rw [update_self, used v n.1 w _ (by simp)]
theorem claim : Claim := fun _ _ _ _ _ _ _ _ _ A => run A _ _
end Graupel.Keygen.Links.Plant
