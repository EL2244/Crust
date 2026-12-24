import Moulin.Proof.Lines.Chain.DitherBlur
import Moulin.Proof.Lines.Chain.DitherForm
import Moulin.Proof.Lines.Chain.DitherPoints
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Dither
open Classical Function Shared.Games Common Moulin.Proof.Lines.Box
open scoped ENNReal
variable (r : Row) (s : Pair) (A : Mat)

def drawn : Kernel := fun _ τ => match τ.stage with
  | .opened _ w (some p) | .gated _ w (some p) _ _ =>
    (blur r A (centre r τ) (w + scale p.c (image A s))).map fun Z => { τ with y := Z }
  | _ => PMF.pure τ
def swapWeight (C : Caps) : Weight := fun _ m => .ofReal swapped ^ (C.opens - m)

theorem keeps_drawn (i) : Keeps (drawn r s A i) := fun τ b h => by
  unfold drawn at h
  split at h
  · obtain ⟨Z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  · obtain ⟨Z, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h; rfl
  · exact (PMF.mem_support_pure_iff _ _).1 h ▸ rfl
theorem drawn_made {i τ} (h : τ.stage = .made) : drawn r s A i τ = PMF.pure τ := by simp only [drawn, h]
theorem weight_succ {C : Caps} {m : ℕ} (n) (h : m < C.opens) :
    swapWeight C n m = swapWeight C n (m + 1) * .ofReal swapped := by
  rw [swapWeight, swapWeight, ← pow_succ, show C.opens - (m + 1) + 1 = C.opens - m by omega]

theorem swap_block (C : Caps) (no a) :
    Step stripped (drawn r s A) (swapWeight C) (onBlock C no (made · a)) (onBlock C no (made · a)) := by
  refine step_block (c := 1) (fun p Ψ => ?_) (fun k τ b hb => ?_) (fun p τ hτ k => drawn_made r s A (made_blank hτ k).2)
    fun n m _ => (one_mul _).le
  · rw [one_mul]
    refine mean_mono _ fun τ hτ => le_of_eq ?_
    simp only [stripped, Shared.Gauss.Core.each_pmf_pure, mean_pure, (made_blank hτ _).1]
  · exact (PMF.mem_support_pure_iff _ _).1 hb ▸ rfl
theorem swap_second (w : ℕ → ℝ≥0∞) (i c) :
    LocLe (stripped i) (drawn r s A i) w (second c fun _ => unif Fp) (second c fun _ => unif Fp) := by
  refine le_second (keeps_stripped i) (keeps_drawn r s A i) fun Ψ Ψ' H τ mus set mu x p e => ?_
  rw [mean_comm (stripped i τ), mean_comm (drawn r s A i τ), ← mean_mul]
  refine mean_mono _ fun gv _ => ?_
  have := H (some gv) { τ with stage := .gated mu x p c gv } mus set
  cases p <;> simp only [stripped, drawn, e, mean_pure, mean_map] at this ⊢ <;> exact this
theorem swap_third (w : ℕ → ℝ≥0∞) (rho t1 i) : LocLe (stripped i) (drawn r s A i) w
    (third (set3 r ⟨rho, A, t1⟩ (image A s))) (third (early3 r)) := by
  refine le_third (keeps_stripped i) (keeps_drawn r s A i) fun Ψ Ψ' H τ mus set mu x p gv e => ?_
  simp only [stripped, drawn, e, set3, early3, mean_pure, mean_map, mean_bind]
  rw [mean_comm, ← mean_mul]
  refine mean_mono _ fun Z _ => ?_
  rw [← mean_mul]
  refine mean_mono _ fun acc _ => ?_
  have := H (some (if acc then some (modq Z.1) else none)) { τ with y := Z, stage := .done } mus set
  simp only [stripped, drawn, mean_pure] at this
  exact this
theorem swap_first {cls : Class} {A : Mat} (hF : Fits) (G : Good cls A) (C : Caps) (g s rho t1 i m aw sh n) :
    LocLe (stripped i) (drawn cls.row s A i) (swapWeight C n)
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (set1 g cls.row ⟨rho, A, t1⟩ m aw sh))
      (first1 C (muOf g ⟨rho, A, t1⟩ m) (early1 g cls.row ⟨rho, A, t1⟩ (image A s) m aw sh)) := by
  refine le_first (keeps_stripped i) (keeps_drawn _ s A i) fun Ψ Ψ' H τ mus set e l => ?_
  simp only [stripped, drawn_made _ s A e, set1, early1, mean_pure, mean_map, mean_bind, pick_put G.2]
  rw [mean_comm, ← mean_mul, weight_succ n l]
  refine mean_mono _ fun o _ => ?_
  generalize muOf g ⟨rho, A, t1⟩ m set = mu
  have after (w Z) := H (some w) { τ with y := Z, stage := .opened mu w (pickAt g cls.row A set (digits w aw sh) o) }
    (mu :: mus) (set.put (points cls.row A mu (digits w aw sh)) o)
  cases pick : first fun j => sampleInBall (rd g set (take 48 (o j))) with
  | none =>
    simp only [stripped, drawn, pickAt, pick, Option.map_none, mean_pure, List.length_cons, Option.elim_none] at after ⊢
    refine le_trans ?_ (mul_le_mul_left (le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 one_le_swapped)) _)
    rw [← mean_mul]
    refine (mean_const _ _).symm.trans_le (mean_mono _ fun Z _ => ?_)
    rw [← mean_mul]
    exact mean_mono _ fun w _ => after w Z
  | some j =>
    simp only [stripped, drawn, pickAt, pick, Option.map_some, mean_pure, mean_map, List.length_cons,
      Option.elim_some] at after ⊢
    refine (mean_mono _ fun w _ => after w 0).trans ?_
    rw [mean_mul, mul_assoc]
    exact mul_le_mul_right (swap_le hF (μ := centre cls.row τ) G _ _) _
theorem swap_step (C : Caps) (g) (cls : Class) (rho A s u) (hF : Fits) (G : Good cls A) :
    Step stripped (drawn cls.row s A) (swapWeight C) (ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u)
      (ans (code C .first s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g u) :=
  step_form (a := ans (code C .set s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (a' := ans (code C .first s cls.row ⟨rho, A, high (image A s)⟩ (image A s)) g)
    (set_form C g s _ _ _) (first_form C g s _ _ _) (swap_block _ s A C)
    (fun i m aw sh n => swap_first hF G C g s rho _ i m aw sh n) (fun i c _ => swap_second _ s A _ i c)
    (fun i _ => swap_third _ s A _ rho _ i) u
end Moulin.Proof.Lines.Chain.Dither
