import GyreHelped.Engine.Proof.Carry.Middle
import GyreHelped.Engine.Proof.Carry.Tools
/-! # From one cell to the whole game

The game won under the `g`-th run that counts is split by the state in which the run ends, its *cell*. For each cell a bijection
on the middle game's draws carries the game's wins in that cell to wins of the middle game in the same cell (`Carries`). Summed
over the cells this bounds the game by the middle game, and the middle game's law is the bare layer's against the simulator
(`MiddleLaw`). So `PerRun` follows from the two. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
open scoped BigOperators ENNReal

variable {p : Setup} {L : Layer.LockField} {α β ι : Type}

instance (n : ℕ) : Nonempty (Draws p L n) := ⟨(0, default, default, 0, default)⟩
instance (n : ℕ) : Fintype (Draws p L n) := instFintypeProd _ _

/-! ## Means over runs with no calls -/

theorem closed_law_bind (c : Prog Empty (fun _ => Unit) α) (f : α → Prog Empty (fun _ => Unit) β) :
    Env.closed.law (c >>= f) = (Env.closed.law c).bind fun a => Env.closed.law (f a) := by
  induction c with
  | ret a =>
    show Env.closed.law (f a) = (Env.closed.law (pure a)).bind _
    rw [Env.law_pure, PMF.pure_bind]
  | draw l k ih =>
    exact (Env.closed.law_sample_seq l fun b => k b >>= f).trans ((congrArg l.bind (funext ih)).trans
      ((PMF.bind_bind _ _ _).symm.trans (congrArg (PMF.bind · _) (Env.closed.law_sample_seq l k).symm)))
  | ask x _ _ => exact x.elim
theorem closed_pr_map (c : Prog Empty (fun _ => Unit) α) (φ : α → Prop) :
    Env.closed.Pr (φ <$> c) = (mean (Env.closed.law c) fun a => ind (φ a)).toReal := by
  rw [Env.Pr, Env.law_map, ← mean_ind_true, mean_map]
theorem mean_split (l : PMF α) (E : α → Prop) (r : α → ι) :
    mean l (fun a => ind (E a)) = ∑' π, mean l fun a => ind (E a ∧ r a = π) := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun a => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single (r a) fun b hb => ind_neg fun h => hb h.2.symm]
  simp
theorem mean_tsum (l : PMF α) (g : ι → α → ℝ≥0∞) : mean l (fun a => ∑' π, g π a) = ∑' π, mean l (g π) := by
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_comm
/-- Under a fixed hash the verifier is a proposition. -/
theorem law_accepts (H : Bytes → Out) (a : Rho × Mat) (t : Vec 6 Fq) (m : Bytes) (s : Sig) :
    Env.closed.law (accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s) =
      .pure (Verifies H a t m s) := by
  obtain ⟨P, hP⟩ : ∃ P : Prop, accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 55 (.of a t) m s = pure P :=
    ⟨_, rfl⟩
  rw [Verifies, Env.Pr, hP, Env.law_pure]
  congr 1
  by_cases h : P
  · simp [eq_true h]
  · simp [eq_false h, PMF.pure_apply]

/-! ## The claims of this file -/

section Claims
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The game is won under the `g`-th run that counts, with no luck, on the table `ω`. -/
def WonAt (g n : ℕ) (ω : Table p L) (y : (Run p × Bytes × Sig) × State p L) : Prop :=
  Verifies H (keyOf expandA ω y.2 y.1.1).1 (keyOf expandA ω y.2 y.1.1).2 y.1.2.1 y.1.2.2 ∧ y.2.born[g]? = some y.1.1 ∧
    ¬ y.2.Signed y.1.1 y.1.2.1 ∧ (∀ r' ∈ y.2.born, (y.2.lanes r').length ≤ n) ∧ ¬ Lucky expandA sl ω y.2
end Claims
/-- **A cell carries to the middle game.** For each final state `π` there is a bijection on the middle game's draws under which
the game's wins that end in `π`, on the table that the bijection gives, are no likelier than the middle game's wins that end with
the simulator's state `π`. -/
def Carries : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n Qc QG Qb Rk : ℕ) (π : State p L), p.Ok → L.ℓ * sl.d ≤ 3124 → Bounded 𝒜 Qc QG Qb Rk →
  ∃ Θ : Draws p L n ≃ Draws p L n, ∀ x,
    Env.closed.Pr ((fun y => WonAt H expandA sl g n (Θ x).1 y ∧ y.2 = π) <$> real H expandA sl 𝒜 (Θ x).1) ≤
      Env.closed.Pr ((fun y => MidWon H expandA n x y ∧ y.2.1.s = π) <$> mid H expandA sl g n 𝒜 x)
/-- **The middle game's law** is the bare layer's against the simulator: the chance of a win of the middle game, over uniform
draws, is at most the bare layer's. -/
def MiddleLaw : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat)
    (𝒜 : Adversary p L) (g n : ℕ), Circuit.Draws →
  (mean (unif (Draws p L n)) fun x => mean (Env.closed.law (mid H expandA sl g n 𝒜 x)) fun y => ind (MidWon H expandA n x y)).toReal ≤
    (Layer.W H expandA).Pr (Bare.game H expandA p.T p.Cs p.Cs' n (toBare H expandA sl g n 𝒜))

/-! ## The sum over cells -/

section Sum
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L}
theorem gameAt_mean (g n : ℕ) (𝒜 : Adversary p L) : Env.closed.law (gameAt H expandA sl g n 𝒜) True =
    mean (unif (Table p L)) fun ω => mean (Env.closed.law (real H expandA sl 𝒜 ω)) fun y => ind (WonAt H expandA sl g n ω y) := by
  rw [← mean_ind_true]
  refine (congrArg (mean · ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (Env.closed.law_sample_seq _ fun ω => real H expandA sl 𝒜 ω >>= fun y => pure (y.1, y.2, ω))).trans ?_
  rw [mean_bind]
  refine mean_congr _ fun ω _ => ?_
  rw [closed_law_bind, mean_bind]
  refine mean_congr _ fun y _ => ?_
  rw [Env.law_pure, mean_pure]
  refine (congrArg (mean · ind) (closed_law_bind _ _)).trans ?_
  rw [mean_bind]
  refine (congrArg (mean · _) (law_accepts H _ _ y.1.2.1 y.1.2.2)).trans ?_
  rw [mean_pure]
  exact (congrArg (mean · ind) (Env.closed.law_pure _)).trans (mean_pure _ _)

/-- **One run at a time**, from a bijection for each cell and the middle game's law. -/
theorem perRun (hC : Carries) (hM : MiddleLaw) (hD : Circuit.Draws) : PerRun := by
  intro p L sl H expandA 𝒜 g n Qc QG Qb Rk hp hld hb
  refine le_trans ?_ (hM p L sl H expandA 𝒜 g n hD)
  change (Env.closed.law (gameAt H expandA sl g n 𝒜) True).toReal ≤ _
  rw [gameAt_mean]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun x _ =>
    mean_le _ fun y _ => ind_le_one _)) ?_
  rw [mean_congr _ fun ω _ => mean_split (Env.closed.law (real H expandA sl 𝒜 ω)) (WonAt H expandA sl g n ω) fun y => y.2,
    mean_congr _ fun x _ => mean_split (Env.closed.law (mid H expandA sl g n 𝒜 x)) (MidWon H expandA n x) fun y => y.2.1.s,
    mean_tsum, mean_tsum]
  refine ENNReal.tsum_le_tsum fun π => ?_
  obtain ⟨Θ, hΘ⟩ := hC p L sl H expandA 𝒜 g n Qc QG Qb Rk π hp hld hb
  let F : Table p L → ℝ≥0∞ := fun ω => mean (Env.closed.law (real H expandA sl 𝒜 ω)) fun y =>
    ind (WonAt H expandA sl g n ω y ∧ y.2 = π)
  have e1 : mean (unif (Table p L)) F = mean (unif (Draws p L n)) fun x => F (Θ x).1 := by
    rw [mean_unif_equiv Θ (fun x : Draws p L n => F x.1)]
    conv_rhs => rw [mean_unif_prod]
    exact mean_congr _ fun ω _ => (mean_const _ (F ω)).symm
  rw [e1]
  refine mean_mono _ fun x _ => ?_
  have := hΘ x
  rw [closed_pr_map, closed_pr_map] at this
  exact (ENNReal.toReal_le_toReal (mean_ind_ne_top _ _) (mean_ind_ne_top _ _)).1 this
end Sum
end GyreHelped.Engine
