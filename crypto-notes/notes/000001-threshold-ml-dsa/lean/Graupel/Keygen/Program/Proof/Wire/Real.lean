import MoulinUnaided.EngineWire.Main
/-! # From the real primitives to ideal ones

The first step of the proof in MoulinUnaided.Proof.EngineWire, for any program C over the parties and the primitives. -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Common MoulinUnaided.EngineWire
open Common.Channels hiding Suite verdict guesses
open Moulin.Engine (Setup Face After Rules Crs Piece)
open scoped ENNReal
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (K : After F α) (C : F.I × Crs G → Code F Γ α)

def openGame : Open K Γ Prop := do
  let s ← constants
  let (i, k) ← K.init.via fun y => .ask (.inl y) .ret
  let (a, z) ← (C (i, s)).serve (below ρ s K) ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)
  (· = true) <$> (K.last a z.1.2).via fun y => .ask (.inl y) .ret
def midGame : Prog K.Z K.V Prop := do
  let s ← constants
  let (i, k) ← K.init
  let (a, z) ← (C (i, s)).serve (mid ρ s K) ((⟨[], [], 0⟩, k), .init Γ)
  (· = true) <$> K.last a z.1.2
/-- Both games as one program over the primitives. -/
def prims : Prog (Prim Γ) (Prim.Ans Γ) Prop :=
  .draw strings fun s => .draw (lawWith (ro K.ν) K.init fun _ => none) fun y =>
    inside (ops ρ K s) (verdict K) (C (y.1.1, s)) ((⟨[], [], 0⟩, y.1.2), y.2)
theorem pr_eq (p : Prog K.Z K.V Prop) :
    (Env.random K.ν).Pr p = (mean (lawWith (ro K.ν) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
theorem mid_prims : (Env.random K.ν).Pr (midGame ρ K C) = (win gadgets (prims ρ K C) (.init Γ)).toReal := by
  rw [pr_eq, midGame, mean_lawWith_seq, lawWith_constants, mean_map, prims, win_draw]
  refine congrArg _ (mean_congr _ fun s _ => ?_)
  rw [mean_lawWith_seq, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) gadgets (under (ro K.ν) (mid ρ s K)) (fun a b => ((a.1, b), a.2)) (fun x a b => ?_)
    (fun x a b => ?_) _ (fun x a b => ?_) _ ((⟨[], [], 0⟩, y.1.2), y.2) (.init Γ)
  · simp only [under, mid, ops, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, mid, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · rw [verdict, mean_map]
theorem open_prims : (Env.random K.ν).Pr (aside (fun _ => unif _) (openGame ρ K C)) =
    (win (under (streamHost Γ) primitives) (prims ρ K C) ((fun _ _ _ => default, .init _), fun _ => none)).toReal := by
  rw [pr_eq, aside, mean_lawWith_map, mean_lawWith_serve, openGame, mean_lawWith_seq, lawWith_constants, mean_map, prims, win_draw]
  refine congrArg _ (mean_congr _ fun s _ => ?_)
  erw [mean_lawWith_seq, both_left, mean_map, win_draw]
  refine mean_congr _ fun y _ => ?_
  erw [mean_lawWith_seq, mean_lawWith_serve]
  refine win_inside (ops ρ K s) (verdict K) (under (streamHost Γ) primitives) (under (both K Γ) (below ρ s K))
    (fun a b => ((a.1, b.1), b.2, a.2)) (fun x a b => ?_) (fun x a b => ?_) _ (fun x a b => ?_) _
    ((⟨[], [], 0⟩, y.1.2), y.2) ((fun _ _ _ => default, .init _), fun _ => none)
  · rw [under, below, lawWith_map]; erw [both_left]; simp only [ops, PMF.map_comp]; rfl
  · rw [under, below, lawWith_map]; erw [both_right]; simp only [under, PMF.map_comp]; rfl
  · dsimp only; rw [mean_lawWith_map]; erw [both_left]; rw [verdict, mean_map, mean_map, mean_lawWith_map]
theorem guesses_eq (n q : ℕ) : ((256 * n : ℕ) * (Fintype.card Γ.Tag : ℝ≥0∞)⁻¹ + Tosses.guesses Γ.plan (q + 4 * n * 130)) =
    .ofReal (guesses Γ n q) := by
  have e : (Fintype.card Piece : ℝ≥0∞) = .ofReal (2 ^ 512) := by rw [← card_cast card_piece, ENNReal.ofReal_natCast]
  rw [Tosses.guesses, guesses, e, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.add_div, ← ENNReal.add_div, ENNReal.ofReal_natCast]
  generalize ENNReal.ofReal (2 ^ 512) = y
  congr 2 <;> norm_cast
  ring
theorem reals {n q : ℕ} (h : ∀ o a b c, Weighs o a b c → ∀ x, (C x).Calls (onPrim o) ((256 * a + 4 * c) * n + b * q)) :
    (Env.random K.ν).Pr (aside (fun _ => unif _) (openGame ρ K C)) ≤ (Env.random K.ν).Pr (midGame ρ K C) + guesses Γ n q := by
  have calls (o a b c m) (w : Weighs o a b c) (e : (256 * a + 4 * c) * n + b * q = m) : (prims ρ K C).Calls o m :=
    fun s y => calls_inside _ _ (e ▸ h o a b c w _) _
  rw [open_prims, mid_prims]
  refine toReal_le_add_ofReal (mean_ne_top _ fun _ => ind_le_one _) ?_ ?_
  · unfold guesses; positivity
  rw [← guesses_eq]
  exact prims_le Tosses.claim (calls _ 1 0 0 _ (fun x => by simp) (by simp)) (calls _ 0 1 0 _ (fun x => by simp) (by simp))
    (calls _ 0 0 1 _ (fun x => by simp) (by simp))
end Graupel.Keygen.Program.Fixed
