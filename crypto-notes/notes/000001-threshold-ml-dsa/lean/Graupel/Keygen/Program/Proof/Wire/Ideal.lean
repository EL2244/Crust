import MoulinUnaided.EngineWire.Main
/-! # From the second game to the engine's network

The last step of the proof in MoulinUnaided.Proof.EngineWire, for any program C over the parties and the primitives. -/
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Common MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs World crs draws nth)
open MoulinUnaided.Engine.Shared (game real)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (K : After F α) (C : F.I × Crs G → Code F Γ α)
attribute [local irreducible] crs

/-- The second game on the string s from the rows T. -/
def hybFrom (s : Crs G) (T : Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (C (y.1, s)).serve (hyb ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
/-- The rows of the constant matrices c. -/
def fixedRows (G : Setup) (c : Matrices) : Rows G := fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none
def hybGame : Prog K.Z K.V Prop := draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
  hybFrom ρ L K C { s with W := fun j => nth c (G.point j - 1) } (fixedRows L G c)
def compile (x : F.I × Crs (naming L G).N) : Net F α :=
  Prod.fst <$> (C (x.1, base₀ x.2)).serve (compiling L x.2) (fun _ => none, fresh Γ)
/-- The compiled game on the string S. -/
def idlFrom (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (C (y.1, base₀ S)).serve (idl S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r => (· = true) <$> K.last r.1 r.2.2.2
theorem hybFrom_early (s T q) : (sample (value matrix T q) >>= fun y => hybFrom ρ L K C s y.2).Same (hybFrom ρ L K C s T) := by
  unfold hybFrom
  refine (Prog.Same.sample_comm (value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((early_serve _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
theorem link_from (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFrom ρ L K C (base₀ S) (filled S)) (idlFrom ρ L K C S) :=
  .right _ fun _ => (Link.run (link_hyb hG hρ) _ ⟨⟨rfl, by simp, by simp, by simp⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_compile : (game (naming L G) ρ K).play (compile L C) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K C) := by
  simp only [Game.play, Hop.play, game, MoulinUnaided.Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFrom, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  let N (x : Moulin.Engine.Move F) (u : World G × K.σ) :=
    (fun r => (r.1.1, r.1.2, r.2)) <$> (net ρ ((naming L G).str S) x u.1).serve K.around u.2
  have e : idl (Γ := Γ) S K ρ = fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (compiling L S x u.1).serve N u.2 := by
    funext x u; rw [idl, serve_serve_pair, Functor.map_map]
  erw [pure_bind, ← serve_abs (h := N) ((S, real ρ), ·) (fun _ _ => Functor.map_map ..) _ (_, y.2)]
  simp only [compile, serve_map, serve_serve_pair, e, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  exact bind_map_left ..
theorem ideals (hG : G.Ok) (hρ : ρ.Ok) : (Env.random K.ν).Pr (hybGame ρ L K C) ≤ (game (naming L G) ρ K).chance (compile L C) := by
  rw [chance_decide ρ K _ _ (play_compile ρ L K C), hybGame]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  refine (mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFrom ρ L K C s T) True) fun s T q => ?_).trans_le
    (mean_mono _ fun S _ => ?_)
  · rw [← (hybFrom_early ρ L K C s T q).env_law, law_sampled]
  · rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_from ρ L _ C hG hρ S).pr _)
end Graupel.Keygen.Program.Fixed
