import MoulinUnaided.Carries.Proof.EngineWire.IdealEarly
import MoulinUnaided.Carries.Proof.EngineWire.IdealHost
import MoulinUnaided.Proof.EngineWire.Ideal
/-! # From the second game to the network -/
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Moulin.Engine Classical Finset Function
open scoped ENNReal
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (K : After F α) (A : Attacker F Γ α)

attribute [local irreducible] crs
/-- The second game on the string `s` from the rows `T`. -/
def hybFromC (s : Crs G) (T : Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (wired L A (y.1, s)).serve (hybC ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
theorem hybFrom_earlyC (s T q) : (sample (value matrix T q) >>= fun y => hybFromC ρ L K A s y.2).Same (hybFromC ρ L K A s T) := by
  unfold hybFromC
  refine (Prog.Same.sample_comm (value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((early_serveC _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
/-- The compiled game on the string `S`. -/
def idlFromC (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (wired L A (y.1, base₀ S)).serve (idlC S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r =>
    (· = true) <$> K.last r.1 r.2.2.2
theorem link_fromC (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFromC ρ L K A (base₀ S) (filled S)) (idlFromC ρ L K A S) :=
  .right _ fun _ => (Link.run (link_hybC hG hρ) _ ⟨⟨rfl, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_sharedC : (Engine.Shared.gameC (naming L G) ρ K).play (compile L A) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFromC ρ L K A) := by
  simp only [Game.play, Hop.play, Engine.Shared.gameC, Engine.Shared.underC, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFromC, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have e (p : Net F α) (w k) : p.serve (fun x (t : (Crs (naming L G).N × Mode F) × World G × K.σ) =>
      (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
        (ofCoins (Engine.Shared.answerC ρ ((naming L G).str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2) ((S, Engine.Shared.realC ρ), w, k) =
      (fun r => (r.1.1, (S, Engine.Shared.realC ρ), r.1.2, r.2)) <$> (p.serve (netC ρ ((naming L G).str S)) w).serve K.around k := by
    induction p generalizing w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b w k)
    | ask x f ih =>
      show (_ <$> _ >>= _) = _ <$> Prog.serve _ (netC ρ _ x w >>= _) k
      rw [serve_seq, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  have e' (p : Code F Γ α) (z w k) : ((p.serve (compiling L S) z).serve (netC ρ ((naming L G).str S)) w).serve K.around k =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (idlC S K ρ) (z, w, k) := by
    induction p generalizing z w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b z w k)
    | ask x f ih =>
      show Prog.serve _ (Prog.serve _ (compiling L S x z >>= _) w) k = _ <$> (idlC S K ρ x (z, w, k) >>= _)
      rw [serve_seq, serve_seq, idlC, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  erw [pure_bind]
  dsimp only
  erw [e]
  simp only [compile, serve_map, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  erw [e', bind_map_left, bind_map_left]
  rfl
theorem chance_ofC {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Bool) (h : Prog.Same ((Engine.Shared.gameC ν ρ K).play B) p) :
    (Engine.Shared.gameC ν ρ K).chance B = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (Engine.Shared.gameC ν ρ K) B (h.lazy_eq (Engine.Shared.gameC ν ρ K).ν fun _ => none)
theorem chance_decideC {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Prop)
    (h : (Engine.Shared.gameC ν ρ K).play B = (decide ·) <$> p) : (Engine.Shared.gameC ν ρ K).chance B = (Env.random K.ν).Pr p :=
  (chance_ofC ρ K _ _ (.of_eq h)).trans (lazy_decide K.ν _)
theorem chance_sharedC : (Engine.Shared.gameC (naming L G) ρ K).chance (compile L A) =
    (Env.random K.ν).Pr ((draws crs : Prog K.Z K.V _) >>= idlFromC ρ L K A) :=
  chance_decideC ρ K _ _ (play_sharedC ρ L K A)
theorem hybGame_eqC : hybGameC ρ L K A =
    draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
      hybFromC ρ L K A { s with W := fun j => nth c (G.point j - 1) }
        fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none := by
  unfold hybGameC
  generalize (draws crs : Prog K.Z K.V (Crs G)) = p
  rfl
theorem ideals_afterC (hG : G.Ok) (hρ : ρ.Ok) :
    (Env.random K.ν).Pr (hybGameC ρ L K A) ≤ (Engine.Shared.gameC (naming L G) ρ K).chance (compile L A) := by
  rw [chance_sharedC, hybGame_eqC]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  rw [mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFromC ρ L K A s T) True) fun s T q => ?_]
  · refine mean_mono _ fun S _ => ?_
    rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_fromC ρ L _ A hG hρ S).pr _)
  · rw [← (hybFrom_earlyC ρ L K A s T q).env_law, law_sampled]
theorem idealsC : IdealsC := fun _ _ K ρ _ L A hG hρ => ideals_afterC ρ L (K.after ρ.lay) A hG hρ
end MoulinUnaided.EngineWire
