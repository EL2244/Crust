import Block.Active.Proof.Wire.IdealRows
import Common.Hops.Proof.LawPlay
/-! # From the second game to the network -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common MoulinBlock.Engine Classical Finset Function
open scoped ENNReal
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (ρ : Rules G) (L : Limits) (K : After F α) (A : Attacker F Γ α)

theorem draws_same {Q : Type} {R : Q → Type} (p : M β) : (draws p : Prog Q R β).Same (sample (distM 0 p)) := fun _ h t => by
  rw [lawWith_sample]
  induction p with
  | ret a => exact (PMF.pure_map (·, t) a).symm
  | coin n k ih => rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x k ih =>
    rcases x with x | ⟨s, c⟩ | μ
    · exact ih _
    all_goals rw [distM, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
attribute [local irreducible] crs
def fresh (Γ : Suite G) : Tables Γ := ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩
/-- The second game on the string `s` from the rows `T`. -/
def hybFrom (s : Crs G) (T : Rows G) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (wired L A (y.1, s)).serve (hyb ρ s L K) ((⟨[], [], [], []⟩, y.2), fresh Γ, T) >>= fun r => (· = true) <$> K.last r.1 r.2.1.2
theorem hybFrom_early (s T q) : (sample (value matrix T q) >>= fun y => hybFrom ρ L K A s y.2).Same (hybFrom ρ L K A s T) := by
  unfold hybFrom
  refine (Prog.Same.sample_comm (value matrix T q) K.init fun y i => _).trans (Prog.Same.right _ fun i => ?_)
  rw [← LawfulMonad.bind_assoc]
  refine ((early_serve _ _ _ T).left _).trans ?_
  rw [LawfulMonad.bind_assoc]
  refine Prog.Same.right _ fun r => ?_
  rw [bind_map_left]
  dsimp only
  exact Prog.Same.sample_const _ _
/-- The compiled game on the string `S`. -/
def idlFrom (S : Crs (naming L G).N) : Prog K.Z K.V Prop := K.init >>= fun y =>
  (wired L A (y.1, base₀ S)).serve (idl S K ρ) ((fun _ => none, fresh Γ), ⟨[], [], [], []⟩, y.2) >>= fun r =>
    (· = true) <$> K.last r.1 r.2.2.2
theorem link_from (hG : G.Ok) (hρ : ρ.Ok) (S) : Link Eq (hybFrom ρ L K A (base₀ S) (filled S)) (idlFrom ρ L K A S) :=
  .right _ fun _ => (Link.run (link_hyb hG hρ) _ ⟨⟨rfl, fun _ _ _ _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩, rfl, rfl, rfl⟩).bind fun _ _ h => by
    rw [h.1, h.2.2.1]; exact .refl _
theorem play_shared : (Engine.Shared.game (naming L G) ρ K).play (compile L A) =
    (decide ·) <$> ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K A) := by
  simp only [Game.play, Hop.play, Engine.Shared.game, Engine.Shared.under, (Hop.plays.1 _ _ _).1]
  refine (LawfulMonad.bind_assoc (m := Prog K.Z K.V) _ _ _).trans ?_
  rw [_root_.map_bind]
  refine congrArg _ (funext fun S => ?_)
  rw [idlFrom, LawfulMonad.bind_assoc, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  have e (p : Net F α) (w k) : p.serve (fun x (t : (Crs (naming L G).N × Mode F) × World G × K.σ) =>
      (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
        (ofCoins (Engine.Shared.answer ρ ((naming L G).str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2) ((S, Engine.Shared.real ρ), w, k) =
      (fun r => (r.1.1, (S, Engine.Shared.real ρ), r.1.2, r.2)) <$> (p.serve (net ρ ((naming L G).str S)) w).serve K.around k := by
    induction p generalizing w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b w k)
    | ask x f ih =>
      show (_ <$> _ >>= _) = _ <$> Prog.serve _ (net ρ _ x w >>= _) k
      rw [serve_seq, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  have e' (p : Code F Γ α) (z w k) : ((p.serve (compiling L S) z).serve (net ρ ((naming L G).str S)) w).serve K.around k =
      (fun r => (((r.1, r.2.1), r.2.2.1), r.2.2.2)) <$> p.serve (idl S K ρ) (z, w, k) := by
    induction p generalizing z w k with
    | ret a => rfl
    | draw l f ih => exact congrArg (Prog.draw l) (funext fun b => ih b z w k)
    | ask x f ih =>
      show Prog.serve _ (Prog.serve _ (compiling L S x z >>= _) w) k = _ <$> (idl S K ρ x (z, w, k) >>= _)
      rw [serve_seq, serve_seq, idl, bind_map_left, _root_.map_bind]
      exact congrArg _ (funext fun r => ih ..)
  erw [pure_bind]
  dsimp only
  erw [e]
  simp only [compile, serve_map, _root_.map_bind, Functor.map_map, decide_true, Bool.and_true, Bool.decide_eq_true]
  erw [e', bind_map_left, bind_map_left]
  rfl
theorem lazy_decide {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) :
    (lazy ν ((decide ·) <$> p) (fun _ => none) true).toReal = (Env.random ν).Pr p := by
  rw [← Env.law_random, Env.law_map, PMF.map_apply, tsum_eq_single True fun P hP => by simpa using fun h => absurd (eq_true h) hP]
  simp [Env.Pr]
theorem law_sampled {Z : Type} {V : Z → Type} (E : Env Z V) (l : PMF β) (f : β → Prog Z V Prop) :
    E.law (sample l >>= f) True = mean l fun s => E.law (f s) True := by
  rw [Env.law_sample_seq, PMF.bind_apply]; rfl
theorem law_draws {Z : Type} {V : Z → Type} (E : Env Z V) (p : M β) (f : β → Prog Z V Prop) :
    E.law (draws p >>= f) True = mean (distM 0 p) fun s => E.law (f s) True := by
  rw [((draws_same p).left f).env_law, law_sampled]
theorem chance_of {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Bool) (h : Prog.Same ((Engine.Shared.game ν ρ K).play B) p) :
    (Engine.Shared.game ν ρ K).chance B = (lazy K.ν p (fun _ => none) true).toReal :=
  Hop.chance_law (Engine.Shared.game ν ρ K) B (h.lazy_eq (Engine.Shared.game ν ρ K).ν fun _ => none)
theorem chance_decide {ν : Engine.Shared.Naming G} (B) (p : Prog K.Z K.V Prop)
    (h : (Engine.Shared.game ν ρ K).play B = (decide ·) <$> p) : (Engine.Shared.game ν ρ K).chance B = (Env.random K.ν).Pr p :=
  (chance_of ρ K _ _ (.of_eq h)).trans (lazy_decide K.ν _)
theorem chance_shared : (Engine.Shared.game (naming L G) ρ K).chance (compile L A) =
    (Env.random K.ν).Pr ((draws crs : Prog K.Z K.V _) >>= idlFrom ρ L K A) :=
  chance_decide ρ K _ _ (play_shared ρ L K A)
theorem hybGame_eq : hybGame ρ L K A =
    draws crs >>= fun s : Crs G => sample (each 128 fun _ => matrix) >>= fun c : Matrices =>
      hybFrom ρ L K A { s with W := fun j => nth c (G.point j - 1) }
        fun y => if y.1 = 0 ∧ (y.2.2 ↔ Marked L G y.2.1) then some (nth c y.2.1) else none := by
  unfold hybGame
  generalize (draws crs : Prog K.Z K.V (Crs G)) = p
  rfl
theorem ideals_after (hG : G.Ok) (hρ : ρ.Ok) :
    (Env.random K.ν).Pr (hybGame ρ L K A) ≤ (Engine.Shared.game (naming L G) ρ K).chance (compile L A) := by
  rw [chance_shared, hybGame_eq]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_draws, law_draws]
  simp only [law_sampled]
  rw [mean_crs (L := L) hG (fun s T => (Env.random K.ν).law (hybFrom ρ L K A s T) True) fun s T q => ?_]
  · refine mean_mono _ fun S _ => ?_
    rw [← Env.ofReal_pr, ← Env.ofReal_pr]
    exact ENNReal.ofReal_le_ofReal ((link_from ρ L _ A hG hρ S).pr _)
  · rw [← (hybFrom_early ρ L K A s T q).env_law, law_sampled]
theorem ideals : Ideals := fun _ _ K ρ _ L A hG hρ => ideals_after ρ L (K.after ρ.lay) A hG hρ
end MoulinBlock.EngineWire
