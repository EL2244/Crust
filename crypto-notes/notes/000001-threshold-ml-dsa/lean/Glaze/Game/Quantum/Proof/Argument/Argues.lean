import Glaze.Game.Quantum.Proof.Argument.Fronts
import Glaze.Game.Proof.Argument.Argues.Top
import Glaze.Game.Proof.Argument.Counted
import Common.OracleGames.Proof.Chains
/-! # Lemma P against quantum calls gives the reduction to the board -/
noncomputable section
namespace Glaze.Game.Quantum.Argument
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Game.Argument.Host
namespace Reduce
variable {Γ : Setting} {Z : Type} {V : Z → Type} (g : Argument.Host.Fixed Γ) (gz : (z : Z) → V z) (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ)
  {𝒜 : Quantal (scheme₃ Γ) V} {q d h M : ℕ}

/-- What the adversary of the game over the board is given, and the first state of that game. -/
def givenAt (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ)) : (types Γ).Pub × (Party Γ.ρ → Option (scheme₂ Γ).State) :=
  (u.1, fun i => if i ∈ C then some (u.2 i) else none)
def firstAt (u : (types Γ).Pub × (Party Γ.ρ → State₂ Γ)) : Config (scheme₂ Γ) := ⟨⟨u.1, C.toList.map .corrupt⟩, u.2, {}⟩
/-- At fixed oracles, the environment beside the board wins at most as often as the reduction in the game over the board. -/
theorem deep_le (tame : g.Tame) (hK : 0 < Γ.ρ.K) (cnt : 𝒜.Counts q d h M) :
    (Env.random Apart.law).law (_root_.Quantum.Extract.simulated mark ((world₄ C (Γ.ρ.N * Qa) (benching C) {} fun a _ => a).player
      (environment g gz C Qa Qs Qr 𝒜) ()) 𝒜.start) True ≤
    ((first Γ).bind fun u => (Env.random Apart.law).law ((fun r => Won g (model₂ Γ Qa Qs Qr) r.1 r.2.log) <$>
      ((measuring C Qa Qs Qr 𝒜).shadow (givenAt C u)).serve (ground g gz Qa Qs Qr) (firstAt C u))) True := by
  refine (congrFun (congrArg DFunLike.coe (Env.law_sample_seq _ (first Γ) _)) True).trans_le ?_
  simp only [← mean_ind_true, mean_bind]
  refine mean_mono _ fun u hu => ?_
  let A : _root_.Quantum.Attacker Unit _ (Two (Move.Reply (S := scheme₃ Γ)) V) (Forgery (types Γ)) := ⟨𝒜.S, 𝒜.start, fun _ => 𝒜.tree (Argument.Host.handed C u)⟩
  obtain ⟨ans, alike⟩ := (_root_.Quantum.Extract.fronts _ _ _ _ _ _ _ _ _ _ (fun _ => mark) (middleFront C Qa Qs Qr u) A isQuery isQuery 1 q d h M
    ⟨cnt.1.1, fun _ => cnt.1.2 _⟩ (fun _ => cnt.2 _) (measurer_answers C Qa Qs Qr _)).2.2.2.2 _ _ _ _ (ground g gz Qa Qs Qr) (firstAt C u)
    (fun f c => pure (Won g (model₂ Γ Qa Qs Qr) f c.log)) _ 1 (ground_pointwise g gz Qa Qs Qr)
  have hand : Argument.Host.handed C u = (u.1, fun i => (if i ∈ C then some (u.2 i) else none).map (·, 0, fun _ => none)) := by
    unfold Argument.Host.handed; congr 1; funext i; split <;> rfl
  have e : (measuring C Qa Qs Qr 𝒜).shadow (givenAt C u) = ((middleFront C Qa Qs Qr u).simulate (fun _ => mark) A).shadow () := by
    simp only [A, hand]; rfl
  have := Databases.Proof.follows_run mark (Env.random Apart.law).answer (F := upperFront g gz C Qa Qs Qr u) (F' := lowerFront g gz C Qa Qs Qr u)
    (δ := 0) (E := id) (E' := id) (Rel := Matched C u.1.1)
    (Lost := fun _ => False) (Won := fun _ => False) (upper_answers g gz C Qa Qs Qr u) ans (same_reads g gz C Qa Qs Qr u)
    (linked_move g gz C Qa Qs Qr u tame hK) (fun f s s' rel _ _ _ => Coupled.pure (.inl (rel.2.2.2.2.1.won rel.1.corrupt))) nofun nofun
    (𝒜.tree (Argument.Host.handed C u)) (cnt.1.2 _) (cnt.2 _) (matched_start g gz C Qa Qs Qr u hu)
    (_root_.Quantum.Extract.empty 𝒜.start, ∅, fun _ => none)
  rw [mul_zero, add_zero] at this
  rw [e, show (Env.random Apart.law).law (_ <$> _) = _ from (Prog.Same.of_alike (alike ())).env_law _, Env.mean_law, Env.mean_law]
  refine (mean_pure ..).trans_le (le_trans (le_of_eq ?_) (this.trans_eq (Eq.symm ?_)))
  · exact congrArg (fun t => mean (Databases.Proof.played mark (Env.random Apart.law).answer t
      (_root_.Quantum.Extract.empty 𝒜.start, ∅, fun _ => none)) fun r => ind r.1) (serve_twice ..)
  · exact mean_pure ..
theorem law_game₂ (A : Adversary (scheme₂ Γ) (Forgery (types Γ))) : let N := model₂ Γ Qa Qs Qr
    fixed g (N.game C (N.unapproved 0) A) = (first Γ).bind fun u =>
      (lawWith (game₂ g Qa Qs Qr) (A (givenAt C u)) (firstAt C u)).map fun r => Won g N r.1 r.2.log := by
  intro N
  have win (f c) : fixed g (N.unapproved 0 f c) = .pure (Won g N f c.log) := by
    show fixed g ((accepts (fun x => call (R := Hashes₂ Γ) (.inl x)) 55 _ _ _ >>= fun a => pure (a ∧ _)) >>= fun b => pure (b ∧ _)) = _
    simp only [accepts, verify, recompute, digest, fixed_bind, fixed_call, PMF.pure_bind, fixed_pure]
    rfl
  simp only [Model.game, Model.play, LawfulMonad.bind_assoc, pure_bind, fixed_bind, fixed_sample, first, win, Argument.Host.fixed_serve]
  simp only [bind, pure, PMF.bind_bind, PMF.pure_bind]; rfl
theorem law_both {Z' α : Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    (Env.random (both ν ν')).law p = (Env.random ν).law (aside ν' p) := by
  rw [Env.law_random, Env.law_random, aside, Common.moved]
  congr 1 <;> funext z <;> cases z <;> rfl
theorem terms_nonneg (q d h m cap : ℕ) : 0 ≤ proofRoot q d h m cap ∧ 0 ≤ proofPlain q d h m cap := by
  unfold proofRoot proofPlain roundLoss; constructor <;> positivity
end Reduce
open Reduce
/-- **Lemma P gives the reduction to the board.** -/
theorem argues_of (hP : Quantum.LemmaP) : Quantum.Argues := by
  intro Γ C n Qr Z V _ ν 𝒜 q d h M row tame cnt ℬ m cap
  obtain ⟨hN, hK⟩ := Hybrid.Count.rows_le row
  refine ⟨?_, measuring_counts C _ _ _ hN hK (Game.Argument.eight_le row) cnt⟩
  obtain ⟨hx, he⟩ := terms_nonneg q d h m cap
  obtain ⟨-, -, more, -⟩ := chains
  have left {a a' b x e : ℝ} (l : a ≤ a') (c : Common.Near a' b x e) : Common.Near a b x e := (Real.sqrt_le_sqrt l).trans c
  have e : advantage₃ C n Qr (𝒜.plays ν) = (Env.random laws₂).Pr _ :=
    (congrArg (Env.Pr · _) env₃).trans (congrArg (fun p : PMF Prop => (p True).toReal) (law_apart _))
  rw [e, show advantage₂ C n Qr _ = (Env.random laws₂).Pr _ from congrArg (Env.Pr · _) env₂]
  refine random_near _ _ _ hx he fun g hg => ?_
  have tm : Argument.Host.Fixed.Tame g := fun seed l m => tame _ (hg (.inr (.inr (.tossOut seed l m))))
  rw [fixed_map, fixed_apart]
  refine left (real_le g C n.Qa n.Qs Qr _ tm).le ?_
  rw [law_around, law_game₂]
  simp only [Quantal.plays, law_aside, law_both, ← Env.law_map, ← Env.law_sample_seq]
  refine random_near _ _ _ hx he fun gz _ => ?_
  simp only [fixed_bind, fixed_sample, fixed_map, fixed_beyond, fixed_aside]
  obtain ⟨c₁, c₂⟩ := environment_counts g gz C n.Qa n.Qs Qr hN hK cnt
  have c := hP Γ C cap q d h m _ row c₁ c₂
  have b := ENNReal.toReal_mono (PMF.apply_ne_top _ _) (deep_le g gz C n.Qa n.Qs Qr tm (rows_pos row) cnt)
  rw [← law_around g C n.Qa n.Qs Qr fun x => (𝒜.shadow x).via (rightAt gz), (environment_shadow g gz C _ _ _ cnt).lawWith_eq]
  refine left (le_of_eq ?_) (more _ _ _ _ _ _ _ (add_le_add (b.trans_eq ?_) le_rfl) le_rfl c)
  · rw [Env.Pr, Env.law_serve, Env.law]
    refine congrArg (fun p : PMF Prop => (p True).toReal) (Eq.symm ?_)
    exact (PMF.bind_map ..).trans (PMF.pure_bind ..)
  · refine congrArg (fun p : PMF Prop => (p True).toReal) (congrArg _ (funext fun u => ?_))
    rw [Env.law_map, via_serve]
    refine congrArg _ (Prog.Same.env_law (Prog.Same.serve_host _ (fun y c τ H t => ?_) _) _)
    rcases y with x | z | z
    · exact (law_fixed ..).trans (lawWith_sample ..).symm
    · rfl
    · rfl

end Glaze.Game.Quantum.Argument
