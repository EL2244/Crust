import MoulinUnaided.Carries.Proof.Joined.Counts
import MoulinUnaided.Carries.Proof.Shared.All
import MoulinUnaided.Proof.EngineWire.JoinTop
/-! # The real engine under the scheme over the board -/
noncomputable section
namespace MoulinUnaided.JoinedReal
open Common Common.Threshold Moulin Classical Function MoulinUnaided.Joined
open Moulin.Engine (Rules Crs Face Mid Top Mode World inTop family below crs)
open EngineWire (Limits naming compile)
open EngineWire.Join (netMark)
section
variable {G : Engine.Setup} {α : Type}
/-- The engine's theorem with shared matrices and a written draw. -/
theorem sharedDrawnC (K : Engine.Rest G α) (D : Engine.Draw K) (ρ : Rules G) (ν : Engine.Shared.Naming G) (A) (hG : G.Ok) (hν : ν.Ok)
    (hρ : ρ.Ok) (h : D.Right ρ.lay) : let P := D.after ρ.lay
    (Engine.Shared.gameC ν ρ P).chance A ≤ Engine.Shared.trapdoorTermsC ν ρ P A + Engine.soundnessError ρ.nb +
      Engine.factor ρ.nb * (Engine.Shared.hidingTermsC ν ρ P A + P.ideal.chance ((Engine.Shared.simulatorC ν ρ).run A)) := by
  refine Engine.Shared.realizesC G K.face α ν (D.after ρ.lay) ρ A hG hν hρ ?_
  obtain ⟨base, coins, takes, rules, last⟩ := K.lawful ρ.lay
  refine ⟨base, coins, takes, ?_, last⟩
  have e : (D.after ρ.lay).upper.answer = (K.after ρ.lay).upper.answer :=
    funext fun x => funext fun w => congrArg (fun p => Engine.ofLaw (PMF.map _ p)) (D.law_eq h x w.1 w.2)
  exact ⟨rules.set, rules.init, e ▸ rules.outer, rules.enter, rules.fits, e ▸ rules.toss, e ▸ rules.gate, e ▸ rules.refuse,
    rules.honest⟩
attribute [local irreducible] Prog.Same Engine.crs in
theorem shared_eqC {F : Face G} (K : Engine.After F α) (h : (x : F.Q) → K.σ → Prog K.Z K.V (F.R x × K.σ))
    (e : ∀ x w, (h x w).Same (K.answer x w)) (ν ρ A) :
    (Engine.Shared.gameC ν ρ { K with answer := h }).chance A = (Engine.Shared.gameC ν ρ K).chance A := by
  have a (x w) : (Engine.After.around { K with answer := h } x w).Same (K.around x w) := by cases x; exacts [e .., .refl _, .refl _]
  refine Hop.chance_congr (Prog.Same.lazy_eq ?_ K.ν fun _ => none)
  simp only [Game.play, Hop.play, Engine.Shared.gameC, Engine.Shared.underC, (Hop.plays.1 _ _ _).1]
  exact Prog.Same.right _ fun y => (Prog.Same.serve_host _ (fun x t => (Prog.Same.serve_host _ a _).map _) _).left _
variable {F : Face G} {e : Top F → Bool} {b : F.Q → Bool} {t : Bool}
theorem cnt_sharedC (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (hb : ∀ y, e (.base y) = b y)
    (hx : ∀ v x, Cnt e (inTop F (F.box v x)) t.toNat) (ρ : Rules G) (S π i own back) (x : Engine.Move F) (w : World G) :
    Cnt e (Engine.Shared.answerC ρ S (Engine.Shared.hybridC ρ S π i own back) x w) (netMark b t x).toNat := by
  have mode (s) (x : Engine.Move F) (hx' : ∀ y, x ≠ .base y) :
      Cnt e (Engine.answerC ρ s (Engine.Shared.hybridC ρ S π i own back) x w) t.toNat := by
    refine cnt_modeC hd (fun _ _ => hx _ _) ρ s (fun w i a v => ?_) x (fun y h => absurd h (hx' y)) w
    show Cnt e ((if _ then _ else _ : F.W → _) v) _
    split
    · unfold World.finalCall
      split
      · split
        exacts [hx _ _, trivial]
      · trivial
    · exact cnt_realC he ρ _ w i a v
  cases x with
  | base y => exact .ite (.map _ (.call (by rw [hb]; exact le_rfl))) trivial
  | start j t =>
    refine .ite (Law.calls_mono ((cnt_advance hd _ _).bind (m := 0) fun r => ?_) le_rfl) trivial
    cases r
    exacts [cnt_settle hd _ _ _ _ _, trivial]
  | audit => trivial
  | look => trivial
  | coin => exact .ite trivial (mode _ _ nofun)
  | pass c v => exact mode Engine.Shared.noStr (.pass c v) nofun
  | reply c r h o => exact mode Engine.Shared.noStr (.reply c r h o) nofun
end
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {Γ : EngineWire.Suite (Z.setup C R)} {L : Limits} {n : ℕ}
end MoulinUnaided.JoinedReal
