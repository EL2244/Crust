import Gyre.Band.Circuit.Released.Proof.Top
import Gyre.Band.Circuit.Witness
import Gyre.Circuit.Released.Witness
/-! # The game can be won, and the last opening decides what counts as given -/
noncomputable section
namespace Gyre.Band.Circuit.Released
open Common Classical
open Gyre.Online (muOf)
open Gyre.Circuit (keyPrepare keyFinish Circ KeyDraw)
open Gyre.Circuit.Released (Log Given signing)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run

/-- With no call the game is that of the first setting, which the searching adversary wins with a positive chance. -/
theorem winnable (H : Bytes → Out) (E : Rho → Mat) : 0 < (World.plain H E).Pr (game H E (Gyre.Circuit.Witness.search H)) := by
  refine (Gyre.Circuit.Released.winnable H E).trans_eq (congrArg _ ?_)
  rw [game_prog, Gyre.Circuit.Released.game_prog]
  refine congrArg _ (funext fun κ => ?_)
  cases (keyPrepare κ).run.2 with
  | none => rfl
  | some k =>
    have key (pk : PK) (o : Bytes × Sig) :
        Gyre.Circuit.Released.closing H pk (fun z : _ × Gyre.Circuit.Reduce.St 137077 Gyre.Circuit.Released.Log =>
          ¬ Gyre.Circuit.Released.Given z.2.1 z.2.2 z.1.1 z.1.2) (o, [], []) =
        Gyre.Circuit.Released.closing H pk (fun z : _ × Gyre.Circuit.Reduce.St 155759 Gyre.Circuit.Released.Log =>
          ¬ Gyre.Circuit.Released.Given z.2.1 z.2.2 z.1.1 z.1.2) (o, [], []) := by
      simp [Gyre.Circuit.Released.closing, Gyre.Circuit.Released.Given]
    simp only [Option.elim]
    exact key _ _

theorem four_of (t c d v m) (A ct σ) (h : signature A t ct c (shown t c d v m) = some σ) : (openings d (shown t c d v m)).length = 4 := by
  unfold signature at h
  unfold openings
  generalize hx : shown t c d v m = x at h
  have h2 : x.2.2 ≠ none := fun e => by rw [e] at h; cases h
  have h1 : x.2.1 ≠ none := by
    subst hx
    intro e
    apply h2
    simp only [shown] at e ⊢
    rw [e, if_neg (by simp)]
  obtain ⟨v', _ | o, _ | m'⟩ := x
  · exact absurd rfl h1
  · exact absurd rfl h1
  · exact absurd rfl h2
  · rfl
attribute [local irreducible] openings shown signature
theorem four_out (H A s d mu δ x σ) (h : outcome H A s d mu δ = (x, some σ)) : (openings d x).length = 4 := by
  unfold outcome at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h1]
  exact four_of _ _ _ _ _ _ _ _ h2
attribute [local irreducible] outcome
/-- Control: a logged signature is not given after three openings, and is given after the fourth. -/
theorem fourth_opening (H : Bytes → Out) (a : Rho × Mat) (k : KeyDraw) (m : Bytes) :
    ∃ (τ : Tape Fq) (s : Sig) (o₁ o₂ o₃ o₄ : List Fq),
      let h := signing (prepare a.2) (completion H a (Common.image a.2 k.key) (modq k.key.1))
      let log : Log := [(0, m, some s)]
      h (.message 0 m) ([.before τ 10], []) = pure ([], [.after [o₁, o₂, o₃, o₄]], log) ∧
      h (.step 0) ([.after [o₃, o₄]], log) = pure (o₃, [.after [o₄]], log) ∧ ¬ Given (len := 155759) [.after [o₄]] log m s ∧
      h (.step 0) ([.after [o₄]], log) = pure (o₄, [.after []], log) ∧ Given (len := 155759) [.after []] log m s := by
  obtain ⟨τ, r, h1, h10⟩ := Witness.ten_rounds a.2
  obtain ⟨Φ, hΦ⟩ := prepares a.2
  obtain ⟨x, σ, h⟩ := Band.accepted H a.2 k.key r.d (muOf H (.of a (Common.image a.2 k.key)) m)
    (Gyre.Circuit.size_key k).1 (Gyre.Circuit.size_key k).2
  rw [attempt_law, PMF.mem_support_map_iff] at h
  obtain ⟨δ, -, h⟩ := h
  have h4 : (openings r.d x).length = 4 := four_out _ _ _ _ _ _ _ _ h
  match hl : openings r.d x, h4 with
  | [o₁, o₂, o₃, o₄], _ =>
    refine ⟨(Φ (τ, δ)).1, σ, o₁, o₂, o₃, o₄, ?_, rfl, by simp [Given], rfl, ⟨0, by simp, rfl⟩⟩
    have e : Gyre.Circuit.Reduce.readyAt (Gyre.Circuit.Reduce.runs (prepare a.2)) [.before (Φ (τ, δ)).1 10] 0 = some (δ.ready a.2 r.d) := by
      simp [Gyre.Circuit.Reduce.readyAt, Gyre.Circuit.Reduce.ready, Gyre.Circuit.Reduce.runs, hΦ, h1, h10]
    rw [signing, Gyre.Circuit.Reduce.respond_message, e]
    simp only [Option.elim, completion, finish_run, h, hl]
    rfl
end Gyre.Band.Circuit.Released
