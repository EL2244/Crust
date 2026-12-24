import Gyre.Circuit.Released.Main
import Gyre.Circuit.Witness.Play
/-! # The game can be won, and the last opening decides what counts as given -/
noncomputable section
namespace Gyre.Circuit.Released
open Common hiding law
open Classical
open Gyre.Online (Closed muOf valid law_ret law_draw law_bind law_sample)
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
open Gyre.Circuit.Witness (search signs_somewhere key_somewhere steps serve_call serve_then Run)
attribute [local irreducible] prepare keyPrepare keyFinish finish Circ.run

/-- With no call the game is the strong box game, which the searching adversary wins with a positive chance. -/
theorem winnable (H : Bytes → Out) (E : Rho → Mat) : 0 < (World.plain H E).Pr (game H E (search H)) := by
  refine (Witness.winnable H E true).trans_eq (congrArg _ ?_)
  rw [game_prog, Reduce.game_eq]
  refine congrArg _ (funext fun κ => ?_)
  cases (keyPrepare κ).run.2 with
  | none => rfl
  | some k =>
    have key (pk : PK) (o : Bytes × Sig) : Reduce.last H true pk o [] =
        closing H pk (fun z : _ × Reduce.St 137077 Log => ¬ Given z.2.1 z.2.2 z.1.1 z.1.2) (o, [], []) := by
      simp [Reduce.last, closing, Given]
    simp only [Option.elim]
    exact key _ _
/-- Under every hash, matrix and key some tape signs. Its signature is in the log from the message on, is not given after two
openings, and is given after the third. -/
theorem third_opening (H : Bytes → Out) (a : Rho × Mat) (k : KeyDraw) (m : Bytes) :
    ∃ (τ : Tape Fq) (s : Sig) (o₁ o₂ o₃ : List Fq),
      let h := signing (prepare a.2) (completion H a (Common.image a.2 k.key) (modq k.key.1))
      let log : Log := [(0, m, some s)]
      h (.message 0 m) ([.before τ 10], []) = pure ([], [.after [o₁, o₂, o₃]], log) ∧
      h (.step 0) ([.after [o₁, o₂, o₃]], log) = pure (o₁, [.after [o₂, o₃]], log) ∧
      h (.step 0) ([.after [o₂, o₃]], log) = pure (o₂, [.after [o₃]], log) ∧ ¬ Given (len := 137077) [.after [o₃]] log m s ∧
      h (.step 0) ([.after [o₃]], log) = pure (o₃, [.after []], log) ∧ Given (len := 137077) [.after []] log m s := by
  obtain ⟨τ, r, s, h1, h2, h3, h4⟩ := signs_somewhere H a.2 k (muOf H (.of a (Common.image a.2 k.key)) m)
  obtain ⟨o₁, o₂, o₃, h5⟩ := List.length_eq_three.1 h4
  refine ⟨τ, s, o₁, o₂, o₃, ?_, rfl, rfl, by simp [Given], rfl, ⟨0, by simp, rfl⟩⟩
  have e : Reduce.readyAt (Reduce.runs (prepare a.2)) [.before τ 10] 0 = some r := by
    simp [Reduce.readyAt, Reduce.ready, Reduce.runs, h1, h2]
  rw [signing, Reduce.respond_message, e]
  simp only [Option.elim, completion, h3, h5]
  rfl

theorem mean_lt {α : Type} {p : PMF α} {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) (h1 : ∀ a, f a ≤ 1) {a : α} (ha : a ∈ p.support)
    (hl : f a < g a) : mean p f < mean p g :=
  ENNReal.tsum_lt_tsum (mean_ne_top p h1) (fun x => mul_le_mul_right (h x) _)
    (ENNReal.mul_lt_mul_right ha (PMF.apply_ne_top p a) hl)
/-- Starts an attempt, runs its preparation, gives it the empty message, sees nothing more and outputs a guess. -/
def stopped (n : ℕ) (guess : PMF Sig) : Run (Bytes × Sig) := do
  let _ ← call Call.start
  steps 0 n
  let _ ← call (Call.message 0 [])
  let σ ← sample guess
  pure ([], σ)
theorem steps_zero {len : ℕ} {ρ : Type} (prep : Reduce.Tp len → Circ Fq (Option ρ)) (sg) (τ : Reduce.Tp len) (k n : ℕ) (log : Log) :
    (steps 0 n).serve (signing prep sg) ([.before τ k], log) = pure ((), [.before τ (k + n)], log) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => exact (ih (k + 1)).trans (by rw [Nat.add_right_comm, Nat.add_assoc])
theorem stopped_support {len n : ℕ} {ρ : Type} {prep : Reduce.Tp len → Circ Fq (Option ρ)} {sg} {τ r} {guess : PMF Sig} {σ}
    (h1 : (prep τ).run.2 = some r) (h2 : (prep τ).run.1.length = n) (hσ : σ ∈ guess.support) :
    (([], σ), [.after (sg r []).1], [(0, [], (sg r []).2)]) ∈ (law ((stopped n guess).serve (signing prep sg) ([], []))).support := by
  have e : Reduce.readyAt (Reduce.runs prep) [.before τ (0 + n)] 0 = some r := by
    show Reduce.ready (Reduce.runs prep) τ (0 + n) = _
    rw [Reduce.ready, if_pos (show (Reduce.runs prep τ).1.length ≤ 0 + n from h2.le.trans (Nat.le_add_left _ _))]; exact h1
  have e1 : signing prep sg (.message 0 []) ([.before τ (0 + n)], []) =
      pure ([], [.after (sg r []).1], [(0, [], (sg r []).2)]) := by
    rw [signing, Reduce.respond_message, e]; rfl
  have e0 : (stopped n guess).serve (signing prep sg) ([], []) = .draw (unif (Reduce.Tp len)) fun τ =>
      (steps 0 n >>= fun _ => call (Call.message 0 []) >>= fun _ => sample guess >>= fun σ => pure ([], σ) : Run _).serve
        (signing prep sg) ([.before τ 0], []) := rfl
  have e2 (s : Reduce.St len Log) : (sample guess >>= fun σ => pure ([], σ) : Run (Bytes × Sig)).serve (signing prep sg) s =
      .draw guess fun σ => .ret (([], σ), s) := rfl
  rw [e0, law_draw, PMF.mem_support_bind_iff]
  refine ⟨τ, PMF.mem_support_uniformOfFintype _, ?_⟩
  rw [serve_then (steps_zero ..), serve_then (serve_call e1), e2, law_draw, PMF.mem_support_bind_iff]
  exact ⟨σ, hσ, by rw [law_ret]; exact (PMF.mem_support_pure_iff _ _).2 rfl⟩
/-- The adversary that stops its attempt at the message, and guesses the tape and the key. -/
def guesser (H : Bytes → Out) : Adversary := fun pk _ => stopped 10 <| (unif (Tape Fq × Vec 5 Fq)).map fun y =>
  ((prepare pk.1.2 y.1).run.2.bind fun r => (completion H pk.1 pk.2 y.2 r []).2).getD ⟨[], 0, fun _ => true⟩
/-- Control: it wins here more often than in the strong box game, so some added term is needed. This does
not show that the MLWE terms are. -/
theorem needed (H : Bytes → Out) (E : Rho → Mat) :
    (World.plain H E).Pr (Circuit.game H E true (guesser H)) < (World.plain H E).Pr (game H E (guesser H)) := by
  refine (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).2 ?_
  show law (Circuit.game H E true (guesser H)) True < law (game H E (guesser H)) True
  rw [game_eq, Reduce.game_eq, ← mean_ind_true, law_bind, law_sample, mean_bind]
  obtain ⟨κ, k, hk⟩ := key_somewhere
  refine mean_lt (fun κ => ?_) (fun _ => mean_le_one _ ind_le_one) (PMF.mem_support_uniformOfFintype κ) ?_
  · cases (keyPrepare κ).run.2 with
    | none => exact ((congrArg (mean · Common.ind) (law_ret False)).trans ((mean_pure False _).trans (ind_neg id))).le
    | some k =>
      simp only [Option.elim, Reduce.rest, keyed]
      generalize (keyFinish E k).run.2 = x
      exact cover_keyed H (prepare (E x.1)) (completion H (x.1, E x.1) x.2 k.s1) _ _
  obtain ⟨k₀, rfl⟩ := material_of Main.generates hk
  have hF := Main.generates.2 E k₀
  obtain ⟨τ, r, σ, h1, h2, h3, h4⟩ := signs_somewhere H (E k₀.2.2) k₀
    (muOf H (.of (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key)) [])
  have hv := Main.signs H E κ τ _ r [] σ hk
  rw [hF] at hv
  have hv' : valid H (.of (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key)) ([], σ) = 1 :=
    (ENNReal.toReal_eq_one_iff _).1 (hv h1 h3)
  simp only [hk, Option.elim, Reduce.rest, keyed, hF]
  refine (strong_eq H (prepare (E k₀.2.2)) (completion H (k₀.2.2, E k₀.2.2) _ k₀.material.s1) _ _).trans_lt ?_
  refine mean_lt (unlogged_le H _) (fun _ => mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _))
    (stopped_support (σ := σ) h1 h2 ((PMF.mem_support_map_iff _ _ _).2
      ⟨(τ, modq k₀.key.1), PMF.mem_support_uniformOfFintype _, by
        rw [h1, Option.bind_some, completion, h3, Option.getD_some]⟩)) ?_
  have h5 : (completion H (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key) k₀.material.s1 r []).2 = some σ := h3
  have h6 : (completion H (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key) k₀.material.s1 r []).1.length = 3 := h4
  generalize completion H (k₀.2.2, E k₀.2.2) (Common.image (E k₀.2.2) k₀.key) k₀.material.s1 r [] = c at h5 h6
  obtain ⟨o₁, o₂, o₃, h7⟩ := List.length_eq_three.1 h6
  dsimp only
  rw [hv', h5, h7, ind_neg (by simp), ind_pos (by simp [Given])]
  simp
end Gyre.Circuit.Released
