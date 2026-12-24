import Freshet.Proof.Core.HopC
/-! # Reading `H` at a slot's challenge seed at its showing, and forgetting the answer, changes nothing

The game that reads `H` at the first 48 bytes of `v` when the slot is shown and forgets the answer, and the game that does
not read it then, give one probability: a random oracle's answer that nothing reads may be drawn or not
(`ShortLived.Steps.oddsAt_unread`). Both read it again when the slot is bound. -/
noncomputable section
namespace Freshet.Core.Games
open Common ShortLived ShortLived.Steps Classical Finset Function
variable {S : Signer}

/-- Two hosts that give one probability for every continuation, from every state and table, serve every program alike. -/
theorem oddsAt_serve_congr {σ α : Type} {k k' : (x : Move S.X S.Off) → σ → Prg (x.Reply × σ)}
    (step : ∀ x s (G : x.Reply × σ → Prg Prop) T, oddsAt (k x s >>= G) T = oddsAt (k' x s >>= G) T)
    (p : Prog (Move S.X S.Off) Move.Reply α) (s : σ) (fin' : α × σ → Prg Prop) (T : Tab fun _ : Bytes => Out) :
    oddsAt (p.serve k s >>= fin') T = oddsAt (p.serve k' s >>= fin') T := by
  induction p using Prog.induction_do generalizing s T with
  | hp a => rfl
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    rw [oddsAt_sample, oddsAt_sample]
    exact congrArg _ (funext fun b => ih b s T)
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    rw [step x s (fun r => (f r.1).serve k r.2 >>= fin') T, oddsAt_seq, oddsAt_seq]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)

/-- At a showing, the game that reads `H` and forgets the answer, and the one that does not read it, give one probability
for every continuation. -/
theorem oddsAt_show_unread (a : Rho × Mat) (o₀ : S.Off) (k : ℕ) (g : ZMod 512) (st : W)
    (G : Option S.X × W → Prg Prop) (T : Tab fun _ : Bytes => Out) :
    oddsAt (showing S a o₀ none true true false k g st >>= G) T =
      oddsAt (showing S a o₀ none true false false k g st >>= G) T := by
  unfold showing
  rcases ht : st.t with _ | t
  · rfl
  rcases hs : st.slots k with _ | e
  · by_cases hk : k < S.cap
    · simp only [if_pos hk, if_true, LawfulMonad.bind_assoc]
      rw [oddsAt_seq, oddsAt_seq]
      refine congrArg _ (funext fun c => ?_)
      simp only [fresh, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp]
      rw [oddsAt_sample, oddsAt_sample]
      refine congrArg _ (funext fun w => ?_)
      simp only [showPost, map_eq_bind_pure_comp, LawfulMonad.bind_assoc, pure_bind, Function.comp, if_false,
        Bool.false_eq_true]
      exact oddsAt_unread _ _ _
    · simp [hk]
  · rfl

/-- **Hop D.** The game that reads `H` at showing and forgets it, and the game that does not, have one probability. -/
theorem pr_B_eq_C (o₀ : S.Off) (𝒜 : Adversary S) :
    Pr (game S o₀ true true false 𝒜) = Pr (game S o₀ true false false 𝒜) := by
  rw [pr_eq, pr_eq]
  refine congrArg ENNReal.toReal ?_
  unfold game
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun a => ?_)
  rw [oddsAt_sample, oddsAt_sample]
  refine congrArg _ (funext fun s => ?_)
  refine oddsAt_serve_congr (fun x st G T => ?_) (𝒜 a) (W.start s) (fun r => fin a r.1 r.2) _
  cases x with
  | «show» k g => exact oddsAt_show_unread a o₀ k g st G T
  | hash y => rfl
  | key r o => rfl
  | bind k msg w1 => rfl
  | answer k => rfl
end Freshet.Core.Games
