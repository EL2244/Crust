import Common.Threshold.Proof.Adaptive
/-! # A control: the guess of the corrupt set needs a key that an unguessed machine announced

One machine makes a key and announces it, and the adversary then corrupts it and forges. This adversary wins the adaptive
game with chance 1. The reduction that guesses no machine cannot answer the corruption, and the one that guesses the
machine does not log its announcement, so both lose. Hence `Guessing` fails without its dealer, and `GuessingSpared` fails
without its restriction on keys. -/
noncomputable section
namespace Common.Threshold.Unanchored
open Classical Finset Function

abbrev lone : Types := { Id := Unit, Card := Unit, Pub := Unit, Key := Unit, Msg := Unit, Sig := Bool }
/-- Each step announces the key, and the signature `true` is valid. -/
abbrev announcer : Scheme lone Empty fun _ => Unit where
  In := Unit
  Out := Unit
  State := Unit
  setup := pure ((), fun _ => (), ())
  card _ _ := ()
  coins := .pure ()
  step _ _ _ _ _ := pure (((), [.key ()]), ())
  ideal _ _ x := x.elim
  verify _ _ _ s := pure (s = true)
def pair : Committee lone := ⟨2, {()}, 0⟩
/-- Runs key generation, corrupts the machine, and forges if the corruption is answered. -/
def thief : Adversary announcer (Forgery lone) := fun _ =>
  .ask (.step () 0 (.inl (.keygen pair ()))) fun _ => .ask (.corrupt ()) fun s => .ret ⟨⟨(), pair⟩, (), s.isSome⟩

theorem pr_of_leaves {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves id p) : 1 ≤ E.Pr p := by
  have : (Prog.ret True : Prog Q R Prop).Le p := by
    induction p with
    | ret a => exact .ret fun _ => h
    | draw d k ih => exact Prog.Le.ret_bind (p := sample d) fun b => ih b (h b)
    | ask x k ih => exact Prog.Le.ret_bind (p := call x) fun b => ih b (h b)
  refine le_trans ?_ (this.pr E)
  rw [Env.Pr, ← Prog.pure_eq, Env.law_pure]; simp
theorem pr_of_never {Q : Type} {R : Q → Type} (E : Env Q R) {p : Prog Q R Prop} (h : Leaves (¬ ·) p) : E.Pr p ≤ 0 := by
  have : p.Never := by
    have := Prog.Never.bind (p := p) (k := .ret) (h.mono fun _ => .ret)
    rwa [bind_ret] at this
  refine le_trans ((this.le (.ret False)).pr E) ?_
  rw [Env.Pr, ← Prog.pure_eq, Env.law_pure]; simp

theorem fails : ¬ GuessingUnanchored := by
  intro h
  have := h lone Empty _ announcer (fun _ => 1) Env.closed thief 1 0 (fun _ => by simp [thief, Prog.Calls])
  refine absurd (le_trans (pr_of_leaves _ ?_) (this.trans (sum_nonpos fun G _ => pr_of_never _ ?_))) (by norm_num)
  · simp [Model.game, Model.play, thief, Prog.serve, Model.answer, Model.adaptive, Model.static, Log.Corrupt,
      Log.Started, Log.add, Prog.bind_eq, Prog.bind, sample, Prog.pure_eq, Leaves, Model.unapproved, Model.forged, Model.valid]
    have hu : Log.Unmoved (S := announcer)
        ⟨(), [.corrupt (), .step () 0 (.inl (.keygen pair ())) () [.key ()]]⟩ := by simp [Log.Unmoved, Log.Started]
    refine ⟨⟨.inr ⟨(), by simp [pair], (), rfl, 0, (), by simp [Log.Started], by simp [Log.Noted]⟩, fun h r => ?_⟩,
      fun h r => ?_⟩
    · rw [hu.reach r]
      exact ⟨lt_of_le_of_lt (card_filter_le _ _) (by simp [pair]), le_trans (card_filter_le _ _) (by simp [pair])⟩
    · rintro ⟨r, -, c, -, i, -, run, hs⟩
      simp [Log.Started] at hs
  · by_cases hG : () ∈ G
    · simp [Model.game, Model.play, thief, Prog.serve, Model.static, Prog.bind_eq, Prog.bind, sample, Prog.pure_eq, Leaves,
        Model.unapproved, Model.forged, Model.valid, guess, guessHost, hG, Prog.map_eq, Scheme.stepHere, Prog.via]
      rintro ⟨h | ⟨c, -, i, -, run, aux, hs, -⟩, -⟩
      · exact h.elim
      · simp [Log.Started] at hs
    · simp [Model.game, Model.play, thief, Prog.serve, Model.static, Prog.bind_eq, Prog.bind, sample, Prog.pure_eq, Leaves,
        Model.unapproved, Model.forged, Model.valid, guess, guessHost, hG, Prog.map_eq, call, Model.answer, Log.Corrupt, Log.Started, Log.add]
end Common.Threshold.Unanchored
