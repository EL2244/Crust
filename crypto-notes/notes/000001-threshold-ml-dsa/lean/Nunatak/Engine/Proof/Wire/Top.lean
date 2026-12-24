import Nunatak.Engine.Proof.Wire.Chain
/-! # The two ends of the PRF term, and the claim -/
noncomputable section
namespace Nunatak.Engine.Wire
open Classical Function Common Nunatak.Protocol
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {F : Field₂} {M : EtaMac} {L : ℕ} [EarlyRule] (c : Corruption) (C : Code F M L)
  (Fw : PairKey → Sid → Record F M L) {υ : Type} (g : (y : W.Q) → υ → PMF (W.R y × υ))

/-- The byte game with the seeds and pads of the hidden keys read from tables. -/
def fixedBody (A : Party × Sid → Seed F M) (P : PadIx → Fin L → Fin 256) (strong : Bool) (B : Forger F M W) :
    Prog ((W.Q ⊕ Call F M) ⊕ Hash) (Two (Two W.R (Call.Reply F M)) Hash.Reply) Prop :=
  play W c C Fw (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y)) (fun p sd => pure (A (p, sd)))
    (fun p name i j => pure (P (p, name, i, j))) strong B
theorem open_fill (T : Party × Sid → Record F M L) (strong : Bool) (B : Forger F M W) :
    (openProg W c C Fw strong B).via (fill (fun _ => none) T) = aside (ν F M) (aside Hash.ν
      (fixedBody c C Fw (fun x => (T x).1) (fun x => (T (x.1, x.2.1)).2 x.2.2.1 x.2.2.2) strong B)) := by
  unfold openProg fixedBody
  dsimp only
  rw [via_aside, via_aside, play_via]
  congr 3
  funext y; rcases y with y | y <;> rfl
theorem first_end (strong : Bool) (B : Forger F M W) (u : υ) :
    val g (Prod.fst <$> (openProg W c C Fw strong B).serve (Common.Channels.underKeys Fw) fun _ => none) u ind =
      val g (game W c C Fw strong B) u ind := by
  rw [val_underKeys, game, gameBody, aside, aside, val_aside, val_aside, val_draw]
  simp only [open_fill, aside, val_aside]
  rw [show table Party PairKey = unif (Party → PairKey) from congrArg (fun i => @unif _ i _) (Subsingleton.elim _ _)]
  rfl
theorem second_end (strong : Bool) (B : Forger F M W) (u : υ) :
    val g (aside (fun _ => unif (Record F M L)) (openProg W c C Fw strong B)) u ind =
      val (base L (both g (ν F M))) (playOn c C Fw (randomOn c Fw lift₂) lift₂ hash₂ pad₂ strong B)
        (fun _ => none, fun _ => none, fun _ => none, u) ind := by
  rw [aside, val_aside, val_eager, val_eager]
  simp only [open_fill, aside, val_aside]
  rw [mean_table_split fun A P => val (both (both g (ν F M)) Hash.ν) (fixedBody c C Fw A P strong B)
    (fun _ => none, fun _ => none, u) ind]
  refine congrArg _ (funext fun P => ?_)
  have e1 : (playOn c C Fw (randomOn c Fw lift₂) lift₂ hash₂ pad₂ strong B).via (fill (fun _ => none) P) =
      playOn c C Fw (randomOn c Fw fun y => call (Sum.inl y)) (fun y => call (Sum.inl y)) (fun y => call (Sum.inr y))
        (fun p name i j => pure (P (p, name, i, j))) strong B := by
    rw [via_eq_serve]
    exact playOn_serve c C Fw (fun _ => ()) (randomOn_via c Fw _ lift₂) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) strong B
  have e2 := playOn_serve (W := W) c C Fw (fun st => st.seeds)
    (hook_table c Fw fun y => call (R := Two (Two W.R (Call.Reply F M)) Hash.Reply) (Sum.inl y))
    (lift₁ := fun y => (call (R := Two (Two W.R (Call.Reply F M)) Hash.Reply) (Sum.inl y)).via
      fun q => call (R := Two _ fun _ : Party × Sid => Seed F M) (Sum.inl q))
    (hash₁ := fun y => call (Sum.inl (Sum.inr y)))
    (pad₁ := fun p name i j => pure (P (p, name, i, j))) (lift := fun y => call (Sum.inl y)) (hash := fun y => call (Sum.inr y))
    (pad := fun p name i j => pure (P (p, name, i, j))) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) strong B
  rw [e1, ← e2, val_aside]
  refine Eq.symm ((val_eager _ _ _ _ _).trans (congrArg _ (funext fun A => ?_)))
  congr 1
  rw [← play_eq, play_via]; rfl
omit [EarlyRule] in
theorem pr_val {Q : Type} {R : Q → Type} (E : Env Q R) (p : Prog Q R Prop) :
    E.Pr p = (mean E.start fun u => val E.answer p u ind).toReal := E.pr_eq_mean p
theorem realizes : Realizes := by
  intro _ W F M L C Fw strong c B n q h
  have e1 : W.env.Pr (Prod.fst <$> (openProg W c C Fw strong B).serve (Common.Channels.underKeys Fw) fun _ => none) =
      W.Pr (game W c C Fw strong B) := by simp only [World.Pr, pr_val, first_end]
  have e2 : W.env.Pr (aside (fun _ => unif (Record F M L)) (openProg W c C Fw strong B)) ≤
      W.Pr (randGame W c (seeds Fw) strong false (toLink c C Fw B)) + linkLoss n q := by
    simp only [World.Pr, pr_val, second_end]
    refine toReal_le_add_ofReal (mean_ne_top _ fun _ => val_le_one _ _ ind_le_one) (by unfold linkLoss; positivity) ?_
    rw [← mean_add_const]
    refine mean_mono _ fun u _ => (chain c C Fw strong B h u).trans_eq ?_
    congr 1
    rw [linkLoss, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), show (q : ℝ) + 2 * n = ((q + 2 * n : ℕ) : ℝ) by push_cast; ring]
    simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ← mul_div_assoc, mul_one, pow_two]
  unfold Common.Channels.prfMany
  rw [e1]; linarith
end Nunatak.Engine.Wire
