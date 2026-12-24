import GyreHelped.Proof.Online.Sim
/-! # The chain of hybrids over false openings, and the claims

Hybrid `τ` answers false openings of the first `τ` attempts uniformly. Hybrids `τ` and `τ + 1` agree unless attempt `τ`
is opened at false high bits (`val_notLied`). The chance of a win together with that event is the distinguisher `lieTest`
on a true sample, once its mask is drawn inside attempt `τ` (`val_mix`) and the mask and signature that the event never
reads are forgotten (`val_swap`). On a uniform sample the two distinguishers agree (`val_flat`). The last hybrid is won no
more often than the wrapped game (`sim_le`). -/
noncomputable section
namespace GyreHelped.Online
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown)
open Wrapped (Prep)
open scoped BigOperators ENNReal

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger H expandA)

/-- The chance of `last` in hybrid `τ`. -/
def hyb (last : PK → Bytes × Sig → State → ℝ≥0∞) (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  val H (PK.of a (image a.2 s)) (trueAns H a.2 s) (hybLie s τ) (last (PK.of a (image a.2 s))) (B (a, image a.2 s))
    State.empty
/-- The answers to attempts of the distinguisher `lieTest` for attempt `τ` on the value `b`. -/
def testAns (A : Mat) (s : Pair) (b : Vec 6 Fq) (τ : ℕ) : Ans := fun j d mu =>
  if j = τ then (fun v => ((v.1, none), none)) <$> view (fixedHash H) A s b d mu else attempt (fixedHash H) A s d mu
/-- Its answers to false openings. -/
def testLie (s : Pair) (τ : ℕ) (fromView : Bool) : Lie := fun j v c c' =>
  if j < τ ∨ (j = τ ∧ fromView = false) then sample (unif (Vec 5 Fq × Vec 6 Fq)) else pure (atChallenge s c c' v)
/-- The distinguisher on a true sample. -/
def onTrue (fromView : Bool) (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean maskKey fun e => val H (PK.of a (image a.2 s)) (testAns H a.2 s (image a.2 e) τ) (testLie s τ fromView)
    (winsLied H (PK.of a (image a.2 s)) τ) (B (a, image a.2 s)) State.empty
/-- The distinguisher on a uniform sample. -/
def onFlat (fromView : Bool) (τ : ℕ) : ℝ≥0∞ := Gyre.Online.overKeys expandA fun a s =>
  mean (unif (Vec 6 Fq)) fun b => val H (PK.of a (image a.2 s)) (testAns H a.2 s b τ) (testLie s τ fromView)
    (winsLied H (PK.of a (image a.2 s)) τ) (B (a, image a.2 s)) State.empty

theorem hybLie_zero (s : Pair) : hybLie s 0 = fun _ v c c' => pure (atChallenge s c c' v) := by
  funext j v c c'; simp [hybLie]

theorem game_eq : (World.plain H expandA).Pr (game H expandA B) = (hyb H expandA B (wins H) 0).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (mean_ind_true _).trans ?_
  refine (game_law H expandA B (rho, expandA rho) s _ _).trans ?_
  show _ = val H _ (trueAns H (expandA rho) s) (hybLie s 0) _ _ _
  rw [hybLie_zero]; rfl

theorem mlwe_eq (x : Bool) (τ : ℕ) : (World.plain H expandA).mlwe maskKey (lieTest H expandA x B τ) =
    (onTrue H expandA B x τ).toReal - (onFlat H expandA B x τ).toReal := by
  have inner (a : Rho × Mat) (b : Vec 6 Fq) : law (lieTest H expandA x B τ a b) True =
      mean Stock.key fun s => val H (PK.of a (image a.2 s)) (testAns H a.2 s b τ) (testLie s τ x)
        (winsLied H (PK.of a (image a.2 s)) τ) (B (a, image a.2 s)) State.empty := by
    refine (mean_ind_true _).symm.trans ((Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_)))
    rw [mean_ind_true]
    exact test_law H expandA B a s _ _ τ
  refine congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) ?_ ?_
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean maskKey) (funext fun e => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _
  · refine (mean_ind_true _).symm.trans ((Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_)))
    refine (Gyre.Online.law_sample_mean _ _ _).trans ?_
    refine (congrArg (mean (unif (Vec 6 Fq))) (funext fun b => (mean_ind_true _).trans (inner _ _))).trans ?_
    exact mean_comm _ _ _
end Top

section Laws
variable (H : Bytes → Out) (A : Mat) (s : Pair)

/-- The answers to attempts with the sample drawn from `ν` inside attempt `τ`. -/
def mixAns (ν : PMF (Vec 6 Fq)) (τ : ℕ) : Ans := fun j d mu =>
  if j = τ then (do let b ← sample ν; (fun v => ((v.1, none), none)) <$> view (fixedHash H) A s b d mu)
  else attempt (fixedHash H) A s d mu

theorem law_attempt_erase (d : Vec 6 Fq) (mu : Bytes) : (law (attempt (fixedHash H) A s d mu)).map eraseY =
    maskKey.bind fun e => (law (view (fixedHash H) A s (image A e) d mu)).map fun o => ((o.1, none), none) := by
  refine ext_mean fun g => ?_
  unfold attempt
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
  simp only [mean_map, mean_bind]
  refine congrArg _ (funext fun e => ?_)
  rw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun o => ?_)
  obtain ⟨v, ct, c⟩ := o
  dsimp only
  rw [Gyre.Online.law_pure, mean_pure]
  split_ifs <;> rfl

theorem law_mix (ν : PMF (Vec 6 Fq)) (τ : ℕ) (d : Vec 6 Fq) (mu : Bytes) : law (mixAns H A s ν τ τ d mu) =
    ν.bind fun b => (law (view (fixedHash H) A s b d mu)).map fun o => ((o.1, none), none) := by
  simp only [mixAns, if_true]
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
  exact congrArg _ (funext fun b => Gyre.Online.law_map _ _)

theorem test_mix (pk : PK) (lie : Lie) (ν : PMF (Vec 6 Fq)) (τ : ℕ) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run)
    (st : State) : mean ν (fun b => val H pk (testAns H A s b τ) lie last p st) = val H pk (mixAns H A s ν τ) lie last p st :=
  val_mix H pk lie τ ν (fun b => testAns H A s b τ) (mixAns H A s ν τ)
    (fun b j hj => by unfold testAns mixAns; simp only [hj, if_false])
    (fun d mu => by
      simp only [mixAns, testAns, if_true]
      rw [Gyre.Online.law_bind, Gyre.Online.law_sample]) last p st

/-- On a true sample, the distinguisher for attempt `τ` is the chance of a win with a false opening of attempt `τ`
under the true attempts. -/
theorem onTrue_at (pk : PK) (lie : Lie) (τ : ℕ) (p : Run) :
    mean maskKey (fun e => val H pk (testAns H A s (image A e) τ) lie (winsLied H pk τ) p State.empty) =
      val H pk (trueAns H A s) lie (winsLied H pk τ) p State.empty := by
  rw [← mean_map maskKey (image A) fun b => val H pk (testAns H A s b τ) lie (winsLied H pk τ) p State.empty,
    test_mix]
  refine val_swap H pk lie τ (fun j hj => by unfold mixAns trueAns; simp only [hj, if_false]) (fun d mu => ?_) p _
    uniq_empty
  rw [law_mix, show trueAns H A s τ d mu = attempt (fixedHash H) A s d mu from rfl, law_attempt_erase, PMF.bind_map,
    PMF.map_bind]
  refine congrArg _ (funext fun e => ?_)
  rw [Function.comp_apply, PMF.map_comp]
  rfl

/-- The answer to an attempt on a uniform sample shows a uniform view. -/
theorem law_mix_flat (hu : UniformView) (τ : ℕ) (d : Vec 6 Fq) (mu : Bytes) :
    law (mixAns H A s (unif (Vec 6 Fq)) τ τ d mu) = (unif View).map fun v => ((v, none), none) := by
  rw [law_mix, ← hu H A s d mu, PMF.map_bind]
  refine congrArg _ (funext fun b => ?_)
  rw [PMF.map_comp]
  rfl
end Laws

theorem atChallenge_uniform (s : Pair) (c c' : Fin 256 → ℤ) (w1 : Vec 6 (ZMod 16)) :
    (unif (Vec 5 Fq × Vec 6 Fq)).map (fun z => atChallenge s c c' (w1, z)) = unif (Vec 5 Fq × Vec 6 Fq) := by
  have e : (fun z : Vec 5 Fq × Vec 6 Fq => atChallenge s c c' (w1, z)) =
      fun z => (-(8 • scale c (modq s.1)) + 8 • scale c' (modq s.1), 16 • scale c (modq s.2) - 16 • scale c' (modq s.2)) + z := by
    funext z
    refine Prod.ext ?_ ?_ <;> simp only [atChallenge, Prod.fst_add, Prod.snd_add] <;> abel
  rw [e]
  exact unif_map_add _

theorem overKeys_congr (expandA : Rho → Mat) {f g : Rho × Mat → Pair → ℝ≥0∞} (h : ∀ a s, f a s = g a s) :
    Gyre.Online.overKeys expandA f = Gyre.Online.overKeys expandA g := by
  unfold Gyre.Online.overKeys
  congr 1; funext rho; congr 1; funext s; exact h _ _

theorem overKeys_add (expandA : Rho → Mat) (f g : Rho × Mat → Pair → ℝ≥0∞) :
    Gyre.Online.overKeys expandA (fun a s => f a s + g a s) =
      Gyre.Online.overKeys expandA f + Gyre.Online.overKeys expandA g := by
  unfold Gyre.Online.overKeys
  rw [← mean_add]; congr 1; funext rho; rw [← mean_add]

section Chain
variable (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger H expandA)

theorem testLie_true (s : Pair) (τ : ℕ) : testLie s τ true = hybLie s τ := by
  funext j v c c'; simp [testLie, hybLie]
theorem testLie_false (s : Pair) (τ : ℕ) : testLie s τ false = hybLie s (τ + 1) := by
  funext j v c c'
  by_cases h : j < τ + 1
  · have : j < τ ∨ j = τ := by omega
    simp [testLie, hybLie, h, this]
  · have : ¬ (j < τ ∨ j = τ) := by omega
    simp only [testLie, hybLie, h, if_false]
    rw [if_neg (by simpa using this)]

theorem onTrue_true (τ : ℕ) : onTrue H expandA B true τ = hyb H expandA B (fun pk => winsLied H pk τ) τ := by
  unfold onTrue hyb
  refine overKeys_congr expandA fun a s => ?_
  rw [testLie_true]
  exact onTrue_at H _ s _ _ τ _

theorem onTrue_false (τ : ℕ) : onTrue H expandA B false τ = hyb H expandA B (fun pk => winsLied H pk τ) (τ + 1) := by
  unfold onTrue hyb
  refine overKeys_congr expandA fun a s => ?_
  rw [testLie_false]
  exact onTrue_at H _ s _ _ τ _

/-- **On a uniform sample the two distinguishers agree.** -/
theorem onFlat_eq (hu : UniformView) (τ : ℕ) : onFlat H expandA B true τ = onFlat H expandA B false τ := by
  unfold onFlat
  refine overKeys_congr expandA fun a s => ?_
  refine (test_mix H _ s _ _ _ τ _ _ _).trans ((?_ : _ = _).trans (test_mix H _ s _ _ _ τ _ _ _).symm)
  have h := val_flat H (PK.of a (image a.2 s))
    (mixAns H a.2 s (unif (Vec 6 Fq)) τ) τ (lie1 := testLie s τ true) (lie2 := testLie s τ false)
    (fun j hj => by funext v c c'; simp [testLie, hj])
    (fun w1 c c' z' => by
      simp only [testLie, lt_irrefl, true_and, Bool.true_eq_false, or_false, if_false, and_true, or_true, if_true]
      rw [Gyre.Online.law_sample]
      simp only [Gyre.Online.law_pure]
      exact atChallenge_uniform s c c' w1)
    (law_mix_flat H _ s hu τ) (B (a, image a.2 s)) State.empty uniq_empty
  simpa only [mapAt_of_le uniq_empty (Nat.zero_le τ), mean_const] using h

theorem hybNot_eq (τ : ℕ) : hyb H expandA B (fun pk => winsNot H pk τ) τ = hyb H expandA B (fun pk => winsNot H pk τ) (τ + 1) := by
  unfold hyb
  refine overKeys_congr expandA fun a s => ?_
  exact val_notLied H _ _ (fun j hj => by
    funext v c c'
    have : j < τ ↔ j < τ + 1 := by omega
    simp only [hybLie, this]) _ _

theorem hyb_split (τ' τ : ℕ) : hyb H expandA B (wins H) τ =
    hyb H expandA B (fun pk => winsLied H pk τ') τ + hyb H expandA B (fun pk => winsNot H pk τ') τ := by
  unfold hyb
  rw [← overKeys_add]
  refine overKeys_congr expandA fun a s => ?_
  refine Eq.trans ?_ (val_add H _ _ _ _ _ _ _)
  exact congrArg (fun F => val H _ _ _ F _ _) (funext fun o => funext fun st => wins_split H _ τ' o st)

theorem hyb_le_one (last : PK → Bytes × Sig → State → ℝ≥0∞) (h : ∀ pk o st, last pk o st ≤ 1) (τ : ℕ) :
    hyb H expandA B last τ ≤ 1 :=
  Gyre.Online.overKeys_le_one _ fun _ _ => val_le_one H _ _ _ (h _) _ _

theorem onTrue_le_one (x : Bool) (τ : ℕ) : onTrue H expandA B x τ ≤ 1 :=
  Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => val_le_one H _ _ _ (winsLied_le_one H _ τ) _ _
theorem onFlat_le_one (x : Bool) (τ : ℕ) : onFlat H expandA B x τ ≤ 1 :=
  Gyre.Online.overKeys_le_one _ fun _ _ => mean_le_one _ fun _ => val_le_one H _ _ _ (winsLied_le_one H _ τ) _ _

/-- **One hop.** Hybrid `τ` less hybrid `τ + 1` is the difference of the two distinguishers' advantages. -/
theorem hyb_step (hu : UniformView) (τ : ℕ) : (hyb H expandA B (wins H) τ).toReal =
    (hyb H expandA B (wins H) (τ + 1)).toReal + ((World.plain H expandA).mlwe maskKey (lieTest H expandA true B τ) -
      (World.plain H expandA).mlwe maskKey (lieTest H expandA false B τ)) := by
  have fin {x : ℝ≥0∞} (h : x ≤ 1) : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h
  rw [mlwe_eq, mlwe_eq, hyb_split H expandA B τ τ, hyb_split H expandA B τ (τ + 1), ← hybNot_eq, ← onTrue_true,
    ← onTrue_false, onFlat_eq H expandA B hu,
    ENNReal.toReal_add (fin (onTrue_le_one H expandA B _ _)) (fin (hyb_le_one H expandA B _ (fun pk => winsNot_le_one H pk τ) _)),
    ENNReal.toReal_add (fin (onTrue_le_one H expandA B _ _)) (fin (hyb_le_one H expandA B _ (fun pk => winsNot_le_one H pk τ) _))]
  ring

theorem hyb_chain (hu : UniformView) (n : ℕ) : (hyb H expandA B (wins H) 0).toReal = (hyb H expandA B (wins H) n).toReal +
    ∑ τ ∈ range n, ((World.plain H expandA).mlwe maskKey (lieTest H expandA true B τ) -
      (World.plain H expandA).mlwe maskKey (lieTest H expandA false B τ)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [ih, hyb_step H expandA B hu n, sum_range_succ]; ring

theorem hyb_last {N : ℕ} (hN : Starts H expandA B N) : (hyb H expandA B (wins H) N).toReal ≤
    (World.plain H expandA).Pr (prep.game H expandA (toWrapped H expandA B)) := by
  rw [prep.game_eq H expandA 0 (toWrapped H expandA B)]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (Gyre.Online.overKeys_le_one _ fun _ _ =>
    prep.runWin_le_one H expandA _ _ _ _)) ?_
  unfold hyb Prep.hybrid
  refine mean_mono _ fun rho _ => mean_mono _ fun s _ => ?_
  have e : prep.hybAns H 0 0 (rho, expandA rho) s = prep.trueAnswer H (expandA rho) s := funext fun j => by
    simp [Prep.hybAns]
  refine (sim_le H expandA B (rho, expandA rho) s hN).trans_eq ?_
  exact congrArg (fun F => prep.val H _ F (prep.wins H _) (toWrapped H expandA B ((rho, expandA rho), image (expandA rho) s))
    Prep.State.empty) e.symm
end Chain

/-! ## The claims -/

/-- **False openings cost two MLWE terms an attempt**, given that the view of an attempt on a uniform sample is uniform. -/
theorem lies_of (hu : UniformView) : Lies := by
  intro H expandA N B hN
  dsimp only
  rw [game_eq H expandA B, hyb_chain H expandA B hu N]
  linarith [hyb_last H expandA B hN]

theorem calls_ite {Q : Type} {R : Q → Type} {α : Type} {o : Q → Bool} {c : Prop} {inst : Decidable c}
    {p p' : Prog Q R α} {m : ℕ} (h : p.Calls o m) (h' : p'.Calls o m) : (@ite _ c inst p p').Calls o m := by
  rcases inst with hc | hc
  · exact h'
  · exact h

set_option maxRecDepth 20000 in
/-- The wrapped forger starts no more attempts than the online forger. -/
theorem startsFew_of : StartsFew := by
  intro H expandA N B hN pk
  refine Prog.Calls.map ?_
  have := Prog.Calls.serve (k := 1) (o' := Sum.elim (fun _ => false) Prep.Ask.isAttempt) (h := relay H expandA)
    (fun x kept => ?_) (hN pk) ([], 0)
  · rwa [one_mul] at this
  rcases x with y | x
  · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  cases x with
  | nonce d => exact Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => Prog.Calls.pure _ 0) (by simp)
  | attempt n msg =>
    simp only [relay]
    split
    · exact Prog.Calls.bind_le (Prog.Calls.call_one _) (fun r => by split <;> exact Prog.Calls.pure _ 0)
        (by simp [Ask.isAttempt])
    · exact Prog.Calls.pure _ _
  | reveal n w1 =>
    simp only [relay]
    split
    · exact calls_ite (Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => Prog.Calls.pure _ 0) (by simp))
        (Prog.Calls.sample_bind fun _ => Prog.Calls.pure _ _)
    · exact Prog.Calls.pure _ _

/-- **Unforgeability of the online game with false replies**, from unforgeability with ideal preprocessing and a uniform
view on a uniform sample. -/
theorem unforgeable_of (hu : UniformView) (h : GyreHelped.Unforgeable) : Online.Unforgeable := by
  intro H expandA N L B hN hL
  dsimp only
  have h1 := lies_of hu H expandA N B hN
  have h2 := h H expandA N L (toWrapped H expandA B) (startsFew_of H expandA N B hN) hL
  dsimp only at h1 h2
  rw [sum_add_distrib]
  linarith

end GyreHelped.Online
