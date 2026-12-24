import Gyre.Online.Proof.Plan
import Common.Tools.Calls
import Common.Tools.Ring
import Common.Ladder.Proof.Convolve
/-! # The reduction asks once for each attempt, and the widened sample is that of the masks -/
noncomputable section
namespace Gyre.Online
open Classical Common.Regularity
open Finset hiding image
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

section Calls
variable {Q : Type} {R : Q → Type} {o : Q → Bool} {hash : Bytes → Prog Q R Out}

theorem calls_challenge (hh : ∀ x, (hash x).Calls o 0) (mu : Bytes) (w1) : (challengeOf hash mu w1).Calls o 0 :=
  Prog.Calls.challengeOf (k := 0) hh mu w1
theorem calls_failing (hh : ∀ x, (hash x).Calls o 0) (t mu n) : (failing hash t mu n).Calls o 0 := by
  refine Prog.Calls.map ?_
  have := Prog.Calls.firstSome (o := o) (a := 0) (p := do
    let v ← sample (unif View)
    let (_, c) ← challengeOf hash mu v.1
    pure (if Passes t c v then none else some v))
    (Prog.Calls.sample_bind fun v => Prog.Calls.bind (b := 0) (calls_challenge hh mu v.1) fun _ => trivial) n
  simpa using this
theorem calls_fit (hh : ∀ x, (hash x).Calls o 0) (A t σ) : (fit hash A t σ).Calls o 0 :=
  Prog.Calls.bind (b := 0) (hh _) fun _ => Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.sample_bind fun _ => trivial
theorem calls_simulate (hh : ∀ x, (hash x).Calls o 0) (t mu) : (LowerBounds.Exact.simulate hash t mu).Calls o 0 :=
  Prog.Calls.sample_bind fun _ => Prog.Calls.sample_bind fun _ =>
    Prog.Calls.bind (b := 0) (calls_challenge hh mu _) fun _ => trivial
theorem calls_failures (hh : ∀ x, (hash x).Calls o 0) (t mu n) : (failures hash t mu n).Calls o 0 := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact Prog.Calls.bind (b := 0) (calls_simulate hh t mu) fun _ => Prog.Calls.ite trivial (Prog.Calls.map ih)
theorem calls_asks (hh : ∀ x, (hash x).Calls o 0) (L t mu) : (asks hash L t mu).Calls o 0 := by
  refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => Prog.Calls.sample_bind fun _ => trivial
  have := Prog.Calls.firstSome (o := o) (a := 0) (p := do failures hash t mu (← sample (unif (Fin (L - 1 + 1)))))
    (Prog.Calls.sample_bind fun i => calls_failures hh t mu i) (208 * L)
  simpa using this
theorem calls_simulated (hh : ∀ x, (hash x).Calls o 0) (L A t) {signer : Prog Q R (Option Sig)} (hs : signer.Calls o 1)
    (mu) : (simulated hash L A t signer mu).Calls o 1 := by
  refine Prog.Calls.bind (a := 0) (b := 1) (calls_asks hh L t mu) fun b => ?_
  have rest (σ : Option Sig) : Prog.Calls o (do
      let shown ← σ.elim (pure none) (fit hash A t)
      pure (← shown.elim ((·, none) <$> failing hash t mu 128) pure, σ) : Prog Q R (Shown × Option Sig)) 0 := by
    refine Prog.Calls.bind (a := 0) (b := 0) ?_ fun shown => Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => trivial
    · cases σ with
      | none => trivial
      | some σ => exact calls_fit hh A t σ
    · cases shown with
      | none => exact Prog.Calls.map (calls_failing hh t mu 128)
      | some x => trivial
  split_ifs
  · exact Prog.Calls.bind (a := 1) (b := 0) hs rest
  · exact (rest none).mono (Nat.zero_le 1)
end Calls

theorem asksOnce : Asks := by
  intro W L N B hB pk
  have hh (x : Bytes) : (LowerBounds.Exact.up W (W.hash x)).Calls Sum.isRight 0 := by
    exact Prog.Calls.via (Q' := W.Q ⊕ Bytes) (o := fun _ => false) (k := 0) (m := 0)
      (fun y => Prog.Calls.call_zero rfl _) (Prog.Calls.none (W.hash x) 0)
  have := Prog.Calls.via (o := Sum.isRight) (o' := Sum.isRight) (k := 1) (m := N) (g := fun
    | .inl y => call (R := Two W.R fun _ => Option Sig) (Sum.inl y)
    | .inr (_, m) => do
      Prod.fst <$> simulated (fun x => LowerBounds.Exact.up W (W.hash x)) L pk.1.2 pk.2
        (call (R := Two W.R fun _ => Option Sig) (Sum.inr m))
        (← digest (fun x => LowerBounds.Exact.up W (W.hash x)) (.of pk.1 pk.2) m)) (by
      rintro (y | ⟨d, m⟩)
      · exact Prog.Calls.call_zero rfl _
      · exact Prog.Calls.bind (a := 0) (b := 1) (Prog.Calls.digest (k := 0) hh _ m) fun mu =>
          Prog.Calls.map (calls_simulated hh L _ _ (Prog.Calls.call_one _) mu)) (hB pk)
  rw [one_mul] at this
  exact this

/-! ## Widening -/
theorem interval_neg (lo : ℤ) (w : ℕ) : (interval lo w).map (fun x => -x) = interval (-lo - w) w := by
  unfold interval
  simp only [Ladder.pmf_map]
  conv_rhs => rw [← unif_map_equiv (Fin.revPerm (n := w + 1))]
  simp only [PMF.map_comp]
  congr 1; funext v
  have := v.2
  simp only [Function.comp, Fin.revPerm_apply, Fin.val_rev]
  omega

theorem widening_eq : widening = indep₂ (fun _ => (fun x => 9 * x + -288 + 4) <$> interval 0 63)
    fun _ => (fun x => 9 * x + -8 + 4) <$> interval 0 1 := by
  unfold widening
  simp only [Ladder.indep₂_eq, Ladder.pmf_map, Ladder.each_map, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure,
    PMF.bind_map, PMF.map_comp]
  congr 1; funext u
  refine (PMF.bind_pure_comp _ _).trans ?_
  congr 1; funext u'
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_) <;> simp <;> ring

theorem masks_flip : masks.map (fun m : Pair => (m.1, -m.2)) = conv Stock.key widening := by
  rw [widening_eq, Ladder.key_eq, ← Ladder.indep₂_conv]
  simp only [← Ladder.interval_nine]
  have e := Ladder.each_map (6 * 256) (fun _ => interval (-9) 17) fun _ x => -x
  simp only [interval_neg] at e
  unfold masks
  simp only [Ladder.indep₂_eq, Ladder.boxInt_eq, Ladder.pmf_bind, Ladder.pmf_pure, PMF.map_bind, PMF.pure_map]
  congr 1; funext u
  rw [show (-8 : ℤ) = - -9 - (17 : ℕ) by norm_num, e, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

theorem widens : Widens := by
  intro A
  have : masks.map (maskSample A) = (masks.map fun m : Pair => (m.1, -m.2)).map (image A) := by
    rw [PMF.map_comp]; rfl
  rw [this, masks_flip, Ladder.conv_eq, PMF.map_bind]
  refine congrArg _ (funext fun s' => ?_)
  rw [PMF.map_comp]
  exact congrArg (PMF.map · widening) (funext fun e => (image_add A s' e).symm)
end Gyre.Online
