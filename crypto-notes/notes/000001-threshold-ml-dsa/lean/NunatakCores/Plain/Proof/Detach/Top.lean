import NunatakCores.Plain.Proof.Detach.Laws
/-! # Each attempt in turn moves to copies of its items -/
noncomputable section
namespace NunatakCores.Plain
open Classical Finset Function Common Common.KeyOnly
open LowerBounds.Exact (law)
open scoped ENNReal
variable {p : Profile} (ω : Widths) (H : Bytes → Out) (expandA : Rho → Mat) (Q : ℕ) (A : Adversary p)

/-- A program with no calls. -/
abbrev Shut := Prog Empty fun _ => Unit
theorem law_draw {α : Type} (l : PMF α) (f : α → Shut Prop) : law (sample l >>= f) True = mean l fun a => law (f a) True := by
  simp only [Gyre.Online.law_bind, Gyre.Online.law_sample, ← mean_ind_true, mean_bind]
/-- The seed with its matrix. -/
def seeds : PMF (Rho × Mat) := (unif Rho).map fun rho => (rho, expandA rho)
theorem pr_matrix (f : Rho × Mat → Shut Prop) :
    (World.plain H expandA).Pr ((World.plain H expandA).matrix >>= f) = (mean (seeds expandA) fun a => law (f a) True).toReal := by
  rw [seeds, mean_map, ← law_draw]; rfl
theorem mean_law_ne_top {α : Type} (l : PMF α) (f : α → Shut Prop) : mean l (fun a => law (f a) True) ≠ ⊤ :=
  mean_ne_top _ fun _ => PMF.coe_le_one _ _

/-- The game in which attempts before `k` read copies. -/
def hybrid (k : ℕ) (a : Rho × Mat) : Shut Prop := do
  let s ← sample Stock.key
  play ω H expandA Q A (a, s) (mix ω a.2 k (trueEntry ω a.2)) fun _ => True
theorem mix_zero (M : Mat) : mix (p := p) ω M 0 (trueEntry ω M) = fun _ => trueEntry ω M := by
  funext j; simp [mix]
theorem mix_succ (M : Mat) (k : ℕ) : mix (p := p) ω M (k + 1) (trueEntry ω M) = mix ω M k (copyEntry ω M) := by
  funext j
  simp only [mix, Nat.lt_succ_iff_lt_or_eq, ite_self]
  by_cases h : j < k <;> by_cases h' : j = k <;> simp [h, h']
theorem law_play (entry : Mat → ℕ → Entry p) (a : Rho × Mat) :
    law (sample Stock.key >>= fun s => play ω H expandA Q A (a, s) (entry a.2) fun _ => True : Shut Prop) True = mean Stock.key fun s =>
      value ω Q (answer ω H (a, s) (entry a.2)) {} (A (Key.pub (a, s))) (wins H (Key.pub (a, s)).pk) :=
  (law_draw Stock.key _).trans (congrArg _ (funext fun s => (play_eq H expandA Q A (a, s) _ _).trans (by
    simp only [ind_pos trivial, mul_one])))
theorem law_hybrid (k : ℕ) (a : Rho × Mat) : law (hybrid ω H expandA Q A k a) True = mean Stock.key fun s =>
    value ω Q (answer ω H (a, s) (mix ω a.2 k (trueEntry ω a.2))) {} (A (Key.pub (a, s))) (wins H (Key.pub (a, s)).pk) :=
  law_play ω H expandA Q A (fun M => mix ω M k (trueEntry ω M)) a
/-- The solver, as a program with no calls. -/
def detachP (copies : Bool) (k : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) : Shut Prop := detach ω H expandA Q A copies k a b
theorem law_detach (copies : Bool) (k : ℕ) (a : Rho × Mat) (b : Vec 6 Fq) :
    law (detachP ω H expandA Q A copies k a b) True = mean Stock.key fun s => value ω Q (answer ω H (a, s)
      (mix ω a.2 k (probeEntry a.2 copies b))) {} (A (Key.pub (a, s))) (onLost k (wins H (Key.pub (a, s)).pk)) :=
  (law_draw Stock.key fun s => play ω H expandA Q A (a, s) (mix ω a.2 k (probeEntry a.2 copies b)) (·.Lost k)).trans
    (congrArg _ (funext fun s => play_eq H expandA Q A (a, s) _ _))
theorem law_uniform (hu : Probes) (hs : StepBlind) (k : ℕ) (a : Rho × Mat) :
    law (sample (unif _) >>= detachP ω H expandA Q A false k a) True = law (sample (unif _) >>= detachP ω H expandA Q A true k a) True := by
  simp only [law_draw, law_detach]
  rw [mean_comm, mean_comm (unif _)]
  refine congrArg _ (funext fun s => ?_)
  rw [value_uniform H (a, s) false _ hu (wins_le_one H _), value_uniform H (a, s) true _ hu (wins_le_one H _)]
  exact hs p ω Q k H (a, s) _ _ _ (wins_le_one H _)
theorem detachedClaim (hu : Probes) (hs : StepBlind) : Detached := fun _ ω H expandA Q A k a =>
  congrArg ENNReal.toReal (law_uniform ω H expandA Q A hu hs k a)

theorem hybrid_hop (hb : Behind) (hu : Probes) (hr : StepRedraw) (hs : StepBlind) (k : ℕ) : let W := World.plain H expandA
    W.Pr (W.matrix >>= hybrid ω H expandA Q A k) - W.Pr (W.matrix >>= hybrid ω H expandA Q A (k + 1)) ≤
      W.mlwe ω.mask (detach ω H expandA Q A false k) - W.mlwe ω.mask (detach ω H expandA Q A true k) := by
  intro W
  have e (c : Bool) : W.mlwe ω.mask (detach ω H expandA Q A c k) =
      (mean (seeds expandA) fun a => law (sample ω.mask >>= fun e => detachP ω H expandA Q A c k a (image a.2 e)) True).toReal -
        (mean (seeds expandA) fun a => law (sample (unif _) >>= detachP ω H expandA Q A c k a) True).toReal := by
    rw [← pr_matrix H, ← pr_matrix H]; rfl
  rw [e, e, pr_matrix, pr_matrix]
  simp only [law_uniform ω H expandA Q A hu hs]
  rw [sub_sub_sub_cancel_right, sub_le_sub_iff, ← ENNReal.toReal_add (mean_law_ne_top _ _) (mean_law_ne_top _ _),
    ← ENNReal.toReal_add (mean_law_ne_top _ _) (mean_law_ne_top _ _), add_comm (mean _ fun a => law (sample ω.mask >>= _) True)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨mean_law_ne_top _ _, mean_law_ne_top _ _⟩) ?_
  simp only [law_hybrid, law_draw, law_detach, mix_succ, ← mean_add]
  refine mean_mono _ fun a _ => ?_
  rw [mean_comm ω.mask, mean_comm ω.mask, ← mean_add, ← mean_add]
  exact mean_mono _ fun s _ => value_hop H (a, s) _ hb hu hr (wins_le_one H _)

theorem hybrid_last : let W := World.plain H expandA
    W.Pr (W.matrix >>= hybrid ω H expandA Q A Q) ≤ W.Pr (detached ω H expandA Q A) := by
  intro W
  rw [pr_matrix, show detached ω H expandA Q A = W.matrix >>= fun a => (sample Stock.key >>= fun s =>
    play ω H expandA Q A (a, s) (fun _ => copyEntry ω a.2) fun _ => True : Shut Prop) from rfl, pr_matrix]
  refine ENNReal.toReal_mono (mean_law_ne_top _ _) (mean_mono _ fun a _ => ?_)
  rw [law_hybrid, law_play ω H expandA Q A (fun M _ => copyEntry ω M)]
  refine mean_mono _ fun s _ => value_le' (Rel := fun _ V V' => V = V') ?_ rfl _ (wins_le_one H _)
  rintro x t V _ - h rfl
  have : answer ω H (a, s) (mix ω a.2 Q (trueEntry ω a.2)) x t V = answer ω H (a, s) (fun _ => copyEntry ω a.2) x t V := by
    cases x with
    | enter a π => simp only [direct_enter, mix, if_pos h.2.1]
    | _ => rfl
  exact (Coupled.of_eq this).mono (by rintro r _ rfl; exact ⟨rfl, rfl⟩) le_rfl le_rfl

theorem detachPhase (hb : Behind) (hu : Probes) (hr : StepRedraw) (hs : StepBlind) : DetachPhase := fun p ω H expandA Q A => by
  intro W
  have h0 : game ω H expandA Q A = W.matrix >>= hybrid ω H expandA Q A 0 := by unfold hybrid; simp only [mix_zero]; rfl
  have h1 := sum_le_sum fun k (_ : k ∈ range Q) => hybrid_hop ω H expandA Q A hb hu hr hs k
  rw [sum_range_sub' fun k => W.Pr (W.matrix >>= hybrid ω H expandA Q A k)] at h1
  have h2 := hybrid_last ω H expandA Q A
  rw [h0]; dsimp only at h2; linarith
end NunatakCores.Plain
