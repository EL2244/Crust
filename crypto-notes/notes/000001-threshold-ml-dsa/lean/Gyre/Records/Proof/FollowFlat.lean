import Gyre.Records.Proof.FollowBase
import Gyre.Records.Proof.ServiceBase
/-! # The ideal game with the simulator, as one run on all tables -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Act Bounded luck rowsOf dealt program slice pointsOf node tape)
open Gyre.Keyed (Key Nil closed Digest Long spread start inlay)
open Gyre.Engine (liftHost aside_serve aside_map)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type}

theorem dist_aside_closed {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (c : Prog Empty Nil α)
    (f : α → Prog (Empty ⊕ Z) (Two Nil V) β) : dist (aside ν (closed c >>= f)) = (dist c).bind fun a => dist (aside ν (f a)) := by
  simp only [aside, serve_seq, closed_serve, bind_map_left, map_bind, dist_bind, closed_self]
theorem dist_aside_sample {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (l : PMF α)
    (f : α → Prog (Empty ⊕ Z) (Two Nil V) β) : dist (aside ν (sample l >>= f)) = l.bind fun a => dist (aside ν (f a)) := rfl
theorem sure {c : Prog Empty Nil Prop} {P : Prop} : ind (Env.closed.Pr c = 1 ∧ P) ≤ mean (dist c) fun b => ind (b ∧ P) := by
  by_cases h : Env.closed.Pr c = 1 ∧ P
  · have := h.1
    rw [pr_closed, ENNReal.toReal_eq_one_iff] at this
    simp only [h.2, and_true]; exact (ind_le_one _).trans this.ge
  · rw [ind_neg h]; exact zero_le
variable (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat) (ω : Coins p) (z : Seeds p.N π) (keys : ℕ → Party p → Key) (enc : Text p π → Bytes)
def body (𝒜 : Adversary p π) : Outer p π (Name p × Bytes × Sig) := do
  let r ← (𝒜 z.public).serve (respond z enc Γ H E keys) Full.start.shadow
  let b ← (name r.1.1).run r.2
  pure (b.1.getD r.1.1.bare, r.1.2)
theorem simulator_eq (𝒜 : Adversary p π) : simulator enc Γ H E 𝒜 = closed (seeds π) >>= fun z =>
    sample (unif (Fin p.procs → Party p → Key)) >>= fun keys =>
      aside (V' := Two In.Out In.Out) (fun a => Index.law (.inl a)) (body Γ H E z (nth keys) enc 𝒜) := by
  refine congrArg _ (funext fun z => congrArg _ (funext fun keys => congrArg (aside · _) ?_))
  funext a; cases a <;> rfl
theorem flat_run (𝒜 : Adversary p π) (φ) :
    mean (dist (aside Ask.law ((aside (V' := Two In.Out In.Out) (fun a => Index.law (.inl a)) (body Γ H E z keys enc 𝒜)).serve
      (Reshare.answer Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ())))) (fun y => φ (y.1, y.2.1)) =
    mean ((Env.random Index.law).law (rightRun Γ H E ω z keys enc 𝒜)) φ := by
  rw [← mean_map _ (fun y : _ × _ × Unit => (y.1, y.2.1)) φ]
  congr 1
  rw [aside_serve, ← dist_map, ← aside_map, ← aside_map, Env.law_random, aside, aside, serve_map, Functor.map_map]
  refine (flat Ask.law _ Index.law (fun _ => rfl) (fun _ => rfl) _ fun _ => none).trans (congrArg (lazy _ · _) ?_)
  rw [via_map, via_serve]
  refine (serve_abs (h' := low Γ H E ω) Prod.fst (fun x s => ?_) _ _).trans ?_
  · rcases x with mv | x
    · simp only [liftHost, via_via, via_call, low, moveOn]
    · simp only [liftHost, via_map, via_call, low, joint, Functor.map_map]
  · simp only [body, rightRun, right, serve_seq, serve_serve_pair, bind_map_left, serve_pure]; rfl
theorem flattens : Flattens Γ := fun p π enc H E 𝒜 NG N => by
  refine (pr_closed _).le.trans (le_trans ?_ (pr_closed (Reshare.play (Q := Empty) (R := Nil) Γ H E (fun _ _ _ _ _ _ v z => pure (v, z)) ()
    (simulator enc Γ H E 𝒜) >>= fun y => accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55
      (.of (y.1.1.key.1, E y.1.1.key.1) y.1.1.key.2) y.1.2.1 y.1.2.2 >>= fun b => pure (b ∧ (∃ i, (y.2.1.stored i y.1.1).isSome) ∧
      y.1.1.Fit ∧ y.2.1.Protects y.1.1.root ∧ ¬ y.2.1.Excused y.1.1.root y.1.2.1 ∧ y.2.1.born.length ≤ NG ∧ (y.2.1.first.map (·.2.2)).sum ≤ N))).ge)
  refine ENNReal.toReal_mono (mean_ne_top _ ind_le_one) ?_
  simp only [Reshare.play, simulator_eq, dist_bind, dist_sample, dist_pure, mean_bind, mean_pure, serve_seq, closed_serve,
    serve_sample, bind_map_left, dist_aside_closed, dist_aside_sample]
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun z _ => ?_
  rw [mean_comm (unif (Coins p))]
  refine mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_
  rw [← flat_run]
  exact mean_mono _ fun y _ => sure
theorem follows_of {Γ : Suite} (h₁ : Flattens Γ) (h₂ : Tracks Γ) : Follows Γ := fun p π enc H E 𝒜 NG N Q a ok => by
  refine le_trans ?_ (h₁ p π enc H E 𝒜 NG N)
  simp only [deepChance, pr_closed, dist_bind, dist_sample, dist_pure, mean_bind, mean_pure, Env.law_random]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) ?_
  have (x : Index p π) : Countable x.Out := by
    rcases x with (x | x) | x | x <;> first | infer_instance | (cases x <;> infer_instance)
  refine mean_mono _ fun z _ => mean_mono _ fun keys _ => mean_mono _ fun ω _ => ?_
  by_cases ap : z.Apart
  · simp only [ap, true_and]
    exact lazy_le_of_fixed _ _ _ _ _ fun g => h₂ p π enc H E 𝒜 NG N Q a ok z (nth keys) ω g ap
  · exact mean_le _ fun y _ => by rw [ind_neg fun h => ap h.1]; exact zero_le
end Gyre.Records
