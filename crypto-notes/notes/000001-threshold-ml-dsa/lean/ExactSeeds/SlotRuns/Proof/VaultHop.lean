import ExactSeeds.SlotRuns.Proof.Plan
import ExactSeeds.SlotRuns.Proof.VaultHost
import ExactSeeds.SlotRuns.Proof.VaultFront
/-! From true values at masked places to the single draw of the simulator. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal

/-- The host of programs with no calls. -/
def idle (_ : Empty) (_ : Unit) : PMF (Unit × Unit) := .pure ((), ())
theorem closed_mean {α : Type} (p : Prog Empty (fun _ => Unit) α) (F : α → ℝ≥0∞) :
    mean (Env.closed.law p) F = mean (lawWith idle p ()) fun r => F r.1 := (Env.mean_law _ p F).trans (mean_pure _ _)
theorem closed_law {α : Type} (p : Prog Empty (fun _ => Unit) α) : LowerBounds.Exact.law p = (lawWith idle p ()).map Prod.fst :=
  PMF.pure_bind _ _

namespace Setup
variable (X : Setup)
/-- The ideal engine and the oracle as a program that calls the host of masks. -/
def lower : (y : X.Right) → X.St × X.Tb → Prog (Show X.G) (fun _ => X.G.Msg) (Right.Ans X y × X.St × X.Tb)
  | .inl (.inl y), s => (fun r => (r.1, r.2, s.2)) <$> sample (X.engine y s.1)
  | .inl (.inr y), s => (·, s) <$> call (R := fun _ => X.G.Msg) (X.showing y s.1)
  | .inr z, s => (fun r => (r.1, s.1, r.2)) <$> sample (ro X.G.uniform z s.2)

theorem lower_mean (vault : Show X.G → VaultLog X.G → PMF (X.G.Msg × VaultLog X.G)) {α : Type} (p : Prog X.Right (Right.Ans X) α)
    (st : X.St) (T : X.Tb) (W : VaultLog X.G) (φ : α × (X.St × VaultLog X.G) × X.Tb → ℝ≥0∞) :
    mean (lawWith (beside (X.inner vault) (ro X.G.uniform)) p ((st, W), T)) φ =
      mean (lawWith vault (p.serve X.lower (st, T)) W) fun r => φ (r.1.1, (r.1.2.1, r.2), r.1.2.2) := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under vault X.lower) (fun s => ((s.1.1, s.2), s.1.2)) (fun y s => ?_) p ((st, T), W),
    mean_map]
  rcases y with (y | y) | z <;>
    simp only [under, lower, beside, inner, lawWith_map, lawWith_sample, lawWith_call, PMF.map_comp] <;> rfl

/-- The calls of the simulator. -/
abbrev Outer := (Empty ⊕ Protocol.Ask X.Γ.N X.ρ) ⊕ X.G.Hash
abbrev Outer.Ans : X.Outer → Type := Two (Two (fun _ => Unit) fun _ => Protocol.Answer X.ρ) Hash.Ans
/-- The ideal engine with the oracle kept aside. -/
def outer : (y : X.Outer) → X.Tb × X.St × Unit → PMF (Outer.Ans X y × X.Tb × X.St × Unit) :=
  under (under idle (Protocol.host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (fun y => call y) (fun y => pure (X.H y))
    X.pk (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s))) (keeps X.G.uniform)
/-- A program of the second middle game with uniform values, and a program of the simulator, run alike. -/
abbrev Alongside {α : Type} (p : Prog X.Right (Right.Ans X) α) (p' : Prog X.Outer (Outer.Ans X) α) : Prop :=
  Mirrors (beside (X.inner vaultIdeal) (ro X.G.uniform)) X.outer (fun s => (s.2, s.1.1, ())) p p'
/-- The ask of the simulator to the ideal engine. -/
def outAsk (y : Protocol.Ask X.Γ.N X.ρ) : Prog X.Outer (Outer.Ans X) (Protocol.Answer X.ρ) := call (R := Outer.Ans X) (.inl (.inr y))

theorem along_ask (y) : X.Alongside (X.asks y) (X.outAsk y) := fun s => by
  simp only [asks, outAsk, lawWith_call, outer, under, keeps, beside, inner, engine, lawWith_map, PMF.map_comp, closed_law]
  rfl
theorem along_hash (z : X.G.Hash) : X.Alongside (call (R := Right.Ans X) (.inr z)) (call (R := Outer.Ans X) (.inr z)) := fun s => by
  simp only [lawWith_call, outer, beside, PMF.map_comp]
  rw [under, keeps]
  rcases e : s.2 z with _ | v
  · simp only [ro_none _ e, e, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
  · simp only [ro_some _ e, e, lawWith_pure, PMF.pure_map]; rfl
/-- Uniform values at some places and further uniform values at the others make one uniform message. -/
theorem along_mix (y : X.Reveal) (D : ∀ a z, Decidable (y.S a z)) : X.Alongside (call (R := Right.Ans X) (.inl (.inr y)) >>= fun o : X.G.Msg =>
    (fun d a z => if y.S a z then o a z else d a z) <$> sample (unif X.G.Msg)) (sample (unif X.G.Msg)) := fun s => ext_mean fun g => by
  simp only [mean_map, mean_lawWith_call_seq, mean_lawWith_map, mean_lawWith_sample, beside, inner, vaultIdeal]
  refine Eq.trans ?_ (mean_swap (fun p : X.G.Msg × X.G.Msg => (fun a z => if y.S a z then p.2 a z else p.1 a z,
    fun a z => if y.S a z then p.1 a z else p.2 a z)) (fun p => Prod.ext
      (funext fun a => funext fun z => by by_cases k : y.S a z <;> simp only [k, if_true, if_false])
      (funext fun a => funext fun z => by by_cases k : y.S a z <;> simp only [k, if_true, if_false])) _).symm
  refine mean_congr _ fun u _ => mean_congr _ fun d _ => congrArg g (Prod.ext (funext fun a => funext fun z => ?_) rfl)
  by_cases k : y.S a z <;> simp only [showing, k, if_true, if_false]
theorem along_shows (x u j last a) : X.Alongside (shows X.C X.t x u X.asks j last a) (shows X.C X.t x u X.outAsk j last a) := by
  simp only [shows]
  split
  · exact .cases (X.along_ask _) (.ret _)
  · exact .cases (X.along_ask _) (.ret _)
  · exact .cases (X.along_ask _) (.ret _)
  · exact .ret _
theorem along_sides : Mirrors.Sides (beside (X.inner vaultIdeal) (ro X.G.uniform)) X.outer (fun s => (s.2, s.1.1, ())) X.revealer
    (simulator X.C X.A X.t X.outAsk) where
  rules y _ := .maps _ (X.along_ask y)
  macs _ _ _ _ := .seq (.draw _) fun _ => .ret _
  admits _ _ _ _ _ := .ret _
  passes _ _ _ _ _ := .ret _
  sends m j u last x := by
    refine .seq (.all _ fun a => X.along_shows x u j last a) fun shown => ?_
    have := (X.along_mix ⟨m, u, fun a y => x.Ends X.C X.t u j a y ∧ X.Masked y⟩ fun _ _ => instDecidableAnd).seq fun d =>
      Mirrors.seq (.draw (unif X.G.Msg)) fun d' => .seq (.draw (unif (X.G.H → X.G.Ver))) fun d'' =>
        .seq (.draw (unif X.G.Packet)) fun d₃ => .ret (forms X.C X.A X.t m x u j (fun a => truth (shown a) (d a)) d' d'' d₃)
    rw [bind_assoc] at this
    exact this

/-- The order of acts over the simulator. -/
def outFront := front (Q₀ := Empty) (R₀ := fun _ => Unit) (fun y => call (R := Outer.Ans X) (.inl (.inl y)))
  (fun z => call (R := Outer.Ans X) (.inr z)) (fun y => pure (X.H y)) X.pk (simulator X.C X.A X.t X.outAsk)

theorem hop_run {α : Type} (B : X.Caller α) (F : Ends α → ℝ≥0∞) :
    mean (unif X.G.Streams) (fun μ => mean (lawWith (X.shown μ) B X.rightStart) fun r =>
      ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given)) ≤
    mean (lawWith X.outer (B.serve X.outFront (Mem.start _ _, Log.start _)) (fun _ => none, .start (Held.empty _), ())) fun r =>
      F (r.1.1, r.2.2.1.signed, r.2.2.1.given) := by
  let P := (B.serve X.rightFront (Mem.start _ _, Log.start _)).serve X.lower (.start (Held.empty _), fun _ => none)
  have a (μ) (φ : α × X.RightSt → ℝ≥0∞) : mean (lawWith (X.shown μ) B X.rightStart) φ =
      mean (lawWith (vaultReal μ) P .start) fun r => φ (r.1.1.1, r.1.1.2, (r.1.2.1, r.2), r.1.2.2) :=
    (mean_lawWith_serve _ _ B _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans (X.lower_mean _ _ _ _ _ _)
  simp only [a]
  refine (vault_le _ X.G _ P fun r => F (r.1.1, r.2.1.signed, r.2.1.given)).trans (le_of_eq ?_)
  refine (X.lower_mean vaultIdeal (B.serve X.rightFront (Mem.start _ _, Log.start _)) _ _ _
    fun r => F (r.1.1, r.2.1.1.signed, r.2.1.1.given)).symm.trans ?_
  have b := Mirrors.served (k := X.rightFront) (k' := X.outFront) (fun x t => Mirrors.front X.along_sides (·.elim) X.along_hash X.H X.pk x t)
    B (Mem.start _ _, Log.start _) ((.start (Held.empty _), .start), fun _ => none)
  rw [← b, mean_map]

theorem outer_mean {α τ : Type} (P : Prog X.Outer (Outer.Ans X) (α × τ)) (st : X.St) (F : Ends α → ℝ≥0∞) :
    mean (Env.closed.law ((fun y => (y.1, y.2.signed, y.2.given)) <$> (aside X.G.uniform (Prod.fst <$> P)).serve
      (Protocol.host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (fun y => call y) (fun y => pure (X.H y)) X.pk
        (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s)) st)) F =
      mean (lawWith X.outer P (fun _ => none, st, ())) fun r => F (r.1.1, r.2.2.1.signed, r.2.2.1.given) := by
  rw [closed_mean, mean_lawWith_map, mean_lawWith_serve, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map]
  rfl
end Setup

theorem vault_hop : HopVault := fun X _ _ B F => (X.hop_run B F).trans (X.outer_mean _ _ F).ge
end ExactSeeds.SlotRuns.Proof
