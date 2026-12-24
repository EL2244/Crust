import Pingo.Game.Inner.Stages
import Common.Tools.OracleTable

/-! # Pingo: a normal form for the stages

A stage as one host with a state (`hostAt`), for a fixed key and fixed parts. A hop is proved in the form `StepAt`, and `Step.of_at`
averages it over the matrix and the deal. -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function Real
open Common Common.Threshold Coin Relation
open scoped ENNReal
variable {Γ : Family}

/-- The table of FIPS 204's hash. -/
abbrev Fips := Tab fun _ : Bytes => Out
/-- The ledger, the flag for a foul, the state of the stage, and the table. -/
abbrev Whole (Γ : Family) := (Ledger Γ × Prop × St Γ) × Fips
abbrev Reply (Γ : Family) := Two (fun _ : Bytes => Out) (Inner.Ans (Γ := Γ))
abbrev Parts (Γ : Family) := Party Γ → Finset (Party Γ) → Part
section
variable (n : ℕ) (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ)
def hostAt : (x : Bytes ⊕ Inner Γ) → Whole Γ → PMF (Reply Γ x × Whole Γ) :=
  under (ro fun _ => unif Out) (guarded C call (fun s => (s.tapes, s.pick)) (stage C key part n))
/-- The first state. -/
def first (T : Tapes Γ) (E : Fair Γ) (H : Hid Γ) : Whole Γ := (([], False, { tapes := T, fair := E, hid := H }), fun _ => none)
/-- The chance of a win from the result and the last state. It reads the table, the messages and the two flags. -/
def verdict (r : (Bytes × Sig) × Whole Γ) : ℝ≥0∞ :=
  mean (lawWith (ro fun _ => unif Out) (accepts call 55 key.pk r.1.1 r.1.2) r.2.2) fun v =>
    ind ((v.1 ∧ r.1.1 ∉ r.2.1.2.2.msgs ∨ r.2.1.2.2.bad) ∧ (6 ≤ n → Smooths key.1.2) ∧ ¬ r.2.1.2.2.lost)
def runAt (D : Outer Γ (Bytes × Sig)) : ℝ≥0∞ :=
  mean (unif (Tapes Γ)) fun T => mean (unif (Fair Γ)) fun E => mean (unif (Hid Γ)) fun H =>
    mean (lawWith (hostAt n C key part) D (first T E H)) (verdict n key)
theorem verdict_le (r) : verdict (Γ := Γ) n key r ≤ 1 := mean_le_one _ fun _ => ind_le_one _
theorem runAt_le (D) : runAt n C key part D ≤ 1 :=
  mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ (verdict_le n key)
end

theorem pr_eq (p : Common.P Prop) : Pr p = (mean (lawWith (ro fun _ => unif Out) p fun _ => none) fun r => ind r.1).toReal := by
  rw [Common.Pr, law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]; rfl
theorem winsAt_eq (n : ℕ) (C : Finset (Party Γ)) (h : Handed Γ) (D : h.Open → KeyOnly.Public → Outer Γ (Bytes × Sig)) :
    winsAt n C h D = (mean (unif (Rho × Mat)) fun a => mean Γ.deal fun d =>
      runAt n C (a, image a.2 d.1) d.2.2 (D (h.seen d.2) (a, image a.2 d.1))).toReal := by
  rw [winsAt, pr_eq]
  simp only [playAt, bind_assoc, mean_lawWith_sample_seq, pure_bind]
  simp only [mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_pure]
  rfl

/-- What the hops read of the family, the corrupt set and the parts. -/
structure Facts (Γ : Family) (C : Finset (Party Γ)) (part : Parts Γ) : Prop where
  row : Lasting.OnLine Γ.row
  few : #C ≤ Γ.row.f
  draws : Γ.Drawn
  twists : Γ.tw.Fit
  passes : ∀ A : Team Γ, ∀ i ∈ A.1, (part i A.1).Passes Γ.row
theorem facts {C h deal} (p : Γ.SoundOn C h deal) {d} (hd : d ∈ Γ.deal.support) : Facts Γ C d.2.2 :=
  ⟨p.row, p.few, p.draws, p.twists, (p.fits d hd).passes⟩
/-- A hop for a fixed key and fixed parts. -/
def StepAt (n : ℕ) (ε : Budget → ℕ → ℝ) : Prop := ∀ (Γ : Family) (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Parts Γ)
  (D : Outer Γ (Bytes × Sig)) (N : Budget) (g : ℕ), Facts Γ C part → Counts D g (N.n * Γ.row.active) N.s N.r N.a →
  runAt n C key part D ≤ runAt (n + 1) C key part D + .ofReal (ε N g)
theorem Step.of_at {n ε} (e : ∀ N g, 0 ≤ ε N g) (s : StepAt n ε) : Step n ε := fun Γ C h deal D N g p c => by
  show winsAt n C h D ≤ winsAt (n + 1) C h D + ε N g
  rw [winsAt_eq, winsAt_eq, ← ENNReal.toReal_ofReal (e N g)]
  refine toReal_le_add (ne_top_of_le_ne_top ENNReal.one_ne_top
    (mean_le_one _ fun _ => mean_le_one _ fun _ => runAt_le ..)) ENNReal.ofReal_ne_top ?_
  rw [← mean_add_const]
  refine mean_mono _ fun a _ => ?_
  rw [← mean_add_const]
  exact mean_mono _ fun d hd => s Γ C _ _ _ N g (facts p hd) (c _ _)
end Pingo.Game
