import Graupel.Keygen.Quantum.Proof.Ideal.Forms
import Graupel.Keygen.Joins.Proof.Engine.Forms
import Graupel.Keygen.Joins.Proof.Engine.Items
/-! # Before any later game: false forms cancel under the weights of the last coin with small chance, for every program -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs.Every
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order Late Unread
open Checks (P')
open Quantum.Ideal (gaps fill)
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α} {lift : Party → RQ}

def FormCheck : Prop := ∀ T N C loads (D α : Type) (F : After D α) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseForm N C (real κ f) ω R r.2)) ≤ .ofReal (1 / P' ^ 3 + 1 / 2 ^ 230)
variable (L : Lead) (ω : Fin 4 → Coin) (R : Others)
theorem forms_opened (H : Orders) (fit : Fit T N C) {β : Type} (p : Prog _ _ β) (u : Stage F × Answers)
    (hu : Good T N C loads (L.whole ω R) u) (op : Sent N C 29 u.1.2.1) {a} (held : u.2 (.inr (.forms (ω 3))) = some a) :
    mean (lawWith (served T N C loads F (L.whole ω R) lift) p u)
      (fun r => ind (FalseForm N C L ω R (r.2.1.2.1.holding N C r.2.1.1 (L.whole ω R)))) ≤
      ind (gaps.bad (gap L ω R (u.1.2.1.at N C 29)) a) := by
  refine mean_le _ fun r hr => ind_mono fun e => ?_
  obtain ⟨good, later⟩ := later_run H fit p hu r hr
  obtain ⟨stored, coin, row, false⟩ := e
  have S := settled H fit good stored
  obtain ⟨k₁, k₂, k₃, -, k₄, k₅, -⟩ := S.kept 29 (by omega)
  have view : gap L ω R (u.1.2.1.at N C 29) = gap L ω R (r.2.1.2.1.at N C 31) := (later.fixed fit hu op).2 ▸
    Forms.gap_congr L ω R (k₁ (by omega)).1 (k₂ (by omega)) (k₃ (by omega)).2 (k₄ (by omega)).2 (k₅ le_rfl)
  have factors : (r.2.1.2.1.at N C 31).factors = a := by
    have := S.answers.2.2.2.2.2
    rw [show (r.2.1.2.1.at N C 31).coin = ω from coin, later.2.2 _ a held] at this
    exact (Option.some.inj this).symm
  rw [view, ← factors]
  exact ⟨row, false⟩
theorem forms_run (H : Orders) (fit : Fit T N C) (A : Adversary T N C loads F) {t : Answers} {g : Coin → Form → Moulin.F}
    (held : ∀ c, t (.inr (.forms c)) = some (g c)) {β : ℝ≥0∞} (hβ : ∀ y, mean (unif Coin) (fun c => ind (gaps.bad y (g c))) ≤ β) :
    (mean (unif Coin) fun c => mean (lawWith (served T N C loads F (L.whole (update ω 3 c) R) lift) (A ())
      ((none, L.start N C R, firstRest F), t)) fun r =>
        ind (FalseForm N C L (update ω 3 c) R (r.2.1.2.1.holding N C r.2.1.1 (L.whole (update ω 3 c) R)))) ≤ β := by
  refine late_seen (h := fun c => served T N C loads F (L.whole (update ω 3 c) R) lift) (o := fun _ => false)
    (Inv := fun c u => Good T N C loads (L.whole (update ω 3 c) R) u ∧ Grows t u.2) (Op := fun u => Sent N C 29 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun _ _ => β)
    (Ψ := fun c _ y => ind (gaps.bad (gap L ω R (y.1.2.at N C 29)) (g c)))
    (fun c x u hu r hr => ⟨good_step H fit x u hu.1 r hr, hu.2.trans (later_step x u hu.1 r hr).2.2⟩)
    (fun x u hu shut c c' => served_seen x u (forms_agree L ω R (hu c).1 shut)) (fun _ _ _ _ _ _ => (mean_const ..).le)
    (fun _ _ _ => hβ _) ?_ ?_ (Prog.Calls.none (A ()) 0).law (fun c => ⟨good_start H fit L R _, .refl _⟩) (not_sent_start fit L R 29)
  · intro c p _ u _ hu op
    exact forms_opened L _ R H fit p u hu.1 op (by rw [update_self]; exact hu.2 _ _ (held c))
  · intro a _ u hu op
    refine mean_le _ fun c _ => (ind_neg fun e => op ?_).le.trans zero_le
    exact sent_of_settled (settled H fit (hu c).1 e.1) (by omega) (by omega)
theorem formCheck (H : Orders) : FormCheck := fun T N C loads D α F A fit => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => ?_
  rw [Moulin.Streams.mean_update 3, mean_comm, ENNReal.ofReal_add (by positivity) (by positivity), ← Mac.inv_card]
  refine mean_le _ fun ω _ => ?_
  rw [mean_comm]
  refine mean_le _ fun R _ => ?_
  simp only [fun c => mean_outcome (lift := 0) A (fun _ => none) (real κ f) (update ω 3 c) R
    fun s => ind (FalseForm N C (real κ f) (update ω 3 c) R s)]
  obtain ⟨β, most, small⟩ := gaps.best
  obtain ⟨W, full, -, draw⟩ := fill (V := Two Oracle.Ans Stream.Ans) (e := fun c : Coin => .inr (.forms c))
    (fun _ _ e => Stream.forms.inj (Sum.inr.inj e)) (fun _ a => a) (fun _ => none) fun _ => rfl
  refine (draw (fun t => mean (unif Coin) fun c => mean (lawWith (served T N C loads F ((real κ f).whole (update ω 3 c) R) 0) (A ())
    ((none, (real κ f).start N C R, firstRest F), t)) fun r => ind (FalseForm N C (real κ f) (update ω 3 c) R
      (r.2.1.2.1.holding N C r.2.1.1 ((real κ f).whole (update ω 3 c) R)))) fun t c h => ?_).trans_le
    ((mean_mono _ fun g _ => forms_run _ ω R H fit A (full g) (most g)).trans small)
  refine (mean_congr _ fun c' _ => served_early (A ()) (_, t) h fun s => ind (FalseForm N C (real κ f) (update ω 3 c') R
    (s.2.1.holding N C s.1 ((real κ f).whole (update ω 3 c') R)))).trans (mean_comm ..)
end Graupel.Keygen.Whole.Joins.Runs.Every
