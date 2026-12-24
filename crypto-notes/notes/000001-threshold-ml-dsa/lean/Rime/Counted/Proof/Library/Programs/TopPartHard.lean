import Rime.Counted.Proof.Library.IntPad
import Rime.Counted.Proof.Library.Programs.Spec
import Rime.Counted.Proof.Library.ShapeRecMore
import Rime.Counted.Proof.Library.SoundTerm
open Cost
noncomputable section
set_option linter.unusedVariables false
namespace Rime.Counted.Library.Programs.Part
open Classical Shared.Games Shared.GamesRime Rime.Counted.Library.Named Cost.Val Common Quantum
open Cost.Data (code)
open Common (Nothing)
open scoped ENNReal
variable {Q α β : Type} {R : Q → Type}

theorem inj_forged : Inj Lending.Forged := inferInstance

theorem close_draw [∀ x, Data (R x)] {ρ : ℕ} {ε : ℝ≥0∞} (l : PMF α) {f f' : α → Prog Q R β} (h : ∀ a, Close ρ ε (f a) (f' a)) :
    Close ρ ε (sample l >>= f) (sample l >>= f') := fun σ g s hρ φ hφ => by
  change avg (l.bind _) _ ≤ avg (l.bind _) _ + _
  rw [avg_bind', avg_bind', ← avg_add]
  exact avg_mono _ fun a _ => h a σ g s hρ φ hφ
theorem fixed_law (p : Prog Empty Nothing α) :
    fixed (fun _ => ()) p = (lawWith (fun x (_ : Unit) => (x.elim : PMF (Nothing x × Unit))) p ()).map Prod.fst := by
  induction p with
  | ret a => simp [fixed, lawWith, PMF.pure_map]
  | draw l k ih => simp only [fixed, lawWith, PMF.map_bind, ih]
  | ask x k ih => exact x.elim
theorem odds_near {ρ : ℕ} {ε : ℝ≥0∞} {e : ℝ} {p p' : Prog Empty Nothing Bool} (h : Close ρ ε p p') (he : ε ≤ .ofReal e) (h0 : 0 ≤ e) :
    odds p ≤ odds p' + e := by
  have eq (q : Prog Empty Nothing Bool) : fixed (fun _ => ()) q true =
      avg (lawWith (fun x (_ : Unit) => (x.elim : PMF (Nothing x × Unit))) q ()) fun r => if r.1 = true then 1 else 0 := by
    rw [fixed_law, PMF.map_apply, avg]
    exact tsum_congr fun r => by by_cases h : r.1 = true <;> simp [h, eq_comm]
  refine toReal_near (PMF.coe_le_one _ _) ?_ he h0
  rw [eq, eq]
  exact h _ _ _ (fun x => x.elim) _ fun r => by split_ifs <;> simp
end Rime.Counted.Library.Programs.Part
