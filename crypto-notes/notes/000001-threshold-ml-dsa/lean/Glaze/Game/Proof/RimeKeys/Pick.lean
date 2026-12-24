import Glaze.Game.Statement.RimeKeysClaims
import Glaze.Game.Proof.Generated.PickTop
import Glaze.Game.Proof.Keys
/-! # A guess of the key, and one sample for the hidden piece -/
noncomputable section
namespace Glaze.Game.RimeKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
open Generated (Late shifting begun₃ offering picker guessed)
open Generated.Pick (law_draw law_named moved host_eq serve_joined offering_fits rows_eight Fits paid_zero)
namespace Pick

/-- The first sample that passes is one sample, given a pass. -/
theorem first_le {α : Type} (χ : PMF α) (test : α → Prop) (F : Option α → ℝ≥0∞) (zero : F none = 0) (k : ℕ) :
    mean χ (fun a => ind (test a)) * mean (each k fun _ => χ) (fun x => F ((List.ofFn x).find? (test ·))) ≤
      mean χ fun a => ind (test a) * F (some a) := by
  induction k with
  | zero => exact (mul_le_mul_right (mean_le _ fun x _ => by rw [List.ofFn_zero, List.find?_nil, zero]) _).trans ((mul_zero _).le.trans zero_le)
  | succ k ih =>
    set M := mean (each k fun _ => χ) fun x => F ((List.ofFn x).find? (test ·))
    set G := mean χ fun a => ind (test a) * F (some a)
    have e : mean (each (k + 1) fun _ => χ) (fun x => F ((List.ofFn x).find? (test ·))) = G + mean χ (fun a => ind ¬ test a) * M := by
      have he (h : (Fin (k + 1) → α) → ℝ≥0∞) : mean (each (k + 1) fun _ => χ) h =
          mean χ fun a => mean (each k fun _ => χ) fun w => h (Fin.cons a w) := by
        show mean (χ.bind fun a => (each k fun _ => χ).bind fun w => PMF.pure (Fin.cons a w)) h = _
        simp
      simp only [he, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← mean_mul_const, ← mean_add]
      refine mean_congr _ fun a _ => ?_
      by_cases h : test a
      · simp [h]
      · simp [h, M]
    rw [e, mul_add, mul_left_comm]
    refine (add_le_add le_rfl (mul_le_mul_right ih _)).trans_eq ?_
    rw [← add_mul, mean_ind_add_not, one_mul]
theorem law_and {Q : Type} {A : Q → Type} (E : Env Q A) (p : Prog Q A Prop) (P : Prop) :
    E.law (p >>= fun v => pure (v ∧ P)) True = ind P * E.law p True := by
  simp only [Env.law_true, mean_lawWith_seq, mean_lawWith_pure, ind_and, mean_mul_const, mul_comm (ind P)]
variable {ρ : Row} {Γ : Setting} {R : ℕ}
theorem mean_making (δ : PMF (Pieces ρ)) (H : Made ρ → ℝ≥0∞) : mean (making δ) H =
    mean δ fun o => mean (Common.unif (Rho × Mat)) fun a => mean (Common.unif (Generated.PairKeys ρ)) fun K => H (a, o, K) := by
  simp only [making, mean_bind', mean_pure']
  exact mean_comm ..
theorem making_le (test : Pair → Prop) (j : Party ρ) (V : Made ρ → ℝ≥0∞) :
    mean (gauss₂ 7.2 1.475) (fun a => ind (test a)) * mean (making (redrawn test ρ)) (fun x => ind (x.2.1 j ≠ none) * V x) ≤
      mean (gauss₂ 7.2 1.475) fun s => ind (test s) * mean (making ((redrawn test ρ).map (update · j (some s)))) V := by
  simp only [mean_making, mean_mul, mean_map]
  conv_lhs => rw [redrawn, indep_update _ j, ← redrawn]
  simp only [mean_bind, mean_map, update_self, ← mean_mul (redrawn test ρ)]
  rw [mean_comm]
  refine mean_mono _ fun o _ => (first_le _ test (fun y => ind (y ≠ none) * mean (Common.unif (Rho × Mat)) fun a =>
    mean (Common.unif (Generated.PairKeys ρ)) fun K => V (a, update o j y, K)) (by simp) 64).trans_eq ?_
  simp
variable (test : Pair → Prop) (C : Finset (Party Γ.ρ)) (j : Party Γ.ρ) (n : Numbers) (Qr : ℕ) (A : Chooser Γ R)
/-- The game with `R` keys, read at the key `r`. -/
def readAt (r : Fin R) (X : Fin R → Made Γ.ρ) : (world₃ Γ).Prog Prop := do
  let a ← (A fun r => shown C j (X r)).serve (offering (fun _ => True) C n Qr fun r => (X r).drawn) fun _ => none
  forgery n Qr a.1.2 (a.2 r)
/-- The game under one key, for fixed draws of the guess. -/
def guessAt (r : Fin R) (X : Fin R → Made Γ.ρ) (x : Made Γ.ρ) : (world₃ Γ).Prog Prop := do
  let a ← ((A (update (fun r => shown C j (X r)) r (shown C j x))).serve (picker (fun _ => True) C n Qr r 0 fun r => (X r).drawn) fun _ => none).serve
    (shifting (model₃ Γ n.Qa n.Qs Qr) C (begun₃ x.drawn)) none
  forgery n Qr a.1.1.2 a.2
theorem readAt_eq (r : Fin R) (X) (x : Made Γ.ρ) : readAt C j n Qr A r (update X r x) = guessAt C j n Qr A r X x := by
  have still : moved x.drawn 0 = x.drawn := by simp [moved, Generated.shift]
  have e : (fun r' => shown C j (update X r x r')) = update (fun r => shown C j (X r)) r (shown C j x) := comp_update (shown C j) X r _
  have e' : (fun r' => (update X r x r').drawn) = update (fun r => (X r).drawn) r x.drawn := comp_update Made.drawn X r _
  have := serve_joined (fun a => update a.1 r a.2) (host_eq (fun _ => True) C n Qr r 0 (fun r => (X r).drawn) x.drawn fun _ _ _ _ _ _ => trivial)
    (A (update (fun r => shown C j (X r)) r (shown C j x))) (fun _ => none) none fun a => forgery n Qr a.1.2 (a.2 r)
  rw [show update (fun _ => none) r none = fun _ : Fin R => (none : Option (Config (scheme₃ Γ))) from update_eq_self r _, still] at this
  simp only [update_self] at this
  simp only [readAt, e, e']
  exact this
theorem offered_le : offered test C j n Qr A ≤
    (∑ r, mean (draws test R) fun X => ind ((X r).2.1 j ≠ none) * (world₃ Γ).env.law (readAt C j n Qr A r X) True).toReal := by
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun r _ => mean_ne_top _ fun _ => mul_le_one' (ind_le_one _) (PMF.coe_le_one ..))
    ((law_draw ..).trans_le ?_)
  rw [← mean_sum]
  refine mean_mono _ fun X _ => (law_named (world₃ Γ).env
    ((A fun r => shown C j (X r)).serve (offering (fun _ => True) C n Qr fun r => (X r).drawn) fun _ => none) (fun a => a.1.1)
    fun r a => forgery n Qr a.1.2 (a.2 r) >>= fun v => pure (v ∧ (X r).2.1 j ≠ none)).trans_eq (sum_congr rfl fun r _ => ?_)
  rw [← law_and, readAt, bind_assoc]
theorem single_eq [NeZero R] (δ) : single test C j n Qr δ (picking test C j n Qr A) = (mean (gauss₂ 7.2 1.475) fun s => ind (test s) *
    mean (making (δ.map (update · j (some s)))) fun x => mean (Common.unif (Fin R)) fun r => mean (draws test R) fun X =>
      (world₃ Γ).env.law (guessAt C j n Qr A r X x) True).toReal := by
  refine congrArg ENNReal.toReal ((law_draw ..).trans (mean_congr _ fun s _ => (law_draw ..).trans ?_))
  simp only [← mean_mul]
  refine mean_congr _ fun x _ => (law_draw ..).trans (mean_congr _ fun r _ => (law_draw ..).trans (mean_congr _ fun X _ => ?_))
  rw [← law_and, guessAt, bind_assoc]
  exact congrArg (Env.law _ · True) ((congrArg (· >>= _) (serve_map ..)).trans (bind_map_left ..))
open Hybrid Hybrid.Count in
theorem picking_calls [NeZero R] (row : Γ.ρ ∈ rows) {A : Chooser Γ R} (cnt : A.Calls n.q n.qM) (o e) :
    Law.Calls (Late.isOracle _) (picking test C j n Qr A o e) (guessed n).q ∧ Law.Calls (! Late.isOracle _ ·) (picking test C j n Qr A o e) n.qM := by
  obtain ⟨hN, hK⟩ := rows_le row
  have both (E k k') := two k k' (cnt E).1 (show Law.Calls (!Sum.isLeft ·) (A E) n.qM from
    (funext fun x => by cases x <;> rfl : Sum.isRight = (!Sum.isLeft ·)) ▸ (cnt E).2)
  refine ⟨calls (fun _ => rfl) ?_, calls (fun _ => rfl) ?_⟩ <;>
    refine free (draw _) fun r => free (draw _) fun X => map ?_
  · refine ((Fits.of_paid (P := fun _ => True) (both _ 1 (2 ^ 30)) fun _ => trivial).serve (ok := fun _ _ => True)
      (I := fun g => ∀ r, ∀ c ∈ g r, Generated.Pick.Good c) (fun x g h => ?_) nofun).paid.mono (by simp [guessed])
    have here (x) := (offering_fits hN hK (rows_eight _ row) (fun _ => True) C n Qr (fun r => (X r).drawn) x g h).via (ok' := fun _ _ => True)
      (c' := fun x => (Late.isOracle (scheme₃ Γ) x).toNat) (g := fun z => call (R := Late.Reply (scheme₃ Γ)) (.inl (.oracle z))) fun _ => .one _ le_rfl
    rcases x with z | ⟨r', (y | v) | i⟩
    · exact here _
    all_goals simp only [picker]; split; swap; exact here _
    · exact .mapped (one _ ((Bool.toNat_le _).trans (by norm_num))) fun _ => ⟨trivial, h⟩
    · exact .mapped (one _ (Nat.zero_le _)) fun _ => ⟨trivial, h⟩
    · exact ⟨trivial, h⟩
  · refine (serve (fun x g => ?_) (both _ 0 1) _).mono (by simp)
    have here (x m) : Paid (fun x => (! Late.isOracle (scheme₃ Γ) x).toNat) ((offering (fun _ => True) C n Qr (fun r => (X r).drawn) x g).via
      fun z => call (R := Late.Reply (scheme₃ Γ)) (.inl (.oracle z))) m := by
        refine (via (fun _ => ?_) (paid_zero _)).mono (Nat.zero_le _)
        exact one _ le_rfl
    rcases x with z | ⟨r', (y | v) | i⟩
    · exact here ..
    all_goals simp only [picker]; split; swap; exact here ..
    · exact map (one _ (Bool.toNat_le _))
    · exact map (one _ le_rfl)
    · trivial
end Pick
open Pick

theorem picks : Picks := by
  intro Γ test C j n Qr R _ A row cnt
  refine ⟨?_, picking_calls test C j n Qr row cnt⟩
  rw [single_eq, passRate, ← mean_ind, ← ENNReal.toReal_natCast, ← ENNReal.toReal_mul]
  refine (mul_le_mul_of_nonneg_left (offered_le test C j n Qr A) ENNReal.toReal_nonneg).trans ?_
  rw [← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (mean_ne_top _ fun _ => mul_le_one' (ind_le_one _)
    (mean_le_one _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => PMF.coe_le_one ..))) ?_
  simp only [mean_comm (making _) (Common.unif (Fin R)), ← mean_mul (Common.unif (Fin R))]
  rw [mean_comm, mean_unif, Fintype.card_fin, ENNReal.mul_div_cancel (by simpa using NeZero.ne R) (by simp), mul_sum]
  refine sum_le_sum fun r _ => le_trans (le_of_eq ?_) (making_le test j _)
  conv_lhs => rw [draws, mean_each_update _ r]
  simp only [update_self, readAt_eq, mean_mul]; rfl

end Glaze.Game.RimeKeys
