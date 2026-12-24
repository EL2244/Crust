import Glaze.Finer.Game.Proof.Generated.PlantAgreesMoves
import Glaze.Finer.Game.Proof.Generated.PlantAgreesEffects
import Glaze.Finer.Game.Proof.Generated.PlantAgreesReal
import Glaze.Finer.Game.Proof.Generated.PlantAgreesBound
-- A copy of `Glaze.Game.Proof.Generated.PlantAgrees` for cells of 11 bits and more signers.
/-! # Calls in order, but for collisions, late preimages and a coin that repeats -/
noncomputable section
namespace Glaze.Game.Generated.Plant.Order
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {R : ℕ}
variable {test : Pair → Prop} {C : Finset (Party Γ.ρ)} {n : Numbers} {Qr R₀ : ℕ} {X : Fin R → Full Γ} {α σ : Type}

/-- Where the two reads are repeats, the machine without them is level 1. -/
theorem plain_eq (y : Inner Γ) (m : Mach Γ R)
    (h : ∀ i run t salt A, y = .act i run (.commit t salt A) → ∃ rho, Found m (t.step 1) (salt, rho, A)) :
    plain test C n Qr R₀ X y m = machine test C n Qr R₀ 1 X y m := by
  unfold plain machine; congr 1
  rcases y with _ | _ | _ | ⟨i, run, x⟩ <;> try rfl
  cases x <;> try rfl
  next t salt A =>
  have h : ∃ rho, Found (m.halt (¬ m.Allows C n Qr R₀ (.act i run (.commit t salt A)))) (t.step 1) (salt, rho, A) := h _ _ _ _ _ rfl
  simp only [Mach.before]
  generalize m.halt _ = m at h ⊢
  have f := h.choose_spec
  simp only [reply, answer, dif_pos h, Mach.read, f.1, Option.elim_some, pure_bind, show ¬ 4 ≤ 1 by omega, if_false]
  rw [show m.table (.matrix h.choose) = some A from f.2]
  simp [Mach.halt]
theorem below (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (φ : (α × Mach Γ R) × σ → ℝ≥0∞) (hφ : ∀ r, r.1.2.stop → φ r = 0)
    (D : Prog (Inner Γ) Inner.Ans α) (m : Mach Γ R) (s : σ) :
    mean (lawWith h (D.serve (plain test C n Qr R₀ X) m) s) φ ≤ mean (lawWith h (D.serve (machine test C n Qr R₀ 1 X) m) s) φ := by
  induction D using Prog.induction_do generalizing m s with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]; exact mean_mono _ fun b _ => ih b m s
  | hc y k ih =>
    simp only [serve_seq, serve_call, mean_lawWith_seq]
    by_cases f : ∀ i run t salt A, y = .act i run (.commit t salt A) → ∃ rho, Found m (t.step 1) (salt, rho, A)
    · rw [plain_eq y m f]; exact mean_mono _ fun r _ => ih ..
    · refine (mean_le _ fun r hr => mean_le _ fun r' hr' => (hφ r' ?_).le).trans zero_le
      exact lawWith_leaves (lv_keeps (I := fun m : Mach Γ R => m.stop) (fun y m s => (effects y m).2 (.inl s)) _
        (lawWith_leaves ((effects y m).2 (.inr fun c => f c.2)) s r hr)) _ r' hr'
theorem kept {i : Party Γ.ρ} (hi : i ∉ C) (p : Prog (Move (scheme₅ Γ test)) Move.Reply α) {g : Top Γ test} {m : Mach Γ R} (k : Kept C g m) :
    Runs test C n Qr R₀ X (p.serve (ruling test C n Qr R₀) g) m fun r m' => Kept C r.2 m' := by
  induction p generalizing g m with
  | ret a => exact Runs.pure k
  | draw l f ih => exact fun b => ih b k
  | ask x f ih => exact (keeps effects hi x g m k).bind fun r m' k' => ih r.1 k'
/-- The bound under each host, for each list of deals. -/
theorem compared {i : Party Γ.ρ} (hi : i ∉ C) (A) {Q : ℕ} (paid : Hybrid.Paid cost (caller test C n Qr R₀ A) Q)
    (h : (z : Hash₃ Γ) → σ → PMF (Hashes₃ Γ z × σ)) (s : σ) :
    mean (lawWith h (aside Ora₅.law ((model₅ Γ test True R₀ n.Qa n.Qs Qr).game C (forged R) A)) s) (fun r => ind r.1) ≤
      mean (lawWith h ((caller test C n Qr R₀ A).serve (machine test C n Qr R₀ 1 X) {}) s) (fun r =>
        mean (lawWith h (valid r.1.1) r.2) fun ok => ind (ok.1 ∧ r.1.2.Won C r.1.1.1 r.1.1.2.1)) + Q * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512) := by
  have drop {α : Type} (p : Prog (Inner Γ) Inner.Ans α) : p.serve (plain test C n Qr R₀ X) {} =
      (fun r => (r.1, r.2.1)) <$> p.serve (watch test C n Qr R₀ X) ({}, False) :=
    (serve_abs Prod.fst (h := watch test C n Qr R₀ X) (h' := plain test C n Qr R₀ X)
      (fun y u => by simp only [watch, Functor.map_map]; exact id_map _) p (({} : Mach Γ R), False)).symm
  have flag := seldom (effects : Effects test C n Qr R₀ X) _ Q h s paid
  refine le_trans ?_ (add_le_add (below h _ (fun r hr => ?_) _ _ s) flag)
  swap
  · exact (mean_le _ fun ok _ => (ind_neg fun c => c.2.1 hr).le).antisymm zero_le
  rw [rewritten test C n Qr R₀ X A σ h s, drop, drop, show caller test C n Qr R₀ A = Prod.fst <$> whole test C n Qr R₀ A from rfl]
  simp only [serve_map, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_pure]
  refine mean_le_add_bad _ (fun _ => mean_ind_le_one ..) fun r hr down => mean_mono _ fun ok _ => ind_mono (And.imp_right fun win => ?_)
  obtain void | ⟨ok, good⟩ := (lawWith_leaves (kept hi _ (.inr ⟨ok_start, good_start⟩)) s r hr).resolve_left down
  exacts [absurd win.2.1 void.not_ge, good.won ok.1 hi win]

theorem pr_le {Q : Type} {V : Q → Type} (E : Env Q V) (p : Prog Q V Prop) (l : PMF α) (f : α → Prog Q V Prop) {δ : ℝ≥0∞} (hδ : δ ≠ ⊤)
    (h : ∀ a s, mean (lawWith E.answer p s) (fun r => ind r.1) ≤ mean (lawWith E.answer (f a) s) (fun r => ind r.1) + δ) :
    E.Pr p ≤ E.Pr (sample l >>= f) + δ.toReal := by
  refine toReal_le_add (PMF.apply_ne_top _ _) hδ ?_
  rw [Env.law_sample_seq, ← mean_ind_true (PMF.bind _ _), mean_bind, ← mean_add_const]
  refine le_mean _ fun a _ => ?_
  rw [mean_ind_true, Env.law_true, Env.law_true, ← mean_add_const]
  exact mean_mono _ fun s _ => h a s
theorem _root_.Glaze.Game.Generated.Plant.agrees : Agrees := by
  intro Γ test C n Qr R R₀ A _ lt _ few _ paid
  generalize n.q + 2 ^ (Γ.ρ.N + 2) * n.qM = Q at paid ⊢
  obtain ⟨i, hi⟩ : ∃ i, i ∉ C := by_contra fun c => by
    have : C = univ := eq_univ_of_forall (by simpa using c)
    simp [this] at few; omega
  have e : (R₀ * Q / 2 ^ 256 + 2 * Q ^ 2 / 2 ^ 512 : ℝ) = (Q * (R₀ / 2 ^ 256 + 2 * Q / 2 ^ 512) : ℝ≥0∞).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (by simp)) (ENNReal.div_ne_top (by finiteness) (by simp))]
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]; ring
  rw [e]
  refine pr_le (world₃ Γ).env _ _ _ (by finiteness) fun X s => (compared (X := X) hi A paid _ s).trans (le_of_eq (congrArg (· + _) ?_))
  refine ((mean_lawWith_seq _ _ _ _ _).trans (mean_congr _ ?_)).symm
  rintro ⟨⟨⟨x, M, σ⟩, m⟩, s⟩ -
  refine (mean_lawWith_seq _ _ _ _ _).trans ?_
  exact mean_congr _ fun _ _ => mean_lawWith_pure ..

end Glaze.Game.Generated.Plant.Order
