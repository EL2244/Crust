import Sylvanite.Proof.Math.Quantum.Seeds
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Final.Basic
import Sylvanite.Spec.Lemmas.Eqns.Spec.Final.Model
/-! Replacing the honest parties of a game, call by call, in the quantum random-oracle model. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
open Privacy Seeds Final
variable {Q G σ α β : Type} {R : Q → Type} {RG : G → Type} {h h' : ∀ g, σ → Comp Q R (RG g × σ)}

/-- Parties that are close under every oracle. -/
theorem serve_RC {M : Model Q R} {ε : ℝ≥0∞} {w : G → ℕ} (e : ∀ g s, RC (w g * ε) (h g s) (h' g s))
    {A : M.Adv G RG α} {n : ℕ} (hA : Model.Calls A w n) (s : σ) :
    RC (n * ε) (Model.serve h A s) (Model.serve h' A s) := by
  unfold Model.serve
  induction A generalizing n s with
  | pure a => exact RC.refl _
  | sample p k ih => exact RC.right (coin p) fun b => ih b (Cost.of_sample hA b) s
  | query x k ih =>
    obtain ⟨h1, h2⟩ := Cost.of_query hA
    rcases x with x | g
    · exact RC.right _ fun o => ih o.1 (h2 o.1) o.2
    · refine (((e g s).subst _).bind fun o => ih o.1 (h2 o.1) o.2).mono (le_of_eq ?_)
      rw [← add_mul, ← Nat.cast_add]; congr 2
      simp only [Sum.elim_inr] at h1 ⊢; omega

theorem RC.model {M : Model Q R} {ε : ℝ≥0∞} {c c' : M.Prog α} (e : RC ε c c') :
    Close ε (M.run c) (M.run c') :=
  Close.bind_left fun s _ => (e _ M.step s).map Prod.fst

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q}

theorem QCC.close {rel : Q → Prop} {δ : ℝ≥0∞} {TK : ℕ} {c c' : Game R M α}
    (e : QCC rel δ 0 TK c c') {K : α → Game R M β} (hK : ∀ a, (K a).Cost (wq rel) TK) :
    Close δ (law (c >>= K)) (law (c' >>= K)) := fun E => by
  classical
  have hg : ∀ a, (if E a then (1 : ℝ≥0∞) else 0) ≤ 1 := fun a => by split <;> simp
  simp only [pr_eq_ex, law_eq_cval]
  simpa only [nsq_start, mul_one] using
    And.intro (e.1 _ K hK _ hg _ _ supp_start) (e.2 _ K hK _ hg _ _ supp_start)

theorem toGame_hon (c : Comp Q R α) :
    toGame (M := M) (Model.hon (M := qrom R M) c) = hon c := by
  simp only [toGame, Model.hon, hon, inGame, reads]
  rw [subst_subst askP]
  exact subst_subst _ _ _

theorem toGame_bind (c : Prog R M Q R α) (k : α → Prog R M Q R β) :
    toGame (c >>= k) = toGame c >>= fun a => toGame (k a) := subst_bind _ _ _

open Classical in
/-- Parties that are close in every quantum context of at most `B` counted calls. -/
theorem serve_QCC {rel : Q → Prop} {δ : ℝ≥0∞} {w wS : G → ℕ} {B : ℕ}
    (hh : ∀ g s, (h g s).Cost (wIn rel) (w g))
    (hh' : ∀ g s, (h' g s).Cost (wIn rel) (w g))
    (e : ∀ g s, QCC (M := M) rel (wS g * δ) B B (hon (h g s)) (hon (h' g s)))
    {A : (qrom R M).Adv G RG α} {qH n m TL TK : ℕ} (hA : Model.Hashes A qH)
    (hn : Model.Calls A w n) (hm : Model.Calls A wS m) (hB : TL + (qH + n) + TK ≤ B) (s : σ) :
    QCC rel (m * δ) TL TK (toGame (Model.serve h A s)) (toGame (Model.serve h' A s)) := by
  rw [toGame_serve, toGame_serve]
  have c : ∀ {h : ∀ g, σ → Comp Q R (RG g × σ)},
      (∀ g s, (h g s).Cost (wIn rel) (w g)) → ∀ x s,
      (serveChal (M := M) (fun g s => reads (h g s)) x s).Cost (wq rel)
        (Sum.elim (Sum.elim (qrom R M).cost fun _ => 1) (fun _ => 0) x +
          Sum.elim (fun _ => 0) w x) := by
    rintro h hh ((o | q) | g) s
    · refine ((Cost.ask _).map _).mono ?_
      cases o <;> exact le_rfl
    · exact ((Cost.ask _).map _).mono (by simp only [wq, weight]; split; exacts [le_rfl, Nat.zero_le _])
    · exact (cost_hon rel (hh g s)).mono (by simp)
  refine qcc_sim _ (Sum.elim (fun _ => 0) wS) (c hh) (c hh') ?_ (Cost.add hA hn) hm hB s
  rintro (x | g) s
  · cases x <;> exact (WE.refl _).qcc
  · exact e g s

end Sylvanite.Quantum
