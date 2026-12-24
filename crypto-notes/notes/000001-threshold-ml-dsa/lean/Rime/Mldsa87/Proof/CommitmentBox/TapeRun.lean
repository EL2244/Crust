import Rime.Mldsa87.Proof.CommitmentBox.Tape
import Rime.Mldsa87.Proof.Commitments.SlopeBase
open Common.Hop Rime.Lemmas.Binding Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {H : Mat → PMF (Head ρ)} {A : Mat} {g : Fin n × Dig → Mldsa87.Mixes ρ × Dig} {serves : Bound 13 → Prop}
theorem head_mem {s : Shown ρ n} {θ : Fin n} {r : Head ρ × Shown ρ n} (hr : s.head H θ r ≠ 0) :
    r.2.heads θ = some r.1 ∧ r.2.A = s.A ∧ r.2.asked = s.asked := by
  unfold Shown.head at hr
  cases e : s.heads θ with
  | some h => rw [e] at hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact ⟨e, rfl, rfl⟩
  | none =>
    rw [e] at hr
    obtain ⟨h, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact ⟨update_self .., rfl, rfl⟩
theorem joint_pi {hd : Fin n → Option (Head ρ)} {z : Fin n → Head ρ × Tape ρ} (hz : piPMF (joint H A g hd) z ≠ 0) (θ : Fin n) :
    (z θ).2.1 = (z θ).1.D ∧ (z θ).2.2.1 = (z θ).1.d ∧ (∀ mu, ((z θ).2.2.2 mu).1 = g (θ, mu)) ∧ ∀ h, hd θ = some h → (z θ).1 = h :=
  joint_mem (pi_ne_zero hz θ)
def made (g : Fin n × Dig → Mldsa87.Mixes ρ × Dig) (θ : Fin n) (h : Head ρ) (o : Dig → Option (Cores ρ × Cores ρ)) : Tape ρ :=
  (h.D, h.d, fun mu => (g (θ, mu), o mu))
theorem joint_some {hd : Fin n → Option (Head ρ)} {θ : Fin n} {h : Head ρ} (e : hd θ = some h) :
    joint H A g hd θ = (piPMF fun mu => h.late (g (θ, mu)).1).map fun o => (h, made g θ h o) := by
  simp only [joint, e, Option.elim, PMF.pure_bind, tapeG, PMF.map_comp]; rfl
variable (H A g serves) (χ : (Fin n → Head ρ) → ℝ≥0∞)
def rest (hd : Fin n → Option (Head ρ)) : ℝ≥0∞ := Lemmas.Binding.Ex (piPMF (joint H A g hd)) fun z => χ fun θ => (z θ).1
theorem claim (p : Prog (Call ρ n) Call.Reply Bool) : ∀ (s : Shown ρ n) (a : Asked n), s.A = A →
    (∀ θ, θ ∈ s.asked ↔ a θ ≠ none) → Hop.val (hostAt H g serves) (fun b s => if b then rest H A g χ s.heads else 0) p s =
      Lemmas.Binding.Ex (piPMF (joint H A g s.heads)) fun z => worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) p a := by
  induction p with
  | ret b => intro s a _ _; cases b <;> simp [val_ret, worth, rest]
  | draw q k ih =>
    intro s a hA ha
    rw [val_draw]
    exact (congrArg (Lemmas.Binding.Ex q) (funext fun c => ih c s a hA ha)).trans (Ex_comm ..)
  | ask x k ih =>
    intro s a hA ha
    rw [val_ask, hostAt_eq]
    cases x with
    | «show» θ =>
      rw [avg_map]
      refine (Ex_congr_on _ fun r hr => ?_).trans (Ex_head (g := g) hA θ fun z =>
        worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) (k ((z θ).2.1, (z θ).2.2.1)) a)
      obtain ⟨m1, m2, m3⟩ := head_mem hr
      dsimp only [Function.comp_apply]
      rw [ih _ r.2 a (m2.trans hA) (m3 ▸ ha)]
      refine Ex_congr_on _ fun z hz => ?_
      obtain ⟨e1, e2, -, e4⟩ := joint_pi hz θ
      rw [e1, e2, e4 _ m1]
    | ct θ mu =>
      rw [avg_pure, ih _ s a hA ha]
      refine Ex_congr_on _ fun z hz => ?_
      change _ = worth _ _ (k ((z θ).2.2.2 mu).1.2) a
      rw [(joint_pi hz θ).2.2.1 mu]
    | digits θ mu j =>
      rw [avg_pure, ih _ s a hA ha]
      refine Ex_congr_on _ fun z hz => ?_
      change _ = worth _ _ (k (((z θ).2.2.2 mu).1.1 j)) a
      rw [(joint_pi hz θ).2.2.1 mu]
    | ask θ mu =>
      rw [avg_bind]
      have hθ : a θ = none ↔ θ ∉ s.asked := by rw [ha]; exact not_not.symm
      by_cases c : θ ∉ s.asked ∧ Passes (g (θ, mu)).1 (g (θ, mu)).2
      · have step_z (z : Fin n → Head ρ × Tape ρ) (hz : piPMF (joint H A g s.heads) z ≠ 0) :
            step (fun θ => (z θ).2) (.ask θ mu) a = (some ((z θ).2.2.2 mu).2, update a θ (some mu)) :=
          step_pass (by rw [(joint_pi hz θ).2.2.1 mu, hθ]; exact c)
        refine (Ex_congr_on _ fun r hr => ?_).trans ((Ex_head (g := g) hA θ fun z =>
          worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) (k (some ((z θ).2.2.2 mu).2)) (update a θ (some mu))).trans
          (Ex_congr_on _ fun z hz => ?_))
        · obtain ⟨m1, m2, m3⟩ := head_mem hr
          rw [if_pos c, avg_map]
          have ih' (o) := ih (some o) { r.2 with asked := insert θ s.asked } (update a θ (some mu)) (m2.trans hA) fun θ' => by
            by_cases e : θ' = θ
            · subst e; simp
            · simp [e, ha]
          let W (o : Option (Cores ρ × Cores ρ)) (z : Fin n → Head ρ × Tape ρ) :=
            worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) (k (some o)) (update a θ (some mu))
          have twin (o) (z : Fin n → Head ρ × Tape ρ) (o' o'') :
              W o (update z θ (r.1, made g θ r.1 o')) = W o (update z θ (r.1, made g θ r.1 o'')) := by
            clear ih ih' step_z hr
            have e : (fun θ' => (update z θ (r.1, made g θ r.1 o') θ').1) = fun θ' => (update z θ (r.1, made g θ r.1 o'') θ').1 := by
              funext θ'; by_cases c : θ' = θ
              · subst c; simp
              · simp [c]
            simp only [W, e]
            refine worth_twins (θ := θ) (s := update a θ (some mu)) ⟨fun θ' c => ?_, ?_, ?_, fun _ => ?_⟩ _ _ (by simp)
            · simp [c]
            all_goals simp [made]
          let F (o : Option (Cores ρ × Cores ρ)) := Lemmas.Binding.Ex (piPMF fun mu => r.1.late (g (θ, mu)).1) fun o'' =>
            Lemmas.Binding.Ex (piPMF (joint H A g r.2.heads)) fun z => W o (update z θ (r.1, made g θ r.1 o''))
          have left (o) : Lemmas.Binding.Ex (piPMF (joint H A g r.2.heads)) (W o) = F o := by
            rw [Ex_pi_self _ θ, joint_some m1, Ex_map]
          have right : Lemmas.Binding.Ex (piPMF (joint H A g r.2.heads)) (fun z => W ((z θ).2.2.2 mu).2 z) =
              Lemmas.Binding.Ex (r.1.late (g (θ, mu)).1) F := by
            rw [Ex_pi_self _ θ, joint_some m1, Ex_map]
            simp only [update_self]
            rw [← Lemmas.OneRound.Tok.Ex_pi_eval (fun mu => r.1.late (g (θ, mu)).1) mu F]
            refine congrArg _ (funext fun o' => ?_)
            simp only [F]
            exact (Ex_const (piPMF fun mu => r.1.late (g (θ, mu)).1) _).symm.trans
              (congrArg _ (funext fun o'' => congrArg _ (funext fun z => twin (o' mu) z o' o'')))
          calc _ = Lemmas.Binding.Ex (r.1.late (g (θ, mu)).1) F := congrArg (Lemmas.Binding.Ex _) (funext fun o => (ih' o).trans (left o))
            _ = _ := right.symm
        · rw [worth, step_z z hz]
      · refine (Ex_congr_on _ fun r hr => ?_).trans ((Ex_head (g := g) hA θ fun z =>
          worth (fun θ => (z θ).2) (fun _ => χ fun θ => (z θ).1) (k none) a).trans (Ex_congr_on _ fun z hz => ?_))
        · obtain ⟨-, m2, m3⟩ := head_mem hr
          rw [if_neg c, avg_pure, ih _ r.2 a (m2.trans hA) (m3 ▸ ha)]
        · rw [worth, step_fail (by rw [(joint_pi hz θ).2.2.1 mu, hθ]; exact c)]
end Rime.Mldsa87.Tokens
