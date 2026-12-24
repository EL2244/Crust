import Rime.Mldsa87.Proof.CommitmentBox.Base
open Common.Hop Rime.Lemmas.Binding Rime.Lemmas.GadgetBinding Rime.Lemmas.Tokens
noncomputable section
namespace Rime.Mldsa87.Tokens
open Classical Finset Function Common
open Shared.Games Shared.GamesRime
open scoped ENNReal
open Rime.Lemmas.GadgetBinding (piPMF prodPMF)
open Rime.Lemmas.Binding (Ex ind Ex_bind Ex_map Ex_pure Ex_comm Ex_mono Ex_sum Ex_const Ex_mul_left Ex_le_const Ex_add Ex_prod)
variable {ρ : Row} {n : ℕ} {α β : Type}
theorem fixed_draw' {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (p : PMF α) : fixed g (sample p : Prog Z V α) = p :=
  PMF.bind_pure p
theorem step_stays {ts : Fin n → Tape ρ} {θ mu} (x) {s : Asked n} (h : s θ = some mu) : (step ts x s).2 θ = some mu := by
  cases x with
  | ask θ' mu' =>
    by_cases c : s θ' = none ∧ Passes ((ts θ').2.2 mu').1.1 ((ts θ').2.2 mu').1.2
    · rw [step_pass c]; exact (update_of_ne (fun e => by rw [← e, h] at c; cases c.1) ..).trans h
    · rw [step_fail c]; exact h
  | _ => exact h
theorem each_pi {α : Type} : ∀ (k : ℕ) (p : Fin k → PMF α), (each k p : PMF (Fin k → α)) = piPMF p
  | 0, p => by
    ext f; change (PMF.pure Fin.elim0) f = _
    rw [Subsingleton.elim f Fin.elim0, PMF.pure_apply, if_pos rfl, piPMF_apply, univ_eq_empty, prod_empty]
  | k + 1, p => by
    ext f
    simp only [each, each_pi k, piPMF_apply, Fin.prod_univ_succ]
    change (p 0).bind (fun a => (piPMF fun i => p i.succ).bind fun v => PMF.pure (Fin.cons a v)) f = _
    rw [PMF.bind_apply, tsum_eq_single (f 0) fun a h => ?_]
    · rw [PMF.bind_apply, tsum_eq_single (Fin.tail f) fun v h => ?_]
      · rw [piPMF_apply, PMF.pure_apply, if_pos (Fin.cons_self_tail f).symm, mul_one]; rfl
      · rw [PMF.pure_apply, if_neg fun e => h (by rw [e]; rfl), mul_zero]
    · refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun v => ?_)
      rw [PMF.pure_apply, if_neg fun e => h (by rw [e]; rfl), mul_zero]
theorem Ex_update_head {κ : Type} [Fintype κ] [DecidableEq κ] {μ : κ → PMF α} {k : κ} {q : PMF β} {p : β → PMF α} (hk : μ k = q.bind p)
    (F : (κ → α) → ℝ≥0∞) : Lemmas.Binding.Ex q (fun b => Lemmas.Binding.Ex (piPMF (update μ k (p b))) F) = Lemmas.Binding.Ex (piPMF μ) F := by
  rw [Ex_pi_self μ k, hk, Ex_bind]
  exact congrArg _ (funext fun b => Ex_pi_update ..)

variable (H : Mat → PMF (Head ρ)) (A : Mat) (g : Fin n × Dig → Mldsa87.Mixes ρ × Dig)
def tapeG (θ : Fin n) (h : Head ρ) : PMF (Tape ρ) :=
  (piPMF fun mu => h.late (g (θ, mu)).1).map fun o => (h.D, h.d, fun mu => (g (θ, mu), o mu))
def joint (hd : Fin n → Option (Head ρ)) (θ : Fin n) : PMF (Head ρ × Tape ρ) :=
  ((hd θ).elim (H A) PMF.pure).bind fun h => (tapeG g θ h).map (h, ·)
variable {H A g}
theorem joint_mem {hd : Fin n → Option (Head ρ)} {θ : Fin n} {z : Head ρ × Tape ρ} (hz : joint H A g hd θ z ≠ 0) :
    z.2.1 = z.1.D ∧ z.2.2.1 = z.1.d ∧ (∀ mu, (z.2.2.2 mu).1 = g (θ, mu)) ∧ ∀ h, hd θ = some h → z.1 = h := by
  obtain ⟨h, h1, h2⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨t, t1, rfl⟩ := (PMF.mem_support_map_iff ..).1 h2
  obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 t1
  refine ⟨rfl, rfl, fun _ => rfl, fun h' e => ?_⟩
  rw [e] at h1; exact (PMF.mem_support_pure_iff ..).1 h1
theorem joint_update (hd : Fin n → Option (Head ρ)) (θ : Fin n) (h : Head ρ) :
    joint H A g (update hd θ (some h)) = update (joint H A g hd) θ ((tapeG g θ h).map (h, ·)) := by
  funext θ'; by_cases c : θ' = θ
  · subst c; simp [joint]
  · simp [joint, c]
theorem Ex_head {s : Shown ρ n} (hA : s.A = A) (θ : Fin n) (F : (Fin n → Head ρ × Tape ρ) → ℝ≥0∞) :
    Lemmas.Binding.Ex (s.head H θ) (fun r => Lemmas.Binding.Ex (piPMF (joint H A g r.2.heads)) F) = Lemmas.Binding.Ex (piPMF (joint H A g s.heads)) F := by
  unfold Shown.head
  cases e : s.heads θ with
  | some h => exact Ex_pure ..
  | none =>
    rw [Option.elim, Ex_map]
    refine Ex_update_head (μ := joint H A g s.heads) (k := θ) (q := H s.A) (p := fun h => (tapeG g θ h).map (h, ·))
      (by simp [joint, e, hA]) F |>.symm.trans ?_ |>.symm
    exact congrArg _ (funext fun h => by simp only [joint_update])

def Twins (θ : Fin n) (ts ts' : Fin n → Tape ρ) : Prop :=
  (∀ k, k ≠ θ → ts k = ts' k) ∧ (ts θ).1 = (ts' θ).1 ∧ (ts θ).2.1 = (ts' θ).2.1 ∧ ∀ mu, ((ts θ).2.2 mu).1 = ((ts' θ).2.2 mu).1
theorem step_twins {θ : Fin n} {ts ts' : Fin n → Tape ρ} (h : Twins θ ts ts') (x) {s : Asked n} (hs : s θ ≠ none) :
    step ts x s = step ts' x s := by
  cases x with
  | «show» k =>
    by_cases c : k = θ
    · subst c; simp only [step, h.2.1, h.2.2.1]
    · simp only [step, h.1 k c]
  | ct k mu =>
    by_cases c : k = θ
    · subst c; simp only [step, h.2.2.2 mu]
    · simp only [step, h.1 k c]
  | digits k mu j =>
    by_cases c : k = θ
    · subst c; simp only [step, h.2.2.2 mu]
    · simp only [step, h.1 k c]
  | ask k mu =>
    by_cases c : k = θ
    · subst c; rw [step_fail fun e => hs e.1, step_fail fun e => hs e.1]
    · simp only [step, h.1 k c]
theorem worth_twins {θ : Fin n} {ts ts' : Fin n → Tape ρ} (h : Twins θ ts ts') (φ : Asked n → ℝ≥0∞) (p) {s : Asked n}
    (hs : s θ ≠ none) : worth ts φ p s = worth ts' φ p s := by
  induction p generalizing s with
  | ret b => rfl
  | draw p k ih => exact congrArg (Lemmas.Binding.Ex p) (funext fun c => ih c hs)
  | ask x k ih =>
    simp only [worth, ← step_twins h x hs]
    refine ih _ fun e => ?_
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hs
    rw [step_stays x hm] at e; cases e

variable (H A g) in
def hostAt (serves : Bound 13 → Prop) (x : Call ρ n) (s : Shown ρ n) : PMF (x.Reply × Shown ρ n) :=
  fixed (V := fun _ : Fin n × Dig => Mldsa87.Mixes ρ × Dig) g
    ((drawn (n := n) H serves).host x s |> raise)
theorem hostAt_eq (serves) (x : Call ρ n) (s : Shown ρ n) : hostAt H g serves x s = match x with
    | .show θ => (s.head H θ).map fun r => ((r.1.D, r.1.d), r.2)
    | .ct θ mu => PMF.pure ((g (θ, mu)).2, s)
    | .digits θ mu k => PMF.pure ((g (θ, mu)).1 k, s)
    | .ask θ mu => (s.head H θ).bind fun r => if θ ∉ s.asked ∧ Passes (g (θ, mu)).1 (g (θ, mu)).2 then
        (r.1.late (g (θ, mu)).1).map fun o => (some o, { r.2 with asked := insert θ s.asked }) else PMF.pure (none, r.2) := by
  cases x with
  | «show» θ => simp only [hostAt, drawn, Game.on, raise_lower, fixed_map, fixed_draw']
  | ct θ mu => simp only [hostAt, drawn, Game.on, raise_lower, fixed_map]; simp [fixed, call, PMF.pure_map]
  | digits θ mu k => simp only [hostAt, drawn, Game.on, raise_lower, fixed_map]; simp [fixed, call, PMF.pure_map]
  | ask θ mu =>
    simp only [hostAt, drawn, Game.on, raise_lower, fixed_bind, fixed_draw']
    refine congrArg _ (funext fun r => ?_)
    have e : fixed g (call (θ, mu) : Prog (Fin n × Dig) (fun _ => Mldsa87.Mixes ρ × Dig) _) = PMF.pure (g (θ, mu)) := rfl
    rw [e, PMF.pure_bind]
    split_ifs <;> simp [fixed_map, fixed_draw', fixed_pure]
end Rime.Mldsa87.Tokens
