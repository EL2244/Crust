import Flurry.Proof.ShiftStep
import Flurry.Proof.Base.Turn
import Common.MLDSA
import Common.Prog
import Common.Tools.Mean
import Common.Dist
import Common.Basic
import Common.Oracle
import Common.Hardness
/-! # The step Plants: a draw that one number alone reads may be made before the run -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Mirror
open scoped ENNReal
namespace Shift
variable {G : Setting} {α β : Type} (g : Ora G) (A : Mat) (rho : Rho) (fin : α → Mem G × Kept G → ℝ≥0∞)

theorem step_congr {mk mk' : Maker} (x : Call G) (s : Mem G × Kept G) (e : mk s.2.count = mk' s.2.count) :
    atFixed g (code A mk) rho A x s = atFixed g (code A mk') rho A x s := by
  rcases either_step g A rho x s with h | ⟨_, _, _, h, -⟩
  · exact h.1 mk mk'
  · exact (h mk).trans (e ▸ (h mk').symm)
theorem count_le (mk : Maker) (x : Call G) (s : Mem G × Kept G) :
    ∀ r ∈ (atFixed g (code A mk) rho A x s).support, s.2.count ≤ r.2.2.count := fun r hr => by
  rcases either_step g A rho x s with h | ⟨_, _, _, h, h'⟩
  · exact (h.2 mk r hr).ge
  · have := (congrArg (r ∈ PMF.support ·) (h mk)).mp hr
    simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this
    obtain ⟨_, -, _, -, _, -, rfl⟩ := this
    exact (Nat.le_succ _).trans (h' ..).ge
theorem after {mk mk' : Maker} (p : Prog (Call G) Call.Reply α) : ∀ s : Mem G × Kept G, (∀ i, s.2.count ≤ i → mk i = mk' i) →
    worth (atFixed g (code A mk) rho A) fin p s = worth (atFixed g (code A mk') rho A) fin p s := by
  induction p with
  | ret a => intro s _; rw [worth_ret, worth_ret]
  | draw q k ih => intro s e; simp only [worth_draw, ih _ s e]
  | ask x k ih =>
    intro s e
    rw [worth_ask, worth_ask, ← step_congr g A rho x s (e _ le_rfl)]
    exact mean_congr _ fun r hr => ih r.1 r.2 fun i hi => e i ((count_le g A rho mk x s r hr).trans hi)
variable (l : PMF β) (mk : β → Maker) (τ : ℕ) (same : ∀ b b' i, i ≠ τ → mk b i = mk b' i)
/-- The maker that draws b where it is called. -/
def late : Maker := fun i t s => l.bind fun b => mk b i t s
include same
theorem late_eq (b : β) {i : ℕ} (hi : i ≠ τ) : mk b i = late l mk i := by
  funext t s; simp only [late, same _ b i hi, PMF.bind_const]
theorem before (p : Prog (Call G) Call.Reply α) : ∀ s, (mean l fun b => worth (atFixed g (code A (mk b)) rho A) fin p s) =
    worth (atFixed g (code A (late l mk)) rho A) fin p s := by
  induction p with
  | ret a => intro s; simp only [worth_ret, mean_const]
  | draw q k ih => intro s; simp only [worth_draw]; rw [mean_comm]; simp only [ih]
  | ask x k ih =>
    intro s
    simp only [worth_ask]
    have calm (e : ∀ b, atFixed g (code A (mk b)) rho A x s = atFixed g (code A (late l mk)) rho A x s) :
        (mean l fun b => mean (atFixed g (code A (mk b)) rho A x s) fun r => worth (atFixed g (code A (mk b)) rho A) fin (k r.1) r.2) =
        mean (atFixed g (code A (late l mk)) rho A x s) fun r => worth (atFixed g (code A (late l mk)) rho A) fin (k r.1) r.2 := by
      simp only [e]; rw [mean_comm]; simp only [ih]
    by_cases hτ : s.2.count = τ
    swap
    · exact calm fun b => step_congr g A rho x s (late_eq l mk τ same b hτ)
    rcases either_step g A rho x s with h | ⟨pre, t, e, h, h'⟩
    · exact calm fun b => h.1 ..
    have h (m : Maker) : atFixed g (code A m) rho A x s = _ := h m
    have later (b y s' p) := after g A rho fin (k (e y s' p).1) (e y s' p).2 fun i hi =>
      late_eq l mk τ same b (i := i) (by have : (e y s' p).2.2.count = _ := h' y s' p; omega)
    simp only [h, mean_bind, mean_pure, later, late]
    rw [mean_comm]
    exact congrArg _ (funext fun y => mean_comm ..)
omit rho fin in
theorem value_late (W : Forgery G → Prop → Read → Mem G → Kept G → Prop) (𝒜 : Attacker G) :
    (mean l fun b => mean (value g A W 𝒜 (mk b)) ind) = mean (value g A W 𝒜 (late l mk)) ind := by
  have e (m : Maker) : mean (value g A W 𝒜 m) ind = mean (unif Rho) fun rho =>
      worth (atFixed g (code A m) rho A) (ends g (code A (late l mk)) A W rho) (𝒜 rho A) (.empty, .empty) := by
    have f : (code (G := G) A m).callH = (code A (late l mk)).callH := by
      unfold Code.callH; dsimp only [code, guard, sim, solo]
    simp only [value, play, fx_bind, fx_sample, mean_bind, worth, ends, fixed_serve, fx_pure, mean_pure, reading, f]
    rfl
  simp only [e]
  rw [mean_comm]
  exact congrArg _ (funext fun rho => before g A rho _ l mk τ same _ _)
omit same
theorem chance_eq {p p' : Prog (Bytes ⊕ Own G) (Plain G) Prop}
    (e : ∀ g, mean (Common.fixed g p) ind = mean (Common.fixed g p') ind) : chance p = chance p' :=
  le_antisymm (by simpa using chance_le 1 0 fun g => by simpa using (e g).le)
    (by simpa using chance_le 1 0 fun g => by simpa using (e g).ge)
variable (W : Forgery G → Prop → Read → Mem G → Kept G → Prop) (𝒜 : Attacker G)
abbrev run₀ (A : Mat) (m : Maker) := play (code A m) A .empty 𝒜 (reading (code A m) A W)
theorem chance_sample (q : PMF β) (f : β → Prog (Bytes ⊕ Own G) (Plain G) Prop) :
    chance (sample q >>= f) = mean q fun b => chance (f b) := PMF.bind_apply ..
theorem alone_eq (m : Mat → Maker) : alone m W 𝒜 = mean (unif Mat) fun A => chance (run₀ W 𝒜 A (m A)) :=
  (chance_sample _ _).trans (congrArg _ (funext fun _ => (chance_sample _ _).trans (mean_pure _ _)))
/-- A draw that the maker reads at the number τ alone may be made there. -/
theorem alone_late (l : PMF β) (mk : β → Mat → Maker) (same : ∀ A b b' i, i ≠ τ → mk b A i = mk b' A i) :
    (mean l fun b => alone (mk b) W 𝒜) = alone (fun A => late l (mk · A)) W 𝒜 := by
  simp only [alone_eq]
  rw [mean_comm]
  refine congrArg _ (funext fun A => (chance_sample l fun b => run₀ W 𝒜 A (mk b A)).symm.trans (chance_eq fun g => ?_))
  rw [fx_bind, fx_sample, mean_bind]
  exact value_late g A l (mk · A) τ (same A) W 𝒜
end Shift
open Shift in
theorem plants : Plants := by
  intro G E 𝒜 τ
  rw [alone_late τ _ 𝒜 _ (fixedAt · τ) fun A b b' i hi => by funext r s; simp only [fixedAt, if_neg hi],
    alone_late τ _ 𝒜 _ (fun t A => target A t τ) fun A b b' i hi => by funext r s; simp only [target, if_neg hi]]
  refine congrArg (alone · _ 𝒜) (funext fun A => funext fun i => funext fun r => funext fun s => ?_)
  refine ext_mean fun F => ?_
  simp only [late, fixedAt, target, mean_bind, mean_pure']
  split_ifs
  · exact (Turn.unif_sub r F).symm
  · rfl
end Flurry
