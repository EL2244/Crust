import GyreHelped.Statement.Layer
import Common.Tools.Law
/-! # Two hosts related by a kernel

A host may keep less than another one and draw the rest late. A kernel `κ` from its states to laws of the other host's
states says what it has not drawn yet. If each answer commutes with the kernel, then so does every run: starting the
richer host from a draw of `κ t` gives the same joint law of result and last state as running the leaner host from `t`
and drawing from `κ` at the end. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Function Common
open scoped ENNReal
variable {Q α σ τ : Type} {R : Q → Type}

/-- **Runs commute with a kernel.** Let each answer of `h`, from a state drawn from `κ t`, have the joint law of the answer
of `h'` from `t` with a state drawn from `κ` at its next state, on the states of an invariant of `h'`. Then the same
holds for every program. -/
theorem lawWith_kernel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (κ : τ → PMF σ)
    (Inv : τ → Prop) (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2)
    (hh : ∀ x t, Inv t → (κ t).bind (h x) = (h' x t).bind fun r => (κ r.2).map (r.1, ·)) (p : Prog Q R α) {t : τ}
    (ht : Inv t) : (κ t).bind (lawWith h p) = (lawWith h' p t).bind fun r => (κ r.2).map (r.1, ·) := by
  induction p generalizing t with
  | ret a =>
    show (κ t).bind (fun s => PMF.pure (a, s)) = (PMF.pure (a, t)).bind _
    rw [PMF.pure_bind]; rfl
  | draw l k ih =>
    show (κ t).bind (fun s => l.bind fun b => lawWith h (k b) s) = (l.bind fun b => lawWith h' (k b) t).bind _
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg l.bind (funext fun b => ih b ht)
  | ask x k ih =>
    show (κ t).bind (fun s => (h x s).bind fun r => lawWith h (k r.1) r.2) =
      ((h' x t).bind fun r => lawWith h' (k r.1) r.2).bind _
    rw [← PMF.bind_bind, hh x t ht, PMF.bind_bind, PMF.bind_bind]
    refine bind_congr_support _ fun r hr => ?_
    rw [PMF.bind_map]
    exact ih r.1 (keep x t ht r hr)

/-- The same for a test of the result and the last state. -/
theorem mean_lawWith_kernel {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (κ : τ → PMF σ)
    (Inv : τ → Prop) (keep : ∀ x t, Inv t → ∀ r ∈ (h' x t).support, Inv r.2)
    (hh : ∀ x t, Inv t → (κ t).bind (h x) = (h' x t).bind fun r => (κ r.2).map (r.1, ·)) (p : Prog Q R α) {t : τ}
    (ht : Inv t) (F : α × σ → ℝ≥0∞) :
    mean (κ t) (fun s => mean (lawWith h p s) F) = mean (lawWith h' p t) fun r => mean (κ r.2) fun s => F (r.1, s) := by
  rw [← mean_bind, lawWith_kernel κ Inv keep hh p ht, mean_bind]
  simp only [mean_map]

/-- The kernel step in the form of means: it is enough that the two sides agree on every test. -/
theorem kernel_step_of_mean {X : Type} {p : PMF σ} {f : σ → PMF (X × σ)} {p' : PMF (X × τ)} {κ : τ → PMF σ}
    (e : ∀ F : X × σ → ℝ≥0∞, mean p (fun s => mean (f s) F) = mean p' fun r => mean (κ r.2) fun s => F (r.1, s)) :
    p.bind f = p'.bind fun r => (κ r.2).map (r.1, ·) :=
  ext_mean fun F => by simp only [mean_bind, mean_map]; exact e F

end GyreHelped.Layer
