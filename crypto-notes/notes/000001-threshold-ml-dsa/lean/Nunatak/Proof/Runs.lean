import Common.Tools.Law
import Common.Laws
/-! # Runs whose hosts differ in a controlled way

Three general tools for comparing two runs of one adversary under two hosts. The first moves a draw that the state keeps
to the step that reads it (deferred draws). The second compares two hosts that agree until the run reaches a state from
which the test can no longer succeed. The third moves a value that only one step reads from the start of the run into that
step. -/
noncomputable section
namespace Nunatak
open Classical Common
open scoped ENNReal
variable {Q α β σ : Type} {R : Q → Type}

/-- **Deferred draws.** The kernel `ρ` draws part of a state afresh. Suppose that, on the states of an invariant of the second
host, a fresh draw followed by a step of the first host has the law of a step of the second host followed by a fresh draw.
Then the same holds for a whole run. -/
theorem lawWith_defer {h h' : (x : Q) → σ → PMF (R x × σ)} (ρ : σ → PMF σ) {Inv : σ → Prop}
    (hc : ∀ x s, Inv s → (ρ s).bind (h x) = (h' x s).bind fun r => (ρ r.2).map fun t => (r.1, t))
    (hi : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (ρ s).bind (lawWith h p) = (lawWith h' p s).bind fun r => (ρ r.2).map fun t => (r.1, t) := by
  induction p generalizing s with
  | ret a =>
    show ((ρ s).bind fun t => PMF.pure (a, t)) = (PMF.pure (a, s)).bind fun r => (ρ r.2).map fun t => (r.1, t)
    rw [PMF.pure_bind]; rfl
  | draw l k ih =>
    show ((ρ s).bind fun t => l.bind fun b => lawWith h (k b) t) =
      (l.bind fun b => lawWith h' (k b) s).bind fun r => (ρ r.2).map fun t => (r.1, t)
    rw [PMF.bind_comm, PMF.bind_bind]
    exact congrArg l.bind (funext fun b => ih b hs)
  | ask x k ih =>
    show ((ρ s).bind fun t => (h x t).bind fun r => lawWith h (k r.1) r.2) =
      ((h' x s).bind fun r => lawWith h' (k r.1) r.2).bind fun r => (ρ r.2).map fun t => (r.1, t)
    rw [← PMF.bind_bind, hc x s hs, PMF.bind_bind, PMF.bind_bind]
    refine bind_congr_support _ fun r hr => ?_
    rw [PMF.bind_map]
    exact ih r.1 (hi x s hs r hr)

/-- The form with a test of the end that a fresh draw keeps, from a state that a fresh draw keeps. -/
theorem mean_lawWith_defer {h h' : (x : Q) → σ → PMF (R x × σ)} (ρ : σ → PMF σ) {Inv : σ → Prop}
    (hc : ∀ x s, Inv s → (ρ s).bind (h x) = (h' x s).bind fun r => (ρ r.2).map fun t => (r.1, t))
    (hi : ∀ x s, Inv s → ∀ r ∈ (h' x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) (h0 : ρ s = PMF.pure s)
    (F : α × σ → ℝ≥0∞) (hF : ∀ a t, mean (ρ t) (fun t' => F (a, t')) = F (a, t)) :
    mean (lawWith h p s) F = mean (lawWith h' p s) F := by
  have e := lawWith_defer ρ hc hi p hs
  rw [h0, PMF.pure_bind] at e
  rw [e, mean_bind]
  refine congrArg _ (funext fun r => ?_)
  rw [mean_map]; exact hF r.1 r.2

/-- From a state of an invariant that stays dead, a test that is zero on dead states has mean zero. -/
theorem mean_lawWith_of_dead {h : (x : Q) → σ → PMF (R x × σ)} {Inv Dead : σ → Prop}
    (hh : ∀ x s, Inv s → Dead s → ∀ r ∈ (h x s).support, Inv r.2 ∧ Dead r.2) {F : α × σ → ℝ≥0∞}
    (hF : ∀ r, Dead r.2 → F r = 0) (p : Prog Q R α) {s : σ} (hs : Inv s) (hd : Dead s) : mean (lawWith h p s) F = 0 := by
  have hend := lawWith_inv (h := h) (Inv := fun t => Inv t ∧ Dead t) (fun x t ht r hr => hh x t ht.1 ht.2 r hr) p ⟨hs, hd⟩
  rw [mean_congr _ fun r hr => hF r (hend r hr).2]
  exact mean_const _ _

/-- **Identical until a dead state.** Two hosts that agree on every answer that leads to a live state, from a live state of
an invariant, and under which a dead state stays dead, give one mean to a test that is zero on dead states. -/
theorem mean_lawWith_dead {h h' : (x : Q) → σ → PMF (R x × σ)} {Inv Dead : σ → Prop}
    (agree : ∀ x s, Inv s → ¬ Dead s → ∀ r, ¬ Dead r.2 → h x s r = h' x s r)
    (stays : ∀ x s, Inv s → Dead s → (∀ r ∈ (h x s).support, Dead r.2) ∧ ∀ r ∈ (h' x s).support, Dead r.2)
    (inv : ∀ x s, Inv s → (∀ r ∈ (h x s).support, Inv r.2) ∧ ∀ r ∈ (h' x s).support, Inv r.2)
    {F : α × σ → ℝ≥0∞} (hF : ∀ r, Dead r.2 → F r = 0) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    mean (lawWith h p s) F = mean (lawWith h' p s) F := by
  have z1 : ∀ (p : Prog Q R α) s, Inv s → Dead s → mean (lawWith h p s) F = 0 := fun p s hs hd =>
    mean_lawWith_of_dead (fun x t ht hdt r hr => ⟨(inv x t ht).1 r hr, (stays x t ht hdt).1 r hr⟩) hF p hs hd
  have z2 : ∀ (p : Prog Q R α) s, Inv s → Dead s → mean (lawWith h' p s) F = 0 := fun p s hs hd =>
    mean_lawWith_of_dead (fun x t ht hdt r hr => ⟨(inv x t ht).2 r hr, (stays x t ht hdt).2 r hr⟩) hF p hs hd
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih =>
    show mean (l.bind fun b => lawWith h (k b) s) F = mean (l.bind fun b => lawWith h' (k b) s) F
    rw [mean_bind, mean_bind]
    exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    by_cases hd : Dead s
    · rw [z1 _ s hs hd, z2 _ s hs hd]
    show mean ((h x s).bind fun r => lawWith h (k r.1) r.2) F = mean ((h' x s).bind fun r => lawWith h' (k r.1) r.2) F
    rw [mean_bind, mean_bind]
    unfold mean
    refine tsum_congr fun r => ?_
    dsimp only
    by_cases hr : Dead r.2
    · have e1 : h x s r * ∑' y, lawWith h (k r.1) r.2 y * F y = 0 := by
        by_cases m : r ∈ (h x s).support
        · have := z1 (k r.1) r.2 ((inv x s hs).1 r m) hr
          unfold mean at this; rw [this, mul_zero]
        · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul]
      have e2 : h' x s r * ∑' y, lawWith h' (k r.1) r.2 y * F y = 0 := by
        by_cases m : r ∈ (h' x s).support
        · have := z2 (k r.1) r.2 ((inv x s hs).2 r m) hr
          unfold mean at this; rw [this, mul_zero]
        · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul]
      rw [e1, e2]
    · rw [← agree x s hs hd r hr]
      by_cases m : r ∈ (h x s).support
      · have := ih r.1 ((inv x s hs).1 r m)
        unfold mean at this; rw [this]
      · rw [(PMF.apply_eq_zero_iff _ _).2 m, zero_mul, zero_mul]

/-- **A value that one step reads.** A family of hosts, indexed by a value `b`, that agree once a step has used `b`. At the
step that uses it, the mixture over `b` is the answer of a host `hm`, and the run moves to states where `b` is used. Then
drawing `b` at the start of the run is drawing it at that step. -/
theorem lawWith_mix (ν : PMF β) {hb : β → (x : Q) → σ → PMF (R x × σ)} {hm : (x : Q) → σ → PMF (R x × σ)}
    {Used : σ → Prop} (after : ∀ x s b, Used s → hb b x s = hm x s)
    (stays : ∀ x s, Used s → ∀ r ∈ (hm x s).support, Used r.2)
    (before : ∀ x s, ¬ Used s → (∀ b, hb b x s = hm x s) ∨
      (ν.bind (fun b => hb b x s) = hm x s ∧ ∀ b, ∀ r ∈ (hb b x s).support, Used r.2))
    (p : Prog Q R α) (s : σ) : ν.bind (fun b => lawWith (hb b) p s) = lawWith hm p s := by
  have used : ∀ (p : Prog Q R α) s b, Used s → lawWith (hb b) p s = lawWith hm p s := fun p s b hs =>
    lawWith_congr (Inv := Used) (fun x t ht => after x t b ht)
      (fun x t ht r hr => stays x t ht r (by rwa [after x t b ht] at hr)) p hs
  induction p generalizing s with
  | ret a => exact PMF.bind_const _ _
  | draw l k ih =>
    show (ν.bind fun b => l.bind fun c => lawWith (hb b) (k c) s) = l.bind fun c => lawWith hm (k c) s
    rw [PMF.bind_comm]
    exact congrArg l.bind (funext fun c => ih c s)
  | ask x k ih =>
    by_cases hu : Used s
    · rw [show (fun b => lawWith (hb b) (Prog.ask x k) s) = fun _ => lawWith hm (Prog.ask x k) s from
        funext fun b => used _ s b hu]
      exact PMF.bind_const _ _
    show (ν.bind fun b => (hb b x s).bind fun r => lawWith (hb b) (k r.1) r.2) =
      (hm x s).bind fun r => lawWith hm (k r.1) r.2
    rcases before x s hu with e | ⟨e, hr⟩
    · simp only [e]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => ih r.1 r.2)
    · have : (fun b => (hb b x s).bind fun r => lawWith (hb b) (k r.1) r.2) =
          fun b => (hb b x s).bind fun r => lawWith hm (k r.1) r.2 :=
        funext fun b => bind_congr_support _ fun r m => used _ r.2 b (hr b r m)
      rw [this, ← PMF.bind_bind, e]
end Nunatak
