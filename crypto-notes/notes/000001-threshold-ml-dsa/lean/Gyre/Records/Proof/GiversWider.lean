import Gyre.Records.Proof.GiversTop
/-! # The mark does not change the run -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical Function
open Gyre.Engine (Setup Suite)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {α : Type}
  (a : Prop) (g : (x : In p π) → x.Out) (z : Seeds p.N π)

/-- Code on the real or the ideal service, with the oracle left open. -/
def inner (b : Book p.N π) (c : Code p π α) : One p π (α × Book p.N π) := c.serve (fun
  | .inl x, b => service p.C a a z x b
  | .inr x, b => (·, b) <$> call x) b
theorem keeps_inner (c : Code p π α) (T b) (φ : α → ℝ≥0∞) :
    mean (Env.closed.law ((c.serve (keeps In.law) T).serve (service p.C a a z) b)) (fun r => φ r.1.1) =
      mean (lawWith (ro In.law) (inner a z b c) T) fun r => φ r.1.1 := by
  induction c generalizing T b with
  | ret y => exact (by rw [show (Prog.serve (keeps In.law) (Prog.ret y) T).serve (service p.C a a z) b = pure ((y, T), b)
      from rfl, Env.law_pure]; simp [inner, Prog.serve, lawWith])
  | draw l k ih =>
    have := Env.law_sample_seq Env.closed l fun y => ((k y).serve (keeps In.law) T).serve (service p.C a a z) b
    rw [show (Prog.serve (keeps In.law) (Prog.draw l k) T).serve (service p.C a a z) b = sample l >>= _ from rfl, this]
    simp only [mean_bind, ih]
    exact (mean_bind _ _ _).symm
  | ask x k ih =>
    rw [show Prog.ask x k = call x >>= k from rfl, inner]
    simp only [serve_seq, serve_call]
    rw [mean_lawWith_seq]
    cases x with
    | inl x =>
      simp only [keeps, serve_map, serve_call, bind_map_left]
      rw [service_shut (Q := In p π), lawWith_closed, mean_map, Env.mean_law, Env.mean_law]
      refine mean_congr _ fun _ _ => ?_
      rw [mean_lawWith_seq]
      refine mean_congr _ fun r _ => ?_
      have := ih r.1.1 T r.1.2
      rw [Env.mean_law] at this
      simp only [Env.closed, Env.fixed, inner, mean_pure] at this ⊢
      exact this
    | inr x =>
      rw [mean_lawWith_map, lawWith_call]
      cases h : T x with
      | some v => simp only [keeps, h, ro_some _ h, mean_pure, serve_pure, pure_bind]; exact ih v T b
      | none =>
        simp only [keeps, h, ro_none _ h, mean_map, serve_map, serve_sample, bind_map_left, Env.law_sample_seq, mean_bind]
        exact mean_congr _ fun v _ => ih v _ b
/-- The service beside a whole table. -/
def beside : (x : Service p.N π ⊕ In p π) → Book p.N π → PMF (Two Service.Reply In.Out x × Book p.N π)
  | .inl x, b => Env.closed.law (service p.C a a z x b) | .inr x, b => .pure (g x, b)
theorem fixed_inner (c : Code p π α) (b) : fixed g (inner a z b c) = lawWith (beside a g z) c b := by
  refine (fixed_serve _ _ c b).trans (congrArg (lawWith · c b) ?_)
  funext x b
  cases x with
  | inl x => exact (congrArg _ (service_shut _ _ _ z x b)).trans (fixed_closed _ _)
  | inr x => rfl
theorem misread_still (s : State p π) (x b) : ∀ r ∈ (lawWith (beside a g z) (misread enc s x) b).support, r.2 = b := fun r h => by
  have idl : Path idle (fun _ _ => True) (fun _ => True) (misread enc s x) := by
    unfold misread; split
    exacts [Path.map (idle_arrive ..) fun _ _ => trivial, trivial]
  refine (Path.holds (Inv := (· = b)) (fun c u ok e r hr => ⟨trivial, ?_⟩) idl rfl _ h).2
  subst e
  rcases c with c | c
  · refine Reader.closed_support (P := fun r : _ × Book p.N π => r.2 = u) ?_ hr
    cases c <;> first | exact ok.elim | simp only [service, serveWith]
    exacts [rfl, lv_map _ fun _ => rfl]
  · cases (PMF.mem_support_pure_iff ..).1 hr; rfl
theorem beside_abs (x) (u : (State p π × Prop) × Book p.N π) :
    (under (beside a g z) (marked enc Γ H E) x u).map (fun r => (r.1, r.2.1.1, r.2.2)) = under (beside a g z) (answer enc Γ H E) x (u.1.1, u.2) := by
  refine ext_mean fun φ => ?_
  simp only [under, marked, mean_map, mean_lawWith_seq, mean_lawWith_map]
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ _)
  rw [misread_still a g z _ _ _ r hr]
theorem wider (Γ : Suite) : Wider Γ := fun p π enc H E 𝒜 NG N a => by
  have e : Records.client enc Γ H E NG N 𝒜 = fun keys => (fun r => Wins H E NG N r.1 r.2) <$>
      aside In.law ((𝒜 keys).serve (answer enc Γ H E) ⟨[], [], [], []⟩) := by
    funext keys
    rw [← bind_pure_comp]
    refine congrArg (_ >>= ·) (funext fun r => ?_)
    obtain ⟨P, hP⟩ := accepts_pure H (.of (r.1.1.bare.key.1, E r.1.1.bare.key.1) r.1.1.bare.key.2) r.1.2.1 r.1.2.2
    simp only [Wins, hP, Keyed.closed, via_pure, pure_bind, Env.Pr, Env.law_pure]
    congr 2
    by_cases h : P <;> simp [h]
  have l {α : Type} (c : Prog Empty Keyed.Nil α) : dist c = Env.closed.law c := (Env.law_fixed _ _).symm
  simp only [chance, e, client_eq, aside, pr_closed, dist_bind, mean_bind, serve_map, Functor.map_map, dist_map, mean_map]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun z _ => ?_)
  rw [l, l, keeps_inner a z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π => ind (Wins H E NG N y.1 y.2),
    keeps_inner a z _ _ _ fun y : (Label p π × Bytes × Sig) × State p π × Prop => ind (Wins H E NG N y.1 y.2.1 ∨ y.2.1.Disagree Γ H E ∨ y.2.2)]
  have (x : In p π) : Countable x.Out := by cases x <;> infer_instance
  have := lazy_le_of_fixed In.law (inner a z .empty ((𝒜 z.public).serve (answer enc Γ H E) ⟨[], [], [], []⟩))
    (inner a z .empty ((𝒜 z.public).serve (marked enc Γ H E) (⟨[], [], [], []⟩, False))) (fun r => ind (Wins H E NG N r.1.1 r.1.2))
    (fun r => ind (Wins H E NG N r.1.1 r.1.2.1 ∨ r.1.2.1.Disagree Γ H E ∨ r.1.2.2)) fun g => by
      rw [fixed_inner, fixed_inner, mean_lawWith_serve, mean_lawWith_serve,
        ← lawWith_abs (fun u : (State p π × Prop) × Book p.N π => (u.1.1, u.2)) (beside_abs a g z) _ ((⟨[], [], [], []⟩, False), .empty), mean_map]
      exact mean_mono _ fun r _ => ind_mono Or.inl
  rwa [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map] at this
end Gyre.Records.Givers
