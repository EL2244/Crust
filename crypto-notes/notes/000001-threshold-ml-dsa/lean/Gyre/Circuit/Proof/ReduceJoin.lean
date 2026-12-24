import Gyre.Circuit.Proof.ReduceSwap
/-! # Both games as runs under the kernel step -/
noncomputable section
namespace Gyre.Circuit.Reduce
open Common hiding law
open Classical Gyre.Online
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
variable {σ α ρ Q : Type} {len : ℕ} {R : Q → Type}
attribute [local irreducible] Circ.run List.ofFn

/-- The runs of a preparation. -/
def runs (A : Tp len → Circ Fq (Option ρ)) : Runs len ρ := fun τ => (A τ).run
theorem law_serve (h : (x : Q) → σ → Closed (R x × σ)) (p : Prog Q R α) (s : σ) :
    law (p.serve h s) = lawWith (fun x s => law (h x s)) p s := by
  induction p generalizing s with
  | ret a => exact law_ret _
  | draw κ k ih => exact (law_draw _ _).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih => exact (law_bind' _ _).trans (congrArg _ (funext fun r => ih r.1 r.2))
theorem respond_message (A : Tp len → Circ Fq (Option ρ)) (sign : ρ → Bytes → σ → Prog Q R (List (List Fq) × σ)) (i : ℕ) (m : Bytes)
    (as : List (Attempt len)) (t : σ) : respond A sign (.message i m) (as, t) = (readyAt (runs A) as i).elim (pure ([], as, t))
      fun r => (fun x => ([], as.set i (.after x.1), x.2)) <$> sign r m t := by
  simp only [respond, readyAt]
  rcases as[i]? with _ | ⟨τ, n⟩ | _ | _
  · rfl
  · unfold ready runs
    simp only
    rcases (A τ).run with ⟨o, _ | r⟩
    · simp
    · by_cases h : o.length ≤ n <;> simp [h]
  · rfl
  · rfl
/-- A family of calls that the answers of the box game make, served by a closed host g. -/
theorem respond_serve (A : Tp len → Circ Fq (Option ρ)) (sign : ρ → Bytes → Unit → Prog Q R (List (List Fq) × Unit))
    (g : (x : Q) → σ → Closed (R x × σ)) (x : Call) (as : List (Attempt len)) (t : σ) :
    law ((respond A sign x (as, ())).serve g t) =
      (step (runs A) (fun r m t => (law ((sign r m ()).serve g t)).map fun y => (y.1.1, y.2)) x (as, t)).map
        fun r => ((r.1, r.2.1, ()), r.2.2) := by
  cases x with
  | start =>
    simp only [step, PMF.map_comp]
    exact (law_draw _ _).trans (congrArg _ (funext fun τ => law_ret _))
  | step i =>
    simp only [step, PMF.pure_map, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | (_ | ⟨o, rest⟩) | _ <;> exact law_ret _
  | message i m =>
    rw [respond_message]
    simp only [step]
    cases readyAt (runs A) as i with
    | none => simp only [Option.elim, PMF.pure_map]; exact law_ret _
    | some r =>
      simp only [Option.elim, PMF.map_comp]
      rw [Law.map_eq, Law.serve_bind, law_bind']
      exact congrArg _ (funext fun y => law_ret _)
  | disclose i =>
    simp only [step, PMF.pure_map, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | _ | _ <;> exact law_ret _
theorem respond_law (A : Tp len → Circ Fq (Option ρ)) (sign : ρ → Bytes → σ → Closed (List (List Fq) × σ)) (x : Call) (s : St len σ) :
    law (respond A sign x s) = step (runs A) (fun r m t => law (sign r m t)) x s := by
  obtain ⟨as, t⟩ := s
  cases x with
  | start => exact (law_map _ _).trans (by rw [law_sample]; rfl)
  | step i =>
    simp only [step, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | (_ | ⟨o, rest⟩) | _ <;> exact law_ret _
  | message i m =>
    rw [respond_message]
    simp only [step]
    cases readyAt (runs A) as i with
    | none => exact law_ret _
    | some r => exact law_map _ _
  | disclose i =>
    simp only [step, respond]
    rcases as[i]? with _ | ⟨τ, n⟩ | _ | _ <;> exact law_ret _
theorem serve_serve (A : Tp len → Circ Fq (Option ρ)) (sign : ρ → Bytes → Unit → Prog Q R (List (List Fq) × Unit))
    (g : (x : Q) → σ → Closed (R x × σ)) (p : Prog Call (fun _ => List Fq) α) (as : List (Attempt len)) (t : σ) :
    law ((p.serve (respond A sign) (as, ())).serve g t) =
      (lawWith (step (runs A) fun r m t => (law ((sign r m ()).serve g t)).map fun y => (y.1.1, y.2)) p (as, t)).map
        fun r => ((r.1, r.2.1, ()), r.2.2) := by
  induction p generalizing as t with
  | ret a => simp only [lawWith, PMF.pure_map]; exact law_ret _
  | draw κ k ih =>
    exact (law_draw _ _).trans ((congrArg _ (funext fun b => ih b as t)).trans (PMF.map_bind _ _ _).symm)
  | ask x k ih =>
    rw [Prog.serve, Law.serve_bind, law_bind', respond_serve, PMF.bind_map, lawWith, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2.1 r.2.2)

/-- A bound on marked calls holds at each larger count. -/
theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {m n : ℕ} (h : p.Calls o m) (hmn : m ≤ n) : p.Calls o n := by
  induction p generalizing m n with
  | ret a => trivial
  | draw κ k ih => exact fun b => ih b (h b) hmn
  | ask x k ih => exact ⟨h.1.trans hmn, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_bind {β : Type} {o : Q → Bool} {p : Prog Q R α} {f : α → Prog Q R β} {m n : ℕ} (h : p.Calls o m)
    (hf : ∀ a, (f a).Calls o n) : (p.bind f).Calls o (m + n) := by
  induction p generalizing m with
  | ret a => exact calls_mono (hf a) (by omega)
  | draw κ k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    refine ⟨h.1.trans (by omega), fun r => ?_⟩
    have := h.1
    exact calls_mono (ih r (h.2 r)) (by omega)
/-- A host that makes a marked call only for a marked call, and at most one, keeps the count. -/
theorem calls_serve {Q' : Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, (h x s).Calls o' (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : p.Calls o n) (s : σ) :
    (p.serve h s).Calls o' n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw κ k ih => exact fun b => ih b (hp b) s
  | ask x k ih =>
    have := hp.1
    exact calls_mono (calls_bind (hh x s) fun r => ih r.1 (hp.2 r.1) r.2) (by omega)
end Gyre.Circuit.Reduce
