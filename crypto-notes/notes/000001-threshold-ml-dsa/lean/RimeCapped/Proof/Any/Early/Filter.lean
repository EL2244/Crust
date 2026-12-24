import RimeCapped.Proof.Early.Filter
/-! # A host with hidden cells whose steps show more than their replies

A step reads one cell and gives an observation. The observation fixes the reply and the next public state. -/
noncomputable section
namespace RimeCapped.Any
open Classical Finset Function Common Early
open scoped ENNReal
variable {Q α β σ τ ι I : Type} {R O : Q → Type}

/-- A host may be read through a map of states that commutes with its answers on an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ) {Inv : σ → Prop}
    (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s)) (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    (p : Prog Q R α) {s : σ} (hs : Inv s) : (lawWith h p s).map Prod.fst = (lawWith h' p (abs s)).map Prod.fst := by
  induction p generalizing s with
  | ret a => simp [lawWith, PMF.pure_map]
  | draw l k ih => simp only [lawWith, PMF.map_bind, ih _ hs]
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)

variable (touch : Q → τ → ι) (obs : (x : Q) → τ → β → PMF (O x × β)) (fin : (x : Q) → τ → O x → R x × τ)
def veiled (x : Q) (u : τ × (ι → β)) : PMF (R x × τ × (ι → β)) :=
  (obs x u.1 (u.2 (touch x u.1))).map fun r => ((fin x u.1 r.1).1, (fin x u.1 r.1).2, update u.2 (touch x u.1) r.2)
def between (x : Q) (u : τ × (ι → PMF β)) : PMF (R x × τ × (ι → PMF β)) :=
  ((joint touch obs x u).map Prod.fst).map fun a => ((fin x u.1 a).1, updated touch obs (fun x t a => (fin x t a).2) x u a)
theorem veiled_eq_between [Fintype ι] (p : Prog Q R α) (t : τ) (P : ι → PMF β) :
    ((indep P).bind fun s => (lawWith (veiled touch obs fin) p (t, s)).map Prod.fst) =
      (lawWith (between touch obs fin) p (t, P)).map Prod.fst := by
  have := cells Q α (τ × (ι → PMF β)) ι β R (fun x u => touch x u.1)
    (fun x u b => (obs x u.1 b).map fun r => ((fin x u.1 r.1).1, updated touch obs (fun x t a => (fin x t a).2) x u r.1, r.2))
    (between touch obs fin) (·.2) (fun _ => True)
    (fun x u _ => by
      have e := congrArg (PMF.map fun r => ((fin x u.1 r.1).1, updated touch obs (fun x t a => (fin x t a).2) x u r.1, r.2))
        (bind_after (joint touch obs x u))
      rw [between, PMF.bind_map, ← PMF.map_bind]
      refine e.symm.trans ?_
      rw [PMF.map_bind]
      exact congrArg _ (funext fun a => by simp [PMF.map_comp, updated, comp_def]))
    (fun x u _ r hr => ⟨trivial, fun i hi => by
      obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      exact update_of_ne hi _ _⟩) p (t, P) trivial
  rw [← this, PMF.map_bind]
  refine congrArg _ (funext fun s => ?_)
  rw [← lawWith_abs (fun u : (τ × (ι → PMF β)) × (ι → β) => (u.1.1, u.2)) (h' := veiled touch obs fin) _ p ((t, P), s), PMF.map_comp,
    PMF.map_comp]
  · rfl
  · exact fun x u => by simp [veiled, PMF.map_comp, updated, comp_def]
/-- The host with hidden cells against a host that draws its observations from late on the same public states. -/
theorem beneath_veiled [Fintype ι] (late : (x : Q) → τ → PMF (O x)) {K E : I → ℝ≥0∞} {Inv : I → τ × (ι → PMF β) → Prop} (one : ∀ i, 1 ≤ K i)
    (step : ∀ x u i, Inv i u → ∃ k ε i', k * K i' ≤ K i ∧ ε + E i' ≤ E i ∧ Beneath k ε ((joint touch obs x u).map Prod.fst) (late x u.1) ∧
      ∀ a ∈ ((joint touch obs x u).map Prod.fst).support, Inv i' (updated touch obs (fun x t a => (fin x t a).2) x u a))
    (p : Prog Q R α) (t : τ) (P : ι → PMF β) (i : I) (hi : Inv i (t, P)) :
    Beneath (K i) (E i) ((indep P).bind fun s => (lawWith (veiled touch obs fin) p (t, s)).map Prod.fst)
      ((lawWith (fun x t => (late x t).map (fin x t)) p t).map Prod.fst) := by
  rw [veiled_eq_between]
  refine beneath_run (Inv := Inv) Prod.fst one (fun x u i hi => ?_) p (t, P) i hi
  obtain ⟨k, ε, i', hK, hE, near, keep⟩ := step x u i hi
  refine ⟨k, ε, i', hK, hE, ?_, fun r hr => ?_⟩
  · rw [between, PMF.map_comp]; exact near.map _
  · obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact keep a ha
end RimeCapped.Any
