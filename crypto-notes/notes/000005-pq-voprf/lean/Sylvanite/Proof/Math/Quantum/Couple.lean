import Sylvanite.Proof.Math.Quantum.OmuDefs
import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Spec.Lemmas.Eqns.Spec.Quantum
/-! One quantum program against two classical challengers that agree until a flag is raised. -/
open ENNReal
namespace Sylvanite.Quantum
open Suite (under inProg)
open Sylvanite.Comp hiding pure
variable {Q Y Y₁ Y₂ σ σ' τ τ' α β : Type} {R : Q → Type} {RY : Y → Type} {R₁ : Y₁ → Type}
  {R₂ : Y₂ → Type} [DecidableEq Q] [∀ q, Nonempty (R q)] {M : Reg Q}

/-- The calls of the program, answered by the challenger `k` over the oracle `g`. -/
noncomputable def world (hash : ∀ q, Comp Y₁ R₁ (R q)) (k : ∀ y, σ → Comp Y₁ R₁ (RY y × σ))
    (g : ∀ y, τ → PMF (R₁ y × τ)) :
    ∀ x : Op R M ⊕ Y, Ket M.W × σ × τ → PMF (SumR OpR RY x × Ket M.W × σ × τ)
  | .inl (.act I), s => (I.born s.1).map fun o => (o.1, o.2, s.2)
  | .inl (.query q), s => ((readAll hash M.D.toList).run g s.2.2).map fun o =>
      ((), s.1.perm (q.σ o.1), s.2.1, o.2)
  | .inr y, s => ((k y s.2.1).run g s.2.2).map fun o => (o.1.1, s.1, o.1.2, o.2)

theorem inProg_step (hash : ∀ q, Comp Y₁ R₁ (R q)) (p : Comp Y₁ R₁ α) (ψ : Ket M.W) :
    (inProg (M := M) p).sim (step hash) ψ = (·, ψ) <$> p := by
  induction p with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem run_under (hash : ∀ q, Comp Y₁ R₁ (R q)) (k : ∀ y, σ → Comp Y₁ R₁ (RY y × σ))
    (g : ∀ y, τ → PMF (R₁ y × τ)) (A : Prog R M Y RY α) (f : α × σ → Comp Y₁ R₁ β) (s ψ t) :
    (Prod.fst <$> (A.sim (under k) s >>= fun o => inProg (f o)).sim (step hash) ψ).run g t =
      (A.run (world hash k g) (ψ, s, t)).bind fun o => (f (o.1, o.2.2.1)).run g o.2.2.2 := by
  induction A generalizing s ψ t with
  | pure a => simp [inProg_step]
  | sample p c ih => simp only [sim_sample, sample_bind, map_def, run_sample, PMF.bind_bind] at ih ⊢; simp only [ih]
  | query x c ih =>
    simp only [sim_query, bind_assoc, sim_bind, map_bind, run_bind, run_query, PMF.bind_bind] at ih ⊢
    rcases x with (I | q) | y
    · simp [under, step, world, ← ih, PMF.bind_map, Function.comp_def]
    · simp [under, step, world, ← ih, PMF.bind_map, Function.comp_def]
    · simp [under, world, ← ih, PMF.bind_map, Function.comp_def, inProg_step]

theorem run_den_under (hash : ∀ q, Comp Y₁ R₁ (R q)) (k : ∀ y, σ → Comp Y₁ R₁ (RY y × σ))
    (g : ∀ y, τ → PMF (R₁ y × τ)) (A : Prog R M Y RY α) (f : α × σ → Comp Y₁ R₁ β) (s t) :
    (den hash (A.sim (under k) s >>= fun o => inProg (f o))).run g t =
      (A.run (world hash k g) (M.init, s, t)).bind fun o => (f (o.1, o.2.2.1)).run g o.2.2.2 :=
  run_under ..

variable {hash : ∀ q, Comp Y₁ R₁ (R q)} {k : ∀ y, σ → Comp Y₁ R₁ (RY y × σ)}
  {g : ∀ y, τ → PMF (R₁ y × τ)} {hash' : ∀ q, Comp Y₂ R₂ (R q)}
  {k' : ∀ y, σ' → Comp Y₂ R₂ (RY y × σ')} {g' : ∀ y, τ' → PMF (R₂ y × τ')}

theorem readAll_lift (Φ : τ → τ' → Prop) (hh : ∀ q t t', Φ t t' →
    Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0 ((hash q).run g t) ((hash' q).run g' t'))
    (l : List Q) {t t'} (h : Φ t t') : Lift (fun o o' => o.1 = o'.1 ∧ Φ o.2 o'.2) 0
      ((readAll hash l).run g t) ((readAll hash' l).run g' t') := by
  induction l generalizing t t' with
  | nil => exact Lift.pure ⟨rfl, h⟩
  | cons q l ih =>
    simp only [readAll, run_bind]
    rw [← add_zero 0]
    refine (hh q t t' h).bind ?_
    rintro ⟨r, u⟩ - ⟨r', u'⟩ - ⟨rfl, e⟩
    rw [← add_zero 0]
    refine (ih e).bind ?_
    rintro ⟨H, v⟩ - ⟨H', v'⟩ - ⟨rfl, e⟩
    exact Lift.pure ⟨rfl, e⟩

theorem world_lift (v : Y → ℕ) (Φ : ℕ → σ × τ → σ' × τ' → Prop) (bad : τ' → Prop)
    (hb : ∀ y t, bad t → ∀ o ∈ (g' y t).support, bad o.2)
    (hh : ∀ m s s' q t t', Φ m (s, t) (s', t') →
      Lift (fun o o' => o.1 = o'.1 ∧ Φ m (s, o.2) (s', o'.2)) 0
        ((hash q).run g t) ((hash' q).run g' t'))
    (hk : ∀ y m s s', Φ (v y + m) s s' →
      Lift (fun o o' => bad o'.2 ∨ o.1.1 = o'.1.1 ∧ Φ m (o.1.2, o.2) (o'.1.2, o'.2)) 0
        ((k y s.1).run g s.2) ((k' y s'.1).run g' s'.2))
    {A : Prog R M Y RY α} {n : ℕ} (hA : A.Cost (weight 0 v) n) {s s'} (h : Φ n s s') (ψ) :
    Lift (fun o o' => bad o'.2.2.2 ∨ o.1 = o'.1 ∧ ∃ m, Φ m o.2.2 o'.2.2) 0
      (A.run (world hash k g) (ψ, s)) (A.run (world hash' k' g') (ψ, s')) := by
  have := run_lift_bad (w := fun _ => 0) (ε := 0) (h := world hash k g) (h' := world hash' k' g')
    (fun m a b => a.1 = b.1 ∧ Φ m a.2 b.2) (fun _ => False) (fun b => bad b.2.2) (by simp)
    (by
      rintro ((I | q) | y) t e o ho <;>
        simp only [world, PMF.support_map, Set.mem_image] at ho <;> obtain ⟨u, hu, rfl⟩ := ho
      exacts [e, run_inv g' bad hb _ _ e u hu, run_inv g' bad hb _ _ e u hu])
    (by
      rintro ((I | q) | y) m ⟨ψ, s, t⟩ ⟨_, s', t'⟩ ⟨rfl, e⟩ - - <;>
        simp only [world, mul_zero, weight, zero_add] at e ⊢
      · exact Lift.of_map _ _ _ fun c _ => .inr (.inr ⟨rfl, rfl, e⟩)
      · refine Lift.map_iff ((readAll_lift (fun t t' => Φ m (s, t) (s', t')) (hh m s s') _ e).mono
          ?_ le_rfl)
        rintro ⟨H, u⟩ ⟨_, u'⟩ ⟨rfl, e⟩
        exact .inr (.inr ⟨trivial, rfl, e⟩)
      · exact Lift.map_iff ((hk y m (s, t) (s', t') e).mono
          (fun a b e => .inr (e.imp id fun e => ⟨e.1, rfl, e.2⟩)) le_rfl))
    (Cost.zero A) hA (s := (ψ, s)) (t := (ψ, s')) ⟨rfl, h⟩
  refine this.mono ?_ (by simp)
  rintro a b (e | e | ⟨e, m, -, e'⟩)
  exacts [e.elim, .inl e, .inr ⟨e, m, e'⟩]

end Sylvanite.Quantum
