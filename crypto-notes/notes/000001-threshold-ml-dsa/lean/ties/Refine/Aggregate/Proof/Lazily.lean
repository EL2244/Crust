import Refine.Aggregate.Proof.Ahead

noncomputable section
namespace Refine.Aggregate
open Classical Common

variable {Q Q' K V σ α : Type} {A : Q → Type} {R' : Q' → Type}

/-- A host that computes its answer by q and its next state by next. -/
def stepping (q : (x : Q) → σ → Prog Q' R' (A x)) (next : (x : Q) → σ → A x → σ) (x : Q) (s : σ) : Prog Q' R' (A x × σ) :=
  q x s >>= fun y => pure (y, next x s y)

theorem serve_stepping (q : (x : Q) → σ → Prog Q' R' (A x)) (next : (x : Q) → σ → A x → σ) (x : Q) (n : A x → Prog Q A α)
    (s : σ) : (Prog.ask x n).serve (stepping q next) s = q x s >>= fun y => (n y).serve (stepping q next) (next x s y) := by
  show (stepping q next x s >>= fun r => (n r.1).serve (stepping q next) r.2) = _
  simp only [stepping, bind_assoc, pure_bind]

variable [Fintype K] [Fintype V] [Nonempty V] {q₀ : (x : Q) → σ → Prog Q' R' (A x)}
  {q : (K → V) → (x : Q) → σ → Prog Q' R' (A x)} {next : (x : Q) → σ → A x → σ} {used : σ → K → Prop}
  (mono : ∀ x s y k, used s k → used (next x s y) k)
  (step : ∀ x s, (∀ t, q t x s = q₀ x s) ∨ ∃ k g, ¬ used s k ∧ q₀ x s = sample (unif V) >>= g ∧
    (∀ t, q t x s = g (t k)) ∧ ∀ y, used (next x s y) k)
include mono step

omit [Fintype K] in
theorem serve_stale (t : K → V) (k : K) (v : V) (p : Prog Q A α) (s : σ) (h : used s k) :
    p.serve (stepping (q (Function.update t k v)) next) s = p.serve (stepping (q t) next) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l n ih => exact congrArg (Prog.draw l) (funext fun b => ih b s h)
  | ask x n ih =>
    rw [serve_stepping, serve_stepping]
    refine congrArg₂ (· >>= ·) ?_ (funext fun y => ih y _ (mono x s y k h))
    rcases step x s with e | ⟨k', g, hk, -, e, -⟩
    · rw [e, e]
    · rw [e, e, Function.update_of_ne fun c : k' = k => hk (c ▸ h)]

/-- A host that draws a value at the first use of each key has the law of the host that reads a uniform table. -/
theorem lazily (p : Prog Q A α) (s : σ) : (p.serve (stepping q₀ next) s).Same
    (sample (unif (K → V)) >>= fun t => p.serve (stepping (q t) next) s) := by
  induction p generalizing s with
  | ret a => exact (Prog.Same.sample_const _ _).symm
  | draw l n ih =>
    exact (Prog.Same.right (sample l) fun b => ih b s).trans
      (Prog.Same.sample_swap l _ fun b t => (n b).serve (stepping (q t) next) s)
  | ask x n ih =>
    simp only [serve_stepping]
    refine (Prog.Same.right _ fun y => ih y (next x s y)).trans ?_
    rcases step x s with e | ⟨k, g, -, e₀, e, hu⟩
    · simp only [e]
      exact (Prog.Same.sample_comm _ _ fun t y => (n y).serve (stepping (q t) next) (next x s y)).symm
    · simp only [e, e₀, bind_assoc]
      refine Prog.Same.trans ?_ (redraw k fun t => g (t k) >>= fun y => (n y).serve (stepping (q t) next) (next x s y))
      refine Prog.Same.right _ fun v => ?_
      simp only [Function.update_self, serve_stale mono step _ k v _ _ (hu _)]
      exact (Prog.Same.sample_comm _ _ fun t y => (n y).serve (stepping (q t) next) (next x s y)).symm

omit mono step

section
open _root_.Aggregate Aggregate.Form
variable {Γ : Scheme} {Place : Type} [Fintype Place] {D : DigestScheme Place} {F : Form Γ D} {U : ℕ}

/-- The salt that a registration looks up. -/
def found (v : F.View U) (l : F.List') : Option F.Salt := if F.hashed l then v.lists.lookup l else none

theorem host_register (sk : Fin U → Γ.SK) (sign : Fin U → Bytes → Closed (Option Γ.Sig)) (salt : F.List' → Closed F.Salt)
    (l : F.List') (v : F.View U) : host sk sign salt (.register l) v = (found v l).elim
      (salt l >>= fun s => pure (s, { v with lists := (l, s) :: v.lists })) fun s => pure (s, v) := by
  unfold found
  simp only [host]
  split <;> simp only [*, Option.elim] <;> rfl

theorem found_cons (v : F.View U) (l l' : F.List') (s : F.Salt) (h : F.hashed l') :
    found { v with lists := (l, s) :: v.lists } l' = if l = l' then some s else found v l' := by
  simp only [found, if_pos h, List.lookup_cons]
  by_cases c : l = l'
  · simp [c]
  · rw [if_neg c, beq_false_of_ne fun d => c d.symm]

theorem found_mem {v : F.View U} {l : F.List'} {s : F.Salt} (h : found v l = some s) : (l, s) ∈ v.lists := by
  unfold found at h
  split at h
  · generalize v.lists = L at h
    induction L with
    | nil => cases h
    | cons a L ih =>
      rw [List.lookup_cons] at h
      split at h
      · rename_i c
        cases h
        rw [eq_of_beq c]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)
  · cases h
end

end Refine.Aggregate
