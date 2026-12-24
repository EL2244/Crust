import Sylvanite.Spec.Lemmas.Math.Quantum.Local
/-!
A quantum adversary against `H = Φ H₁ H₂` is a quantum adversary against `H₁` that samples `H₂`
itself, with one query for one query.
-/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp Final
variable {Q Q₁ Q₂ G : Type} {R : Q → Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RG : G → Type}
  {α σ : Type}

/-- Each value of `Φ H₁ H₂` depends on at most one value of `H₁` and finitely many of `H₂`, and
`link` computes it. -/
structure Local (R : Q → Type) (R₁ : Q₁ → Type) (R₂ : Q₂ → Type) where
  Φ : (∀ q, R₁ q) → (∀ q, R₂ q) → ∀ q, R q
  link : ∀ q, Comp (Q₁ ⊕ Q₂) (SumR R₁ R₂) (R q)
  link_eval : ∀ H₁ H₂ q, (link q).eval (joinH H₁ H₂) = PMF.pure (Φ H₁ H₂ q)
  link_cost : ∀ q, (link q).Cost (Sum.elim (fun _ => 1) fun _ => 0) 1
  src : Q → Option Q₁
  side : Q → Finset Q₂
  dep : ∀ q H₁ H₁' H₂ H₂', (∀ x, src q = some x → H₁ x = H₁' x) → (∀ y ∈ side q, H₂ y = H₂' y) →
    Φ H₁ H₂ q = Φ H₁' H₂' q

variable [DecidableEq Q₁] [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)]

namespace Local
variable (S : Local R R₁ R₂) {M : Reg Q}

/-- The same register over `Q₁`. -/
@[reducible] def reg (M : Reg Q) : Reg Q₁ where
  W := M.W
  D := M.D.biUnion fun q => (S.src q).toFinset
  init := M.init

def query (q : Query R M) (H₂ : ∀ q, R₂ q) : Query R₁ (S.reg M) where
  at' w := (q.at' w).bind S.src
  σ H₁ := q.σ (S.Φ H₁ H₂)
  dom w x h := by
    obtain ⟨c, e, e'⟩ := Option.bind_eq_some_iff.1 h
    exact Finset.mem_biUnion.2 ⟨c, q.dom w c e, by simp [e']⟩
  reads H H' w h := q.reads _ _ w fun c e =>
    S.dep c _ _ _ _ (fun x ex => h x (by simp [e, ex])) fun _ _ => rfl
  keeps H w := by rw [q.keeps]

/-- A classical query, with `H₂` in a lazily sampled table. -/
noncomputable def cl (q : Q) (L : Log Q₂ R₂) : Comp Q₁ R₁ (R q × Log Q₂ R₂) :=
  (S.link q).sim (keepL (ro (unif R₂))) L

/-- An operation on the register. A query first fills the table where it may be read. -/
noncomputable def op : ∀ o : Op R M, Log Q₂ R₂ → Prog R₁ (S.reg M) Q₁ R₁ (OpR o × Log Q₂ R₂)
  | .act I, L => (·, L) <$> ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.act I))
  | .query q, L => .sample ((readAll ask (M.D.biUnion S.side).toList).run (ro (unif R₂)) L) fun o =>
      (·, o.2) <$> ask (Q := Op R₁ (S.reg M) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.query (S.query q o.1)))

noncomputable def step : ∀ x : Op R M ⊕ Q, Log Q₂ R₂ →
    Prog R₁ (S.reg M) Q₁ R₁ (SumR OpR R x × Log Q₂ R₂)
  | .inl o, L => S.op o L
  | .inr q, L => liftR (S.cl q L)

noncomputable def advStep : ∀ x : (Op R M ⊕ Q) ⊕ G, Log Q₂ R₂ →
    Comp ((Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) (SumR (SumR OpR R₁) RG) (SumR (SumR OpR R) RG x × Log Q₂ R₂)
  | .inl x, L => liftL (S.step x L)
  | .inr g, L => (·, L) <$> ask (Q := (Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) (R := SumR (SumR OpR R₁) RG) (.inr g)

/-- The translation of an adversary; game calls pass through. -/
noncomputable def adv (A : Comp ((Op R M ⊕ Q) ⊕ G) (SumR (SumR OpR R) RG) α)
    (L : Log Q₂ R₂ := []) : Comp ((Op R₁ (S.reg M) ⊕ Q₁) ⊕ G) (SumR (SumR OpR R₁) RG) α :=
  Prod.fst <$> A.sim S.advStep L

end Local

namespace Local
variable (S : Local R R₁ R₂) [DecidableEq Q] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₁ q)]
variable [∀ q, Fintype (R q)] [∀ q, Fintype (R₁ q)]

/-- `Φ H₁ H₂` is a random function when `H₁` is and `H₂` extends the table `L₂`. -/
def Law (L₂ : Log Q₂ R₂ := []) : Prop := ∀ (α : Type) (c : Comp Q R α),
  ((c.subst S.link).run (prodH (ro (unif R₁)) (ro (unif R₂))) ([], L₂)).map Prod.fst =
    Sylvanite.out (unif R) c []

end Local
end Sylvanite.Quantum
