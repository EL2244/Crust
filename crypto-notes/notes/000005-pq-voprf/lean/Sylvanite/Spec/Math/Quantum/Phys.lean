import Sylvanite.Spec.Lemmas.Math.Quantum.Phys
/-! Transformers of quantum programs that respect the program's private register, and their
composition. -/
open Matrix
namespace Sylvanite.Quantum
variable {Q Q' Q'' X Y Y' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
  {RX : X → Type} {RY : Y → Type} {RY' : Y' → Type} {M : Reg Q}

/-- Answers the queries and the calls `X` of a program with register `M` by programs on a larger
register that call `Y`. -/
structure Phys (R : Q → Type) (R' : Q' → Type) (M : Reg Q) (X : Type) (RX : X → Type) (Y : Type)
    (RY : Y → Type) where
  Z : Type
  [finZ : Fintype Z] [decZ : DecidableEq Z]
  reg : Reg Q'
  e : reg.W ≃ M.W × Z
  z₀ : Z
  init_eq : ∀ w, reg.init.1 w = if (e w).2 = z₀ then M.init.1 (e w).1 else 0
  σ : Type
  init : σ
  query : Query R M → σ → Prog R' reg Y RY σ
  call : ∀ x : X, σ → Prog R' reg Y RY (RX x × σ)
  query_local : ∀ q s K, (Op.query q).Commutes K → (query q s).Commutes (onLeft e K)
  call_local : ∀ x s K, (call x s).Commutes (onLeft e K)
attribute [instance] Phys.finZ Phys.decZ

namespace Phys
variable (P : Phys R R' M X RX Y RY)

noncomputable def step : ∀ x : Op R M ⊕ X, P.σ → Prog R' P.reg Y RY (SumR OpR RX x × P.σ)
  | .inl (.act I), s => (·, s) <$>
      Comp.ask (Q := Op R' P.reg ⊕ Y) (R := SumR OpR RY) (.inl (.act (I.onLeft P.e)))
  | .inl (.query q), s => ((), ·) <$> P.query q s
  | .inr x, s => P.call x s

theorem sim_local {α : Type} {c : Prog R M X RX α} {K} (h : c.Commutes K) (s : P.σ) :
    Prog.Commutes (onLeft P.e K) (c.sim P.step s) := by
  induction h generalizing s with
  | pure a => exact .pure _
  | call y k _ ih => exact (P.call_local y s K).bind fun o => ih _ _
  | sample p k _ ih => exact .sample p _ fun b => ih b s
  | op o k h _ ih =>
    refine Prog.Commutes.bind ?_ fun o => ih _ _
    cases o with
    | act I => exact (Prog.Commutes.askOp fun i => by
        simp only [Instr.onLeft, onLeft_mul]; rw [h i]).map _
    | query q => exact (P.query_local q s K h).map _

variable (P' : Phys R' R'' P.reg Y RY Y' RY')

/-- The joint register of two transformers. -/
def compE : P'.reg.W ≃ M.W × (P.Z × P'.Z) :=
  (P'.e.trans (P.e.prodCongr (Equiv.refl _))).trans (Equiv.prodAssoc _ _ _)

theorem onLeft_comp (K : Matrix M.W M.W ℂ) :
    onLeft (P.compE P') K = onLeft P'.e (onLeft P.e K) := by
  ext v w
  simp only [onLeft, of_apply, compE, Equiv.trans_apply, Equiv.prodAssoc_apply,
    Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Prod.mk.injEq, ite_and]
  split_ifs <;> rfl

/-- `P`, with its own operations and calls answered by `P'`. -/
noncomputable def comp : Phys R R'' M X RX Y' RY' where
  Z := P.Z × P'.Z
  reg := P'.reg
  e := P.compE P'
  z₀ := (P.z₀, P'.z₀)
  init_eq w := by
    rw [P'.init_eq, P.init_eq]
    simp only [compE, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Prod.mk.injEq, ite_and]
    split_ifs <;> rfl
  σ := P.σ × P'.σ
  init := (P.init, P'.init)
  query q s := (P.query q s.1).sim P'.step s.2
  call x s := (fun o => (o.1.1, o.1.2, o.2)) <$> (P.call x s.1).sim P'.step s.2
  query_local q s K h := by rw [onLeft_comp]; exact P'.sim_local (P.query_local q s.1 K h) _
  call_local x s K := by rw [onLeft_comp]; exact (P'.sim_local (P.call_local x s.1 K) _).map _

end Phys
end Sylvanite.Quantum
