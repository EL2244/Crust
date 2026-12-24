import Sylvanite.Spec.Math.Quantum.PrfSimDefs
import Sylvanite.Spec.Math.Uc.QMixPassCopy
import Sylvanite.Spec.Math.Uc.QRel
import Sylvanite.Spec.Uc.QFree
import Sylvanite.Spec.Lemmas.Math.Uc.QLocal
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.Local
/-! The simulator for adversaries that make no key. It only translates hash queries. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite.Final
open Quantum Model
open Sylvanite.Comp hiding pure
variable {Q Q₁ : Type} {R : Q → Type} {R₁ : Q₁ → Type} {Leak α β τ : Type}

def SimQ.none (Leak : Type) : ∀ q : SimQ, q.Ans Leak
  | .key _ => ([], .none)
  | .corrupt _ => .none
  | .upkeep _ => ([], .none)
  | .accept .. => ([], false)
  | .respond .. => []
  | .permit .. => ([], false)
  | .verdict .. => []
  | .session .. => ([], .none, .none, false)
  | .start .. => ([], .none)
  | .finish .. => ([], false)

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {M : Reg Q} (D : Finset Q₁)

/-- The register over another oracle. -/
@[reducible] def regOn {Q₁ : Type} (M : Reg Q) (D : Finset Q₁) : Reg Q₁ where
  W := M.W
  D := D
  init := M.init

def liftQ (q : Query R₁ (regOn M D)) : Query (SimR R₁) (regOn M (D.map (β := Q₁ ⊕ Triple) .inl)) where
  at' w := (q.at' w).map .inl
  σ H := q.σ fun c => H (.inl c)
  dom w c h := by
    obtain ⟨c, e, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Finset.mem_map_of_mem _ (q.dom w c e)
  reads H H' w h := q.reads _ _ w fun c e => h (.inl c) (by rw [e]; rfl)
  keeps H w := by rw [q.keeps]

/-- The register of the simulator. -/
abbrev regUp (M : Reg Q) (D : Finset Q₁) : Reg (Q₁ ⊕ Triple) := regOn M (D.map .inl)

abbrev Up (M : Reg Q) (R₁ : Q₁ → Type) (D : Finset Q₁) :=
  Prog (SimR R₁) (regUp M D) (Q₁ ⊕ Triple) (SimR R₁)

def liftS : ∀ x : Op R₁ (regOn M D) ⊕ Q₁, Up M R₁ D (SumR OpR R₁ x)
  | .inl (.act I) => ask (Q := Op (SimR R₁) (regUp M D) ⊕ _) (R := SumR OpR (SimR R₁)) (.inl (.act (M := regUp M D) I))
  | .inl (.query q) =>
    ask (Q := Op (SimR R₁) (regUp M D) ⊕ _) (R := SumR OpR (SimR R₁)) (.inl (.query (liftQ D q)))
  | .inr q => ask (Q := Op (SimR R₁) (regUp M D) ⊕ _) (R := SumR OpR (SimR R₁)) (.inr (.inl q))

theorem lift_commutes {c : Prog R₁ (regOn M D) Q₁ R₁ α} {K} (h : c.Commutes K) :
    Prog.Commutes (M := regUp M D) K (c.subst (liftS D)) := by
  induction h with
  | pure a => exact .pure _
  | sample p k _ ih => exact .sample p _ ih
  | call y k _ ih => exact .call _ _ fun r => ih _
  | op o k ho _ ih =>
    cases o with
    | act I => exact .op (.act (M := regUp M D) I) _ ho fun r => ih r
    | query q =>
      exact .op (.query (liftQ D q)) _
        ⟨fun H => ho.1 _, fun v w e => congrArg (Option.map Sum.inl) (ho.2 v w e)⟩ fun r => ih r

theorem onLeft_unit {W : Type} (K : Matrix W W ℂ) : onLeft (Equiv.prodUnique W Unit).symm K = K := by
  ext v w; simp [onLeft]

variable (R R₁ M) in
/-- A translation of hash queries that keeps the register and the law. -/
structure Translate (τ : Type) where
  tr : ∀ x : Op R M ⊕ Q, τ → Prog R₁ (regOn M D) Q₁ R₁ (SumR OpR R x × τ)
  init : τ
  act : ∀ I t, tr (.inl (.act I)) t =
    (·, t) <$> ask (Q := Op R₁ (regOn M D) ⊕ Q₁) (R := SumR OpR R₁) (.inl (.act (M := regOn M D) I))
  query : ∀ (q : Query R M) t K, (Op.query q).Commutes K →
    Prog.Commutes (M := regOn M D) K (tr (.inl (.query q)) t)
  call : ∀ q t K, Prog.Commutes (M := regOn M D) K (tr (.inr q) t)
  law : ∀ (α : Type) (c : Prog R M Q R α),
    (qrom R M).run c = (qrom R₁ (regOn M D)).run (Prod.fst <$> c.sim tr init)

variable {D} (T : Translate R R₁ M D τ)

variable (Leak) in
noncomputable def Translate.sim : QSim R R₁ M Leak where
  Z := Unit
  reg := regUp M D
  e := (Equiv.prodUnique _ _).symm
  z₀ := ()
  init_eq _ := by simp
  σ := τ
  init := T.init
  corrupt _ := []
  wake t := .pure t
  query q t := Prod.snd <$> (T.tr (.inl (.query q)) t).subst (liftS D)
  call
    | .inl q, t => (T.tr (.inr q) t).subst (liftS D)
    | .inr q, t => .pure (q.none Leak, t)
  wake_local _ _ := .pure _
  query_local q t K h := by rw [onLeft_unit]; exact (lift_commutes D (T.query q t K h)).map _
  call_local
    | .inl q, t, K => by rw [onLeft_unit]; exact lift_commutes D (T.call q t K)
    | .inr _, _, _ => .pure _

/-! ### Two changes of oracle -/

section Two
variable {Q₀ U V : Type} {R₀ : Q₀ → Type} {RU : U → Type} {RV : V → Type} [DecidableEq Q₀]
  [∀ q, Fintype (R₀ q)] [∀ q, Nonempty (R₀ q)] [DecidableEq U] [∀ q, Fintype (RU q)]
  [∀ q, Nonempty (RU q)] [DecidableEq V] [∀ q, Fintype (RV q)] [∀ q, Nonempty (RV q)]

theorem local_commutes (A : Local R R₀ RU) {K} {c : Prog R M Q R α} (h : c.Commutes K) (L) :
    Prog.Commutes (M := A.reg M) K (c.sim A.step L) := by
  induction h generalizing L with
  | pure a => exact .pure _
  | sample p k _ ih => exact .sample p _ fun b => ih b L
  | call y k _ ih =>
    refine Prog.Commutes.bind ?_ fun o => ih _ _
    show Prog.Commutes (M := A.reg M) K (liftR (A.cl y L))
    generalize A.cl y L = c
    induction c with
    | pure a => exact .pure _
    | query q k ih => exact .call _ _ ih
    | sample p k ih => exact .sample _ _ ih
  | op o k ho _ ih =>
    refine Prog.Commutes.bind ?_ fun o => ih _ _
    cases o with
    | act I => exact .op (.act (M := A.reg M) I) _ ho fun _ => .pure _
    | query q => exact .sample _ _ fun o => (.op (.query (A.query q o.1)) _
        ⟨fun _ => ho.1 _, fun v w e => congrArg (Option.bind · _) (ho.2 v w e)⟩ fun _ => .pure _)

/-- Two changes of oracle. -/
noncomputable def Translate.two (A : Local R R₀ RU) (B : Local R₀ R₁ RV) (hA : A.Law) (hB : B.Law)
    (M : Reg Q) : Translate R R₁ M (B.reg (A.reg M)).D (Log U RU × Log V RV) where
  tr x t := (fun o => (o.1.1, o.1.2, o.2)) <$> (A.step x t.1).sim B.step t.2
  init := ([], [])
  act _ _ := rfl
  query q t K h := by
    have := local_commutes B (local_commutes A (Prog.Commutes.askOp (RY := R) h) t.1) t.2
    rw [sim_ask] at this
    exact this.map _
  call q t K := by
    have := local_commutes B (local_commutes A (Prog.Commutes.askCall (R := R) (M := M) (K := K) q) t.1) t.2
    rw [sim_ask] at this
    exact this.map _
  law α c := by
    rw [A.qrom_prog hA, B.qrom_prog hB, Local.prog, Local.prog, sim_map, sim_sim]
    simp only [Functor.map_map]; rfl
end Two

namespace QPrf
open Bridge
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) (M : Reg Bytes)

variable (C N) in
/-- The typed queries outside the client's proof. -/
def toTwo : Emb (R₂ C N) (C.seeding N).R := Emb.inr.comp (toV C N)

noncomputable def plainT := Translate.two T.β.toLocal (toTwo C N).keep T.β.toLocal_law (toTwo C N).keep_law M

/-- The simulator without keys. -/
noncomputable def emptySim (Leak : Type) : QSim (RB Bytes Block) (R₂ C N) M Leak := (plainT T M).sim Leak

end QPrf
end Sylvanite.Final
