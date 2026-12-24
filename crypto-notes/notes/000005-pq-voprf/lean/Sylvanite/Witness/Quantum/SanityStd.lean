import Sylvanite.Spec.Lemmas.Math.Quantum.ChainReal
import Sylvanite.Proof.Math.Nizk.RomSound
import Sylvanite.Proof.Math.Sample.Small
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Quantum.Search
import Sylvanite.Spec.Math.Quantum.AlgDefs
import Sylvanite.Spec.Lemmas.Eqns.Math.Quantum.AlgDefs
/-! Every query of `Spec/Quantum` is two standard queries around a fixed permutation. -/
set_option linter.unusedSectionVars false
open ENNReal Matrix
namespace Sylvanite.Quantum
open Sylvanite.Comp Final
variable {Q A α : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {M : Reg Q}

/-- The vector with the answer register at zero. -/
noncomputable def atZero (ψ : Vec M.W) : Vec (M.W × A) := fun b => if b.2 = 0 then ψ b.1 else 0

/-- The register with one more answer register, at zero. -/
@[reducible] noncomputable def Reg.withAnswer (M : Reg Q) (A : Type) [AddCommGroup A] [Fintype A]
    [DecidableEq A] : Reg Q where
  W := M.W × A
  D := M.D
  init := ⟨atZero M.init.1, by
    rw [Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_) M.init.2
    rw [Finset.sum_eq_single 0] <;> simp +contextual [atZero]⟩

namespace Query
variable (q : Query (fun _ : Q => A) M)

/-- The input that a basis state reads. -/
def input (w : M.W) : Option M.D := (q.at' w).pmap (fun x h => ⟨x, h⟩) (q.dom w)

/-- `|w, y⟩ ↦ |w, y + H x⟩` for the input `x` of `w`, or with `-` if `neg`. -/
noncomputable def toStd (neg : Bool) : Query (fun _ : Q => A) (M.withAnswer A) :=
  .std _ (Equiv.refl _) q.input fun _ r => Equiv.addRight (if neg then -r else r)

/-- The permutation `σ` read from the answer register. It does not involve the oracle. -/
def circuit : Equiv.Perm (M.W × A) :=
  (Equiv.prodComm _ _).trans <| (Equiv.prodShear (Equiv.refl A) fun a => q.σ fun _ => a).trans
    (Equiv.prodComm _ _)

theorem std_steps (H : Q → A) (w : M.W) :
    (q.toStd true).σ H (q.circuit ((q.toStd false).σ H (w, 0))) = (q.σ H w, 0) := by
  have h : ∀ neg w y, (q.toStd neg).σ H (w, y) =
      (w, y + (q.at' w).elim 0 fun x => if neg then -H x else H x) := fun neg w y => by
    have := q.dom w
    cases e : q.at' w <;> simp [toStd, Query.std, Equiv.prodShear, input, e]
  have e : q.σ (fun _ => (q.at' w).elim 0 H) w = q.σ H w := q.reads _ _ _ fun x e => by simp [e]
  simp only [h, circuit, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap, Equiv.prodShear_apply,
    Equiv.refl_apply, zero_add, Bool.false_eq_true, if_false, if_true, e, q.keeps]
  cases q.at' w <;> simp

end Query

/-- The translation into standard queries. -/
noncomputable def viaStd {Y : Type} {RY : Y → Type} : ∀ x : Op (fun _ : Q => A) M ⊕ Y,
    Prog (fun _ : Q => A) (M.withAnswer A) Y RY (SumR OpR RY x)
  | .inl (.act I) => ask (Q := _ ⊕ Y) (R := SumR OpR RY)
      (.inl (.act (M := M.withAnswer A) (I.first A)))
  | .inl (.query q) => .query (.inl (.query (q.toStd false))) fun _ =>
      perform (fun _ : Unit => permLin q.circuit) (fun ψ => by simp [nsq_permLin]) >>= fun _ =>
      ask (Q := _ ⊕ Y) (R := SumR OpR RY) (.inl (.query (q.toStd true)))
  | .inr y => ask (Q := _ ⊕ Y) (R := SumR OpR RY) (.inr y)

theorem viaStd_cost {Y : Type} {RY : Y → Type} {w : Y → ℕ} {c : Prog (fun _ : Q => A) M Y RY α} {n}
    (h : c.Cost (weight 2 w) n) : (c.subst viaStd).Cost (weight 1 w) n := by
  refine Cost.subst ?_ h
  rintro ((I | q) | y)
  · exact Cost.ask _
  · exact .query' (n := 1) (fun _ => .query' (n := 1) (fun _ => Cost.ask _) le_rfl) le_rfl
  · exact Cost.ask _

theorem nsq_atZero (ψ : Vec M.W) : nsq (atZero (A := A) ψ) = nsq ψ := by
  rw [nsq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_eq_single 0] <;> simp +contextual [atZero]

theorem perm_atZero {e : Equiv.Perm (M.W × A)} {e' : Equiv.Perm M.W}
    (h : ∀ w, e (w, 0) = (e' w, 0)) (ψ : Vec M.W) :
    permLin e (atZero ψ) = atZero (permLin e' ψ) := by
  funext b
  obtain ⟨⟨w, l⟩, rfl⟩ := e.surjective b
  show atZero ψ (e.symm (e _)) = _
  rw [e.symm_apply_apply]
  by_cases hl : l = 0
  · subst hl; simp [h, atZero, permLin]
  · have : (e (w, l)).2 ≠ 0 := fun e2 => hl (by
      have := (h (e'.symm (e (w, l)).1)).trans (Prod.ext (e'.apply_symm_apply _) e2.symm)
      exact (congrArg Prod.snd (e.injective this)).symm)
    simp [atZero, hl, this]

variable [DecidableEq Q]

/-- The translation does not change the run. By `viaStd_cost` it turns `n` queries into `2n` standard ones. -/
theorem qrom_viaStd (c : Prog (fun _ : Q => A) M Q (fun _ => A) α) :
    (qrom (fun _ : Q => A) M).run c =
      (qrom (fun _ : Q => A) (M.withAnswer A)).run (c.subst viaStd) := by
  refine qrom_congr (M' := M.withAnswer A) (c' := c.subst viaStd) fun H => pmf_ext_ex fun f _ => ?_
  have ev : ∀ d : Comp Q (fun _ => A) α,
      d.eval H = (d.run (fun q (u : Unit) => PMF.pure (H q, u)) ()).map Prod.fst := fun d => by
    rw [eval_eq_run, PMF.map_comp]; exact (PMF.map_id _).symm
  rw [← eval_den, ← eval_den, ev, ev, ex_map, ex_map, ex_den, ex_den, sim_subst]
  rw [show (Quantum.out fun a : α × Unit => f a.1) =
    fun o (φ : Vec M.W) => Quantum.out (fun a => f a.1) o (atZero (A := A) φ) by
      funext o φ; simp only [Quantum.out, nsq_atZero]]
  refine wp_sim_embed atZero (fun x s F ψ => ?_) c () _ M.init.1
  rcases x with (I | q) | y
  · simp only [viaStd, kstep, wp_map, Instr.kraus, wp_query]
    refine Finset.sum_congr rfl fun i _ => congrArg (F _) (funext fun b => ?_)
    refine Eq.trans ?_ (I.first_mulVec i _ b).symm
    by_cases h : b.2 = 0 <;> simp [atZero, h, mulVec, dotProduct]
  · have h' := fun {M : Reg Q} q F ψ => wp_kstep_query (M := M) (hash := ask) (H := H) (s := s)
      (g := fun q (u : Unit) => PMF.pure (H q, u)) (fun q => by simp) q F ψ
    rw [h']
    simp only [viaStd, perform, sim_query, query_bind, pure_bind', sim_ask, wp_bind, h']
    simp only [kstep, wp_map, Instr.kraus, wp_query, Instr.ofLin]
    have : ∀ φ, (LinearMap.toMatrix' (permLin q.circuit)).mulVecLin φ = permLin q.circuit φ :=
      fun φ => by rw [← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
    rw [← perm_atZero (e := ((q.toStd false).σ H).trans (q.circuit.trans ((q.toStd true).σ H)))
      (q.std_steps H)]
    simp [wp, this]
    erw [Finset.card_univ, Fintype.card_fin, Nat.cast_one, one_mul]
    rfl
  · simp [viaStd, kstep, wp_coin]

end Sylvanite.Quantum
