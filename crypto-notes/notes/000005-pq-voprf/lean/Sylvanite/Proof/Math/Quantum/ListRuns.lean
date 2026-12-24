import Sylvanite.Spec.Final.QClaimsRedPrf
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.MultiLaw
import Sylvanite.Proof.Math.Quantum.ThinUses
/-!
What `QPrf.Counts` and `QPrf.CountsM` give for the algorithms: query bounds, tables and costs, with the costs and
register size of `MProg.algo`.
-/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite
open Quantum Seeding Bridge Cost
open Sylvanite.Comp hiding pure

namespace Quantum
variable {Q₁ Q₂ Y β : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {k : ℕ} {M : Reg Q₁}
  {D₂ : Finset Q₂} [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]
  (κ₁ : M.D ↪ K₁) (κ₂ : D₂ ↪ K₂) {c : MProg β R₁ R₂ M D₂ k (Q₂ ⊕ Y) (SumR R₂ RY) Bool} {n : ℕ}

theorem MProg.cost_algo (a : ℕ) (w : Y → ℕ) (h : c.Cost (fun
      | .inl (.query _) => a * (6 * k + 3) | .inr (.inr y) => w y | _ => a) n) (n₁ n₂ L) :
    (c.algo κ₁ κ₂ n₁ n₂ L).Cost (Sum.elim (fun _ => a) w) n := by
  refine Cost.map (cost_acts (M := Reg.listed κ₁ R₁ R₂ D₂ k n₁) κ₂ n₂ (a := a) (b := a) (w := w)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Quantum.cost_ops ⟨a, a, a, a, a, a⟩ w (Cost.map
      (cost_acts (M := M.held R₂ D₂ k) κ₁ n₁ (v := Price.prog ⟨a, a, a, a, a, a⟩ w) (a := a)
      (b := 2 * a + a) (w := Sum.elim (fun _ => a) w) (fun _ => rfl) (fun _ => rfl)
      (by rintro (_ | _) <;> rfl) (cost_simM _ _ (h.mono_weight fun x => ?_) _)) _) _)) _
  rcases x with (_ | _ | (_ | _) | _ | _) | _ | _ <;> simp [Price.multi, Price.ap]
  exact le_of_eq (by ring)

variable (h : c.Cost (fun | .inl (.act _) => 0 | .inr (.inr _) => 0 | _ => 1) n)
include h

theorem MProg.tables_inner : CProg.Tables (c.simE compileM []) n := by
  have ld : ∀ (m : Multi R₁ R₂ M D₂ k) L l, L.length ≤ n →
      (m.loads (β := β) (RY := SumR R₂ RY) L l).Tables n := fun m L l hL => by
    induction l with
    | nil => exact .pure _ _
    | cons j l ih => exact Cost.bind (m := 0) (tables_cop (o := .oracle L _) hL) fun _ => ih
  refine tables_simE (fun x L hL => ?_) (fun x L => ?_) h (by simp)
  · rcases x with (I | m | (q | _) | q | e) | y
    exacts [(tables_cop (o := .act _) (Nat.zero_le _)).map _, Cost.bind (m := 0) (ld m L _ hL) fun _ =>
      Cost.bind (m := 0) (tables_mixed _ hL) fun _ => (ld m L _ hL).map _, (tables_ask ..).1, .pure _ _,
      (tables_ask q L n).1.map _, (tables_cop (o := .meas e L) hL).map _, (Cost.ask _).map _]
  · rcases x with (I | m | (q | _) | q | e) | y
    case inl.ap.ask => exact (tables_ask q L 0).2
    case inl.ap.prog => exact .pure _ (by rintro _ ⟨⟩; exact le_rfl)
    case inl.peek =>
      exact (tables_ask q L 0).2.bind fun o ho => .pure _ (by
        rintro _ ⟨⟩; cases o; exacts [Nat.le_succ _, ho _ rfl])
    case inl.query =>
      exact Ends.bind' _ fun _ => Ends.bind' _ fun _ => Ends.bind' _ fun _ =>
        .pure _ (by rintro _ ⟨⟩; exact Nat.le_add_right _ _)
    all_goals exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact Nat.le_add_right _ _)

theorem MProg.tables_outer (n₁ L) : (Quantum.ops (M := Reg.listed κ₁ R₁ R₂ D₂ k n₁)
    ((fun o => o.any (·.1)) <$> c.onList κ₁ n₁ []) L).Tables (L.length + n) :=
  tables_ops (Cost.map (cost_onList κ₁ 0 _ (h.mono_weight fun x => by
    rcases x with (_ | _ | (_ | _) | _ | _) | _ | _ <;>
      simp [Price.multi, Price.ap, Price.queries]) _ _) _) L

omit h in
/-- The register of `MProg.algo`, in qubits beyond the adversary's. -/
theorem MProg.card_lists {n₁ n₂ a₁ b₁ a₂ b₂ : ℕ} (h₁ : M.D.card ≤ 2 ^ a₁)
    (h₁' : ∀ x, Fintype.card (R₁ x) ≤ 2 ^ b₁) (h₂ : D₂.card ≤ 2 ^ a₂)
    (h₂' : ∀ x, Fintype.card (R₂ x) ≤ 2 ^ b₂) :
    Fintype.card (Reg.withList (M := Reg.listed κ₁ R₁ R₂ D₂ k n₁) R₂ κ₂ n₂ (∅ : Finset Empty)).W ≤
      Fintype.card M.W * 2 ^ ((k + n₂) * (a₂ + b₂ + 1) + n₁ * (a₁ + b₁ + 1)) := by
  have e₁ := SDb.card_le_pow (M := M.held R₂ D₂ k) (κ := κ₁) (T := n₁) h₁ fun _ => h₁' _
  have e₃ := SDb.card_le_pow (M := Reg.listed κ₁ R₁ R₂ D₂ k n₁) (κ := κ₂) (T := n₂) h₂ fun _ => h₂' _
  have e₂ : Fintype.card (Held R₂ D₂ k) ≤ 2 ^ (k * (a₂ + b₂ + 1)) := by
    rw [mul_comm, pow_mul, ← Nat.card_eq_fintype_card, Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_option, Fintype.card_sigma, Nat.card_eq_fintype_card, Fintype.card_fin]
    refine Nat.pow_le_pow_left ?_ _
    have : ∑ x : D₂, Fintype.card (R₂ x) ≤ 2 ^ a₂ * 2 ^ b₂ :=
      (Finset.sum_le_card_nsmul _ _ _ fun _ _ => h₂' _).trans (by
        rw [smul_eq_mul, Finset.card_univ, Fintype.card_coe]; exact Nat.mul_le_mul_right _ h₂)
    refine (Nat.add_le_add_right this 1).trans ?_
    have := Nat.one_le_two_pow (n := a₂ + b₂)
    rw [pow_succ, ← pow_add]; omega
  refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (congrArg (· * _)
    ((Fintype.card_prod _ _).trans (congrArg (· * _) (Fintype.card_prod _ _)))))) ?_
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ e₂) e₁) e₃).trans (le_of_eq ?_)
  ring
end Quantum

namespace Final
open QPrf
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {M : Reg Bytes}
  {K₁ K₂ : Type} [LinearOrder K₁] [LinearOrder K₂]

theorem Thin.playWith_qbound {run : Run C N} {n} (h : ∀ k L, (run k L).QBound n) :
    (redPrf (U.playWith run)).QBound n := by
  refine .sample _ _ _ fun o => .sample _ _ _ ?_
  rintro ⟨_ | k, t⟩
  exacts [.pure _ _, Cost.subst (fun _ => Cost.ask _) (h k _)]

theorem Thin.Starts.table {size} (h : U.Starts size) (A mat) :
    ∀ o ∈ ((U.start A mat).run (semG fun _ => 0) {}).support, o.2.pub.length ≤ size := fun o ho => by
  simpa using Cost.length_le _ (h A mat).1 (t := {}) (m := 0) le_rfl le_rfl o ho

/-- As `Thin.Uses.runs`, for a program that meets `Counts` and any table `L` of strings at the start. -/
theorem QPrf.Counts.runs (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂) {c : SProg U.E Block M Bool}
    {T ops e syms} (h : Counts c T ops e syms) (m L) :
    let a := (carve U.β U.E).algo ((carve U.β U.E).dom_dom M) κ₁ κ₂ m m c L
    (Algo.den a).QBound syms ∧ ((carve U.β U.E).ops ((carve U.β U.E).dom_dom M) c).Tables ops ∧
    (Quantum.ops (CProg.runS (M := M.on _) κ₁ m ((carve U.β U.E).ops
      ((carve U.β U.E).dom_dom M) c)) L).Tables (L.length + ops) ∧
    ∀ n, c.Cost (fun | .inl (.inl (.inl (.act _))) => 1 | _ => 0) n →
      a.Cost (Sum.elim (fun _ => 1) fun _ => 0) (n + 5 * ops) := by
  refine ⟨cost_den (fun e => e.elim) ((Carve.cost_algo _ _ _ _ 0 (fun _ => 1) (h.syms.mono_weight
      fun x => by rcases x with _ | _ <;> simp) _ _ _).mono_weight
      (by rintro ((_ | _) | _) <;> exact le_rfl)),
    Carve.tables_inner _ _ (h.ops.mono_weight fun x => ?_),
    Carve.tables_outer _ _ (h.ops.mono_weight fun x => ?_) κ₁ _ _, fun n hn => Carve.cost_algo _ _ _ _ 1
      (fun _ => 0) ((hn.add (h.ops.smul 5)).mono_weight fun x => ?_) _ _ _⟩
  iterate 2 rcases x with (((_ | _) | _) | _) | _ <;> exact le_rfl
  rcases x with (((_ | _) | _) | _) | _ <;> simp [opCount]

/-- The same for the two searches, with at most `27 ops` operations besides the `n` instruments. -/
theorem QPrf.CountsM.runs {T : Setting C N} {E u} (κ₁ : (regE T E u M).D ↪ K₁) (κ₂ : domO C N u M ↪ K₂)
    {c : EM T E u M Bool} {V ops e syms} (h : CountsM T c V ops e syms) (m₁ m₂ L) :
    (Algo.den (c.algo κ₁ κ₂ m₁ m₂ L)).QBound syms ∧ CProg.Tables (c.simE compileM []) ops ∧
    (Quantum.ops ((fun o => o.any (·.1)) <$> c.onList κ₁ m₁ []) L).Tables (L.length + ops) ∧
    ∀ n, c.Cost (fun | .inl (.act _) => 1 | _ => 0) n →
      (c.algo κ₁ κ₂ m₁ m₂ L).Cost (Sum.elim (fun _ => 1) fun _ => 0) (n + 27 * ops) := by
  refine ⟨cost_den (fun e => e.elim) ((MProg.cost_algo κ₁ κ₂ 0 (fun _ => 1) (h.syms.mono_weight
      fun x => ?_) _ _ _).mono_weight (by rintro ((_ | _) | _) <;> exact le_rfl)),
    MProg.tables_inner (h.ops.mono_weight fun x => ?_),
    MProg.tables_outer κ₁ (h.ops.mono_weight fun x => ?_) _ _, fun n hn => MProg.cost_algo κ₁ κ₂ 1 (fun _ => 0)
      ((hn.add (h.ops.smul 27)).mono_weight fun x => ?_) _ _ _⟩ <;>
  rcases x with (_ | _ | _ | _ | _) | _ | _ <;> simp

end Final
end Sylvanite
