import Sylvanite.Spec.Math.Quantum.ThinSmall
import Sylvanite.Proof.Math.Quantum.Thin
/-! The classical tables that the operations look up grow by at most one entry for each read. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
variable {Q Q₂ T D β Y α : Type} {R : Q → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {M : Reg Q}
  {D₂ : Finset Q₂} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] [∀ q, Nonempty (R₂ q)]

theorem tables_simE {X : Type} {RX : X → Type} {w : X → ℕ} {m : ℕ}
    {h : ∀ x, Log Q R → CProg β R R₂ M D₂ Y RY (Option (RX x × Log Q R))}
    (h₁ : ∀ x L, L.length ≤ m → (h x L).Tables m)
    (h₂ : ∀ x L, (h x L).Ends fun o => ∀ r, o = some r → r.2.length ≤ L.length + w x)
    {c : Comp X RX α} {n} (hc : c.Cost w n) {L} (hL : L.length + n ≤ m) :
    CProg.Tables (c.simE h L) m := by
  induction hc generalizing L with
  | pure a n => exact .pure _ _
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b hL
  | query x k n _ ih =>
    refine Cost.bind_ends (m := 0) (h₁ x L (by omega)) (h₂ x L) ?_
    rintro (_ | o) ho
    · exact .pure _ _
    · exact ih _ (by have := ho o rfl; omega)

theorem tables_cop {o : COp β R R₂ M D₂} {m} (h : o.table ≤ m) : (cop (RY := RY) o).Tables m :=
  (Cost.ask _).mono (by simp [h])

theorem tables_mixed (q : Mixed R M R₂ D₂) {L m} (h : L.length ≤ m) :
    (q.compile (β := β) (RY := RY) L).Tables m := by
  unfold Mixed.compile
  refine Cost.bind (m := 0) (tables_cop (o := .swap L q) h) fun _ => ?_
  split
  exacts [Cost.bind (m := 0) (tables_cop (o := .ctrl L q) h) fun _ => tables_cop (o := .swap L q) h,
    Cost.bind (m := 0) (tables_cop (o := .oracle L q) h) fun _ => tables_cop (o := .swap L q) h]

theorem tables_ask (q : Q) (L m) :
    ((AP.ask (R := R) q).compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).Tables m ∧
    ((AP.ask (R := R) q).compile (β := β) (R₂ := R₂) (M := M) (D₂ := D₂) (RY := RY) L).Ends
      fun o => ∀ r, o = some r → r.2.length ≤ L.length + 1 := by
  simp only [AP.compile]
  split
  · exact ⟨.pure _ _, .pure _ (by rintro _ ⟨⟩; exact Nat.le_succ _)⟩
  refine ⟨Cost.map ?_ _, Ends.bind' _ fun o => .pure _ ?_⟩
  · split
    exacts [tables_cop (Nat.zero_le _), (Cost.coin _ _).map _]
  · rintro r e; cases o <;> cases e; exact le_rfl

theorem tables_ops {c : Prog R M (Q ⊕ Y) (SumR R RY) α} {n}
    (h : c.Cost (weight 0 (Sum.elim (fun _ => 1) fun _ => 0)) n) (L) :
    (ops c L).Tables (L.length + n) := by
  refine Cost.map (tables_simE (w := fun | .inl (.inl (.inr _)) => 1 | _ => 0) (fun x L hL => ?_)
    (fun x L => ?_) (Cost.subst (by rintro ((_ | _) | _ | _) <;> exact Cost.ask _) h) le_rfl) _
  · rcases x with (((I | q) | q | _) | e) | y
    exacts [(tables_cop (o := .act I) (Nat.zero_le _)).map _, (tables_mixed _ hL).map _,
      (tables_ask ..).1, .pure _ _, (tables_cop (o := .meas e L) hL).map _, (Cost.ask _).map _]
  · rcases x with (((I | q) | q | _) | e) | y
    case inl.inl.inr.ask => exact (tables_ask q L 0).2
    case inl.inl.inr.prog => exact .pure _ (by rintro _ ⟨⟩; exact le_rfl)
    all_goals exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact le_rfl)

variable {DT : Finset T} [DecidableEq T] [Fintype D] [Nonempty D] (S : Carve R T D) (hD : S.Dom M DT)
  {c : TProg R M T D β Y RY Bool} {n : ℕ}
  (h : c.Cost (fun | .inl (.inl (.inl (.act _))) => 0 | .inl _ => 1 | _ => 0) n)
include h

/-- The table of inner values. -/
theorem Carve.tables_inner : (S.ops hD c).Tables n := by
  refine Cost.map (tables_simE (fun x L hL => ?_) (fun x L => ?_) h (by simp)) _
  · rcases x with (((I | q) | t | q) | e) | y
    exacts [(tables_cop (o := .act (M := M.on DT) I) (Nat.zero_le _)).map _, (tables_mixed _ hL).map _,
      (tables_ask ..).1, (Cost.ask _).map _, (tables_cop (o := .meas e L) hL).map _,
      (Cost.ask _).map _]
  · rcases x with (((I | q) | t | q) | e) | y
    case inl.inl.inr.inl => exact (tables_ask t L 0).2
    all_goals exact Ends.bind' _ fun _ => .pure _ (by rintro _ ⟨⟩; exact Nat.le_add_right _ _)

/-- The table of outer values, which starts as `L`. -/
theorem Carve.tables_outer {K : Type} [LinearOrder K] (κ : DT ↪ K) (n₁ L) :
    (Quantum.ops (M := Reg.withList (M := M.on DT) (fun _ => D) κ n₁ M.D)
      (CProg.runS (M := M.on DT) κ n₁ (S.ops hD c)) L).Tables (L.length + n) :=
  tables_ops (cost_acts κ n₁ (a := 0) (b := 0) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (S.cost_ops hD _ _ (h.mono_weight fun x => by
      rcases x with (((_ | _) | _ | _) | _) | _ <;> simp [Price.thin, weight]))) L

end Sylvanite.Quantum
