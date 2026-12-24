import Refine.Gyre.Statement.Quantum
import Refine.Gyre.Witness
import Gyre.Party.Witness.Wide
/-! # Witness: the premises of the quantum claims hold together, with a query in superposition -/
noncomputable section
namespace Refine.Gyre.Witness.Superposed
open Common gyre Quantum Classical Finset
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Bridge _root_.Gyre.Party.Lifted
open Refine.Gyre (Stock Answers)

abbrev slot : Regs := { X := Fin 2, V := Fin 64 → Fin 256, W := Unit, K := 1 }
def pt (x : Fin 2) : Label × Input := (.digest, ⟨[x.castLE (by decide)], by simp⟩)
/-- One query in superposition over two inputs, one classical call, one move. -/
def A : Quantum.Attacker (List Bytes) Party.Move Party.Move.Reply (Bytes × Bytes × Sig) :=
  ⟨slot, fun z => if z = (0, 0, ()) then 3 / 5 else if z = (1, 0, ()) then 4 / 5 else 0, fun _ =>
    .layer {0} (fun x => .ask (.hash (pt x)) .ret) (.ask (.hash (pt 0)) fun _ => .ask (.link 9 []) fun _ => .ret ([], [], ⟨[], 0, fun _ => false⟩))⟩
theorem caps : A.Caps isHash 1 1 1 1 := by
  refine ⟨?_, fun _ => ⟨fun x => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩
  have ne : ((0, 0, ()) : slot.Basis) ≠ (1, 0, ()) := fun e => absurd (congrFun (congrArg Prod.fst e) 0) (by decide)
  show ∑ z : slot.Basis, ‖if z = (0, 0, ()) then (3 / 5 : ℂ) else if z = (1, 0, ()) then 4 / 5 else 0‖ ^ 2 = 1
  rw [Finset.sum_eq_add (0, 0, ()) (1, 0, ()) ne (fun z _ h => by simp [h.1, h.2]) (by simp) (by simp), if_pos rfl,
    if_neg ne.symm, if_pos rfl]
  norm_num
theorem notZero : ¬ A.Caps isHash 1 0 1 1 ∧ ¬ A.Caps isHash 1 1 0 1 ∧ ¬ A.Caps isHash 1 1 1 0 :=
  ⟨fun h => absurd (h.2 []).2.1 (by decide), fun h => absurd (h.2 []).2.2.1 (by decide), fun h => absurd (h.2 []).2.2.2.1 (by decide)⟩
/-- A program that only calls the hash. -/
def Only {β : Type} : Prog Move Move.Reply β → Prop
  | .ret _ => True | .draw .. => False | .ask x k => isHash x = true ∧ ∀ r, Only (k r)
theorem only_bind {β γ : Type} {p : Prog Move Move.Reply β} {k : β → Prog Move Move.Reply γ} (h : Only p) (hk : ∀ v, Only (k v)) : Only (p.bind k) := by
  induction p with
  | ret a => exact hk a
  | draw => exact h.elim
  | ask x f ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem only_sends {β γ : Type} {p : Prog Move Move.Reply β} {k : β → Prog Move Move.Reply γ} {w a F} (h : Only p) (hk : ∀ v, SendsBy w (k v) a F) :
    SendsBy w (p.bind k) a F := by
  induction p with
  | ret a => exact hk a
  | draw => exact h.elim
  | ask x f ih =>
    cases x
    case hash => exact fun r => ih r (h.2 r)
    all_goals exact absurd h.1 (by simp)
theorem only_each {β : Type} (n : ℕ) (f : Fin n → Prog Move Move.Reply β) (h : ∀ i, Only (f i)) : Only (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun a => only_bind (ih _ fun i => h i.succ) fun _ => trivial
theorem sends (w k F) : SendsBy w (A.shadow k) (2 ^ 40) F :=
  only_sends (only_bind (only_each _ _ fun _ => ⟨rfl, fun _ => trivial⟩) fun _ => trivial) fun _ _ => ⟨by norm_num, fun _ => trivial⟩
/-- All premises but Words64 hold together at 17 of 25 with 8 corrupt parties, in both widths, with ML-DSA-87 identity keys. -/
theorem joint : ∃ κ, ∃ X : Table → Ext, Stock κ ∧ (∀ g, Answers (X := X g) (oracles κ g)) ∧
    Lifted.Premises false Bridge.Witness.large κ 1000 (2 ^ 40) ∧ Lifted.Premises true (Bridge.Witness.wideSetup 25 17 8 (2 ^ 21)) κ 1000 (2 ^ 40) ∧
    A.Caps isHash 1 1 1 1 ∧ ∀ k, Sends (A.shadow k) (2 ^ 40) (2 ^ 50) (2 ^ 44) := by
  obtain ⟨κ, s, z, X, x⟩ := Refine.Gyre.Witness.family
  exact ⟨κ, X, s, x, ⟨⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.coded, by decide, by decide, z, by norm_num, by norm_num⟩,
    ⟨⟨by decide, by decide, by decide, by decide⟩, Bridge.Witness.codedFor (by norm_num) (by norm_num), by decide, by decide, z, by norm_num, by norm_num⟩, caps, fun k => ⟨sends _ k _, sends _ k _⟩⟩
end Refine.Gyre.Witness.Superposed
