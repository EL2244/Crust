import Common.Ladder.Proof.Law
import Common.Threshold.Proof.Idle
import JointTest.Statement.Core
/-! # The last two reductions gain nothing without a forgery

A bound says little if its reductions win without the forger's help. Here the forger's response is always too long for the verifier and for SelfTargetMSIS. Then the
distinguisher never accepts and the solver never wins. -/
noncomputable section
namespace JointTest.Witness
open Common Common.KeyOnly Common.Threshold.Witness.Idle

/-- Each response of the forger exceeds the bound of SelfTargetMSIS. -/
def Long {K : Type} (B : K → Public → P (Bytes × Sig)) : Prop := ∀ κ k, Leaves (fun y => 724481 < size (centred y.2.z)) (B κ k)
/-- **No forgery, no advantage.** -/
def Idle : Prop := ∀ (K : Type) (B : K → Public → P (Bytes × Sig)), Long B →
  (∀ κ a t, Leaves Not (accepting B κ a t)) ∧ ∀ known, World.rom.stmsis65 (solving known B) = 0

theorem after {Q α β : Type} {R : Q → Type} {X : α → Prop} {Y : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves X p)
    (h : ∀ a, X a → Leaves Y (f a)) : Leaves Y (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw _ _ ih => exact fun b => ih b (hp b)
  | ask _ _ ih => exact fun b => ih b (hp b)
theorem any {Q α : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem never {p : P Prop} (h : Leaves Not p) : Pr p = 0 := (Ladder.rom_pr p).symm.trans (pr_zero _ p h)
theorem refused (k : PK) (m : Bytes) (s : Sig) (h : 724481 < size (centred s.z)) : Leaves Not (accepts (call : Bytes → P Out) 55 k m s) := by
  have : Leaves Not (verify (call : Bytes → P Out) k m s) := after (any _) fun _ _ => after (any _) fun _ _ c => by have := c.1; omega
  unfold accepts
  exact after this fun _ n c => n c.1
theorem idle : Idle := fun K B h => by
  refine ⟨fun κ a t => after (h κ _) fun y hy => refused _ _ _ hy, fun known => ?_⟩
  have long (a t) : Leaves (fun y => 724481 < size (centred y.2.2)) (solving known B a t) :=
    after (any _) fun κ _ => after (h κ _) fun y hy => after (any _) fun _ _ => hy
  unfold World.stmsis65 World.stmsis
  refine pr_zero _ _ (after (any _) fun a _ => after (any _) fun t _ => after (long a t) fun y hy => ?_)
  obtain ⟨_, _, z⟩ := y
  refine after (any _) fun x _ => ?_
  obtain ⟨_, c⟩ := x
  dsimp only at hy ⊢
  show ¬ (_ ∧ _ ∧ _)
  omega
end JointTest.Witness
