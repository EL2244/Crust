import Rime.Estimates.Repair.Proof.MoveMacGhost
import Rime.Estimates.Repair.Proof.MoveMacTwin
noncomputable section
namespace Rime.Estimates.Repair.Moves.MacHop
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps]

def MadeOk (g : Tab3 T) (m : List Made) (o : Over G) : Prop :=
  o.made = m ∨ ∃ e, o.made = e :: m ∧ macAt g e.input = e.mac
abbrev gs (g : Tab3 T) : (z : Spot G) → Spot.Ans z := fun z => g (.inl z)
section
variable {g' : (z : Spot G) → Spot.Ans z}
omit M
theorem leavesG_side {P : β → Prop} {z : Spot G} {f : Spot.Ans z → Mid T β}
    (h : LeavesG g' P (f (g' z))) : LeavesG g' P (side z >>= f) := h
theorem leavesG_pure {P : α → Prop} {a : α} (h : P a) : LeavesG g' P (pure a : Mid T α) := h
theorem leavesG_elim {P : α → Prop} {o : Option β} {a : Mid T α} {f : β → Mid T α} (h : LeavesG g' P a)
    (h' : ∀ v, LeavesG g' P (f v)) : LeavesG g' P (o.elim a f) := by
  cases o
  · exact h
  · exact h' _
theorem leavesG_pure_bind {P : β → Prop} {a : α} {f : α → Mid T β} (h : LeavesG g' P (f a)) :
    LeavesG g' P (pure a >>= f) := h
theorem leavesG_bind_bind {γ : Type} {P : γ → Prop} {p : Mid T α} {f : α → Mid T β} {k : β → Mid T γ}
    (h : LeavesG g' P (p >>= fun a => f a >>= k)) : LeavesG g' P ((p >>= f) >>= k) := by
  induction p with
  | ret a => exact h
  | draw q k' ih => exact fun b => ih b (h b)
  | ask y k' ih =>
    rcases y with x | z
    · exact fun v => ih v (h v)
    · exact ih _ h
theorem leavesG_all {P : α → Prop} (p : Mid T α) (h : ∀ a, P a) : LeavesG g' P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask y k ih =>
    rcases y with x | z
    · exact fun v => ih v
    · exact ih _
theorem leavesG_ite {P : α → Prop} {c : Prop} [Decidable c] {p q : Mid T α} (h : c → LeavesG g' P p)
    (h' : ¬ c → LeavesG g' P q) : LeavesG g' P (if c then p else q) := by
  split_ifs with e; exacts [h e, h' e]
end
theorem made_act (g : Tab3 T) (lv : ℕ) (x : Call T) (o : Over G) :
    LeavesG (gs g) (fun b : x.Reply × Over G => MadeOk g o.made b.2) (act lv x o) := by
  cases x <;> unfold act <;> dsimp only <;>
    (try simp only [checked, cover', shut, labour, unshut, give, Over.join, streamOf, plain])
  all_goals repeat' first
    | (with_reducible apply leavesG_side)
    | (with_reducible apply leavesG_pure_bind)
    | (with_reducible apply leavesG_bind_bind)
    | (with_reducible apply leavesG_ite <;> intro)
    | (with_reducible apply leavesG_elim)
    | (with_reducible apply LeavesG.map)
    | (with_reducible apply LeavesG.any; intro)
    | (split)
    | (with_reducible apply leavesG_pure)
    | (exact Or.inl rfl)
    | (exact Or.inr ⟨_, rfl, rfl⟩)
    | (with_reducible apply leavesG_all; intro)
    | (intro)
end Rime.Estimates.Repair.Moves.MacHop
