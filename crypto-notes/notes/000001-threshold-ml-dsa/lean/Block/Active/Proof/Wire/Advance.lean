import Block.Active.Proof.Wire.Twin
import Common.Tools.Same
/-! # What a run returns up to its next message -/
noncomputable section
namespace MoulinBlock.EngineWire
open MoulinUnaided.EngineWire
open Moulin.Engine (distM pieces)
open Common MoulinBlock.Engine Classical Finset Function
variable {G : Setup} {α β γ : Type} {F : Face G}

theorem ofCoins_seq {Q : Type} {R : Q → Type} (p : Coin.Prog Q R β) (f : β → Coin.Prog Q R γ) :
    ofCoins (p >>= f) = ofCoins p >>= fun a => ofCoins (f a) := by
  induction p with
  | ret a => rfl
  | coin n k ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem ofCoins_fmap {Q : Type} {R : Q → Type} (f : β → γ) (p : Coin.Prog Q R β) : ofCoins (f <$> p) = f <$> ofCoins p :=
  ofCoins_seq p _
/-- The distribution of the end or of the next message. -/
def adv : PartyProg G β → PMF (β ⊕ Sent G × (Got G → PartyProg G β))
  | .ret a => .pure (.inl a)
  | .coin n k => (unif (Fin (n + 1))).bind fun i => adv (k i)
  | .ask (.draw l) k => (l.pmf false).bind fun z => adv (k z)
  | .ask (.send m) k => .pure (.inr (m, k))
theorem advance_same (K : After F α) (p : PartyProg G β) (k : K.σ) :
    ((ofCoins (advance (F := F) false p)).serve K.around k).Same ((·, k) <$> sample (adv p)) := fun σ h s => by
  have e (q : PMF (β ⊕ Sent G × (Got G → PartyProg G β))) :
      lawWith h ((·, k) <$> sample q : Prog K.Z K.V _) s = q.map fun r => ((r, k), s) := by
    show q.bind _ = _; rfl
  rw [e]
  induction p with
  | ret a => rw [adv, PMF.pure_map]; rfl
  | coin n f ih => rw [adv, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
  | ask x f ih =>
    cases x with
    | draw l => rw [adv, PMF.map_bind]; exact congrArg (PMF.bind _) (funext ih)
    | send m => rw [adv, PMF.pure_map]; rfl
/-- The facts on a message of a program in shape. -/
def Shaped (n k : ℕ) : β ⊕ Sent G × (Got G → PartyProg G β) → Prop
  | .inl _ => True
  | .inr (m, f) => (m.echo = some .one ↔ n = 1) ∧ (∀ e ∈ m.echo, k < Echo.rank e ∧ e ≠ .final ∧ n ≠ 0) ∧
      ∀ r, Shape (n + 1) (m.echo.elim k Echo.rank) (f r)
theorem Shape.adv {n k} {p : PartyProg G β} (h : Shape n k p) : ∀ r ∈ (adv p).support, Shaped n k r := by
  induction h with
  | ret n k a => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; trivial
  | coin m f _ ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih i r hi
  | draw l f _ ih => intro r hr; obtain ⟨i, -, hi⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih i r hi
  | send m f a b c => intro r hr; cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨a, b, c⟩
theorem Shape.leaves {n k} {p : PartyProg G β} (h : Shape n k p) (x : Bool) :
    Leaves (Shaped n k) (ofCoins (advance (F := F) x p)) := by
  induction h with
  | ret n k a => trivial
  | coin m f _ ih => exact ih
  | draw l f _ ih => exact ih
  | send m f a b c => exact ⟨a, b, c⟩
end MoulinBlock.EngineWire
