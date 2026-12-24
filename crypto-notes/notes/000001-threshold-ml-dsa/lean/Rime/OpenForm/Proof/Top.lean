import Rime.OpenForm.Proof.Lift
import Rime.OpenForm.Proof.MoveTop
import Rime.OpenForm.Proof.Party
/-! # The bound on forgery in the open form -/
noncomputable section
namespace Rime.Tie.OpenTie.Outer
open Classical Finset Function Shared.Games Shared.GamesRime Common Common.Hop Rime.Bound Rime.Keygen Rime.Encoding
open Rime.Open (setting signer)

theorem bound : Bound := fun ℓ hℓ W U i y f oy k c v N u w hw A b n => by
  obtain ⟨l, m⟩ := least ℓ hℓ W w A hw
  refine ⟨le_party hℓ f oy u hw A b.1 b.2 n, (l k c).trans (sum_le_sum fun h hh => ?_)⟩
  exact le_party (W := counting W h) hℓ ⟨(mem_sdiff.1 hh).2, f.sub, f.lead, f.small, f.sound⟩ oy u (m h).1 _ b.1
    ((m h).2.1 v b.2) ((m h).2.2 N n)
theorem each_of {P : ∀ {I Q α : Type} {R : Q → Type}, (Q → Bool) → (I → Prog Q R α) → Gains → Prop}
    (h : ∀ (I Q α : Type) (R : Q → Type) o (A : I → Prog Q R α) v, P o A v → Pos v ∧ v.Bounds o A) : Each P :=
  fun ℓ hℓ W U i y f oy k c v N u w hw A p => bound ℓ hℓ W U i y f oy k c v N u w hw A (h _ _ _ _ _ _ _ p)
theorem lifts : Lifts := fun _ _ w =>
  ⟨lifted_down (Φ := shakes w) _ _ (fun z => by cases z <;> rfl) (fun _ => nofun) fun z _ => by cases z <;> rfl, lifted_moved w,
    fun A N n => ⟨pass_sends _ A n, fun h => Moves.move_sends h A N n⟩⟩
theorem claims : Claims :=
  ⟨bound, each_of (by rintro I Q α R o A _ ⟨q, rfl, c⟩; exact ⟨pos_counted q, (tools.meets _ _ _ _ _).1 A q c⟩),
    each_of (by rintro I Q α R o _ _ ⟨F, q, d, h, rfl, rfl, c⟩; exact ⟨pos_quantum q d h, (tools.meets _ _ _ _ _).2 F q d h c⟩), lifts⟩
end Rime.Tie.OpenTie.Outer
