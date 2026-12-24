import RimeEarned.Witness.Claims
import RimeCapped.Witness.Any.RowsLive
import RimeEarned.Proof.Until
/-! # A known piece loses each game -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Common RimeCapped Row

theorem discard_eq {Q α : Type} {R : Q → Type} (p : Prog Q R α) : discard p = p >>= fun _ => pure () := rfl
theorem below_map {Q : Type} {R : Q → Type} (p : Prog Q R Prop) {A : Prop → Prop} (i : ∀ a : Prop, a → A a) : p.Below (A <$> p) := by
  simpa using Prog.Below.map p (A := id) (B := A) i

theorem wins : Wins := by
  refine ⟨fun ρ pr D U u i cp w x msg => (RimeCapped.Wit.wins ρ D i w x msg).1.trans (pr_aside_le _ ?_),
    fun G pr D U u late cp w x msg => (Any.Wit.wins G D w x msg).1.trans (pr_aside_le _ ?_)⟩
  · refine .right _ fun a => .right _ fun o => ?_
    rcases o with _ | ⟨y, l⟩
    · exact .refl _
    simp only [Option.elim, RimeCapped.Wit.guess, sentBy, RimeCapped.Wit.hash, digest, challengeOf, discard_eq,
      via_bind, via_call, via_pure, serve_seq, serve_call, serve_pure, party, turned, step, answer, after, start, bind_assoc, pure_bind, map_pure,
      bind_map_left, Option.isSome_none, Bool.false_eq_true, if_false]
    refine .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => below_map _ fun _ h => ⟨⟨Nat.zero_le _, Nat.zero_le _⟩, h⟩
  · refine .right _ fun a => .right _ fun k => .right _ fun c => ?_
    simp only [Option.elim, Any.Wit.guess, Any.Wit.blank, guessAny, Any.Wit.hash, digest, challengeOf, discard_eq,
      via_bind, via_call, via_pure, serve_seq, serve_call, serve_pure, AnySet.party, AnySet.turned, AnySet.step, Any.answer, AnySet.after,
      AnySet.start, bind_assoc, pure_bind, map_pure, bind_map_left, Option.isSome_none, Bool.false_eq_true, if_false]
    refine .right _ fun _ => .right _ fun _ => .right _ fun _ => .right _ fun _ => .map _ fun _ h =>
      ⟨⟨fun _ => h.1, fun _ => Nat.zero_le _, Nat.zero_le _⟩, h.2⟩

theorem guessAny_counted {G : Sharing} {U : Type} (D : Any.Draws G) (u : Any.Party G × U) (x msg) : AnySet.Counted D (guessAny D u x msg) 4 1 := fun _ =>
  ⟨⟨zero_le, fun _ => ⟨(by decide : 1 ≤ 4), fun _ => ⟨(by decide : 1 ≤ 3), fun _ => ⟨(by decide : 1 ≤ 2), fun _ => ⟨le_refl 1, fun _ => trivial⟩⟩⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
end RimeEarned.Wit
