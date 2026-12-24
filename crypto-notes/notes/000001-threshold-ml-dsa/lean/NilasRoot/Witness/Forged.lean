import NilasRoot.Proof.Nilas
import Nilas.Witness.Vouches
/-! # The forged branch is not empty at Nilas's forms -/
noncomputable section
namespace NilasRoot.Toy
open Classical Function Common ShortLived.Witness
open Nilas.Witness (lax)

/-- A list of two places with the key of party 0, and a certificate for the key vector 0. -/
def zeroCert (a : Rho × Mat) : Vouched lax := ⟨⟨2, 2, 0, [(), ()]⟩, [1, 2], a.1, high 0, ⟨0, 0, []⟩, [(), ()]⟩
/-- With an identity scheme that takes every vouch, and under each fixed choice of the hashes, the approver's test passes, a
signature passes under the key that it returns, and the honest party on the list approved nothing. -/
def ForgedHolds : Prop := ∀ (P : Nilas.Params) (a : Rho × Mat) (g : (x : Nilas.Point Unit P.b) → x.Ans), P.T = 2 →
  ∃ (f : Fields) (s : Signed), s.sigs.length = 1 ∧ fixed g (testVouches P lax (zeroCert a)) = .pure (some f) ∧
    fixed g (testSigned P lax a f s) = .pure True ∧
    (nilasLeaf P lax 1).unapproved (zeroCert a) f s ((a, [((), ())]), ⟨[((), ())], [], fun _ => none, 0, []⟩)

theorem forgedHolds : ForgedHolds := by
  intro P a g h
  have e : ∀ x, fixed g (Nilas.hashH x : Nilas.Code Unit P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have ok : (⟨2, 2, 0, [(), ()]⟩ : Nilas.Committee Unit).Ok := by unfold Nilas.Committee.Ok; decide
  refine ⟨⟨g (.list (zeroCert a).L), a.1, high 0, ⟨0, 0, []⟩, by decide⟩,
    ⟨a.2, 0, [], [], [zeroAt (fun x => g (.h x)) a (Nilas.formatted [] [])]⟩, rfl, ?_, ?_, ?_⟩
  · rw [testVouches, dif_pos (by simp [zeroCert, h, ok])]
    simp [zeroCert, fixed_bind, fixed_call, Nilas.G, Nilas.onH, Nilas.Committee.key, List.mapM_cons, Prog.via,
      Ladder.pure_def, fixed]
  · have k : Fields.key ⟨g (.list (zeroCert a).L), a.1, high 0, ⟨0, 0, []⟩, by decide⟩ a
        ⟨a.2, 0, [], [], [zeroAt (fun x => g (.h x)) a (Nilas.formatted [] [])]⟩ = PK.of a 0 := by simp [Fields.key, PK.of]
    rw [testSigned, k, fixed_bind, Nilas.Witness.fixed_all g (fun x hx => by
      rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, fixed_pure]
    congr 1
    simp
  · exact ⟨1, by simp [zeroCert], 0, ((), ()), rfl, by simp, by simp [zeroCert, Nilas.Committee.key],
      by simp [Nilas.State.approvals]⟩
end NilasRoot.Toy
