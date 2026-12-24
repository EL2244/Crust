import Selection.Proof.Seeds.Calls
import Selection.Spec.Seeds.Meaning
/-! The answers of the games have the format for which calls are counted. -/
namespace Selection.Seeds
open Faest
open Faest.Prog hiding pure bind

theorem all_named {O : Sig} {α : Type} (p : Prog O α) (l : List Nat) :
    All (fun z => z.map (·.1) = l) (mapList (fun v => p.bind fun k => .pure (v, k)) l) := by
  induction l with
  | nil => exact rfl
  | cons v l ih => exact all_bind.2 (all_any fun _ => ih.bind fun z hz => by simp [hz])

theorem formatsPinned : FormatsPinned := fun _ _ _ _ _ _ =>
  ⟨fun _ => ⟨always_iff.2 (all_any fun _ => all_any fun _ => (walk_format ..).bind fun _ h => h),
    always_iff.2 (all_any fun _ => all_bind.2 ((all_named ..).bind fun _ h => (all_named ..).bind fun _ h' => ⟨h, h'⟩))⟩,
    fun _ => always_iff.2 (prfWorld_fits _ _)⟩

end Selection.Seeds
