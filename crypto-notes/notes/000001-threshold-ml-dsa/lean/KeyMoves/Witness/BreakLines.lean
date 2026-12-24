import KeyMoves.Witness.Premises

/-! # A control on the number of bad lines

* `two_lines_give_key`: `Realizes` fails if an honest place takes a list with `f + 1` bad lines. The adversary reads the key from their points.

The course reads no table, so it holds on all tables. It runs for one key other than zero, against the written simulator, and `C⁺` keeps its `f` lines. -/
namespace KeyMoves.Witness
open Finset Function Common

/-- A place takes a list, and it counts the bad lines only if `b` holds. -/
def enterIf (b : Bool) : Steps := fun _ D C k x st => match x with
  | .enter p K j => do
    guard (D.named p = false ∧ (st.place p).seat.isNone ∧ K.line j = some (p, p) ∧ (K.setting, K.epoch) = D.home p ∧ K.Ok D ∧ (b → #(K.bad D) ≤ K.f))
    pure ([], st.put p { st.place p with seat := some (K, j) })
  | x => step D C k x st
theorem enterIf_true : enterIf true = model := by
  funext T D C k x st; cases x <;> first | rfl | simp only [enterIf, step, enter, forall_const]
/-- On a list with too many bad lines `C⁺` holds `f` of them. -/
def fewPicks {T : Sorts} (D : Design T) : Picks T := ⟨fun K => if K.Admissible D then (picks D).plus K else least K.f (K.bad D), (picks D).own⟩
theorem fewPicks_ok {T : Sorts} (D : Design T) : (fewPicks D).Ok D := ⟨fun K h => by simpa only [fewPicks, if_pos h] using (picks_ok D).plus K h, (picks_ok D).own⟩
/-- A dealer gives the key `(5, 7)` to four lines. The adversary reads the points of the lines 3 and 4, and compares the value at 0 with the key. -/
def twoPoints : Environment T₀ Bool :=
  making [.enter 1 (com 0 0 4) 1, .bear 1 ⟨com 0 0 4, .whole, ∅, 0, [], true, [0, (3, 4)]⟩ (5, 7), .keepFirst 1 1] <|
    .ask (.badPoint 1 1 3) fun a => .ask (.badPoint 1 1 4) fun b =>
      .ret (rings.through {3, 4} (fun j => vec (((if j = 3 then a else b).map (·.1)).getD [])) 0 = (5, 7))
/-- **`f + 1` bad lines give the key.** Two bad lines among four give it in the real world, and zero in the ideal one, on each table. The theorem speaks of
one key, the written simulator and these sets `C⁺`. -/
theorem two_lines_give_key : ¬ RealizesIn (enterIf false) := by
  refine not_realizesIn_bit (q₁ := 0) (q₂ := 0) (q₃ := 0) twoPoints (design_ok [3, 4]) (fewPicks_ok _) ?_ ?_ ?_ (by simp)
    (all_tables (by decide +kernel)) (all_tables (by decide +kernel)) <;> repeat first | exact trivial | refine ⟨le_rfl, fun _ => ?_⟩
/-- The unchanged step refuses this list. -/
theorem enter_refused : ((refuse (.enter 1 (com 0 0 4) 1)).ends (model.beside [3, 4]) table).isSome := by decide +kernel

end KeyMoves.Witness
