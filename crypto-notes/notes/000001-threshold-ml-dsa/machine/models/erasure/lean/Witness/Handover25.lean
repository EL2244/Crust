import Witness.Handover
/-! A full move at 17 of 25, with eight corrupt places in each committee. -/
namespace Lc.Ex25
abbrev A := Act (Fin 50) (Fin 2) (Fin 1) (Fin 2)
def part (a n : Nat) : List (Fin 50) := (List.range' a n).map (Fin.ofNat 50)
def S : Setting (Fin 50) (Fin 2) (Fin 1) (Fin 2) :=
  ⟨fun c => part (25 * c.val) 25, fun _ => 17, fun _ => 8, (·.val), id, fun _ => 0, fun r => if r = 0 then none else some 0, fun _ => true, fun _ => true⟩
theorem wf : S.WF := ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩
def each (l : List (Fin 50)) (f : Fin 50 → List A) : List A := l.flatMap f
def olds := part 0 17
def news := part 25 17
def move : List A :=
  each (part 17 8) (fun h => [.corrupt h 0 true true]) ++ each (part 42 8) (fun h => [.corrupt h 1 true true]) ++
  each olds (fun h => [.apprKG h 0, .admitN h 0, .echoN h 0]) ++ each olds (fun h => [.store h 0 [], .echoS h 0]) ++
  each olds (fun h => [.mark h 0, .admitB h 0]) ++ [.make 0 [], .sign 0 olds] ++
  each news (fun h => [.apprNew h 1 0, .admitN h 1, .echoN h 1]) ++ each olds (fun h => [.apprOld h 1 0, .admitO h 1 0, .echoO h 1 0]) ++
  each olds (fun h => [.deal h 1 0 olds]) ++ [.make 1 olds] ++ each news (fun h => [.store h 1 olds, .echoS h 1]) ++
  each (part 25 9) (fun h => [.mark h 1, .admitB h 1]) ++ [.sign 1 (part 25 9 ++ part 42 8)] ++
  each olds (fun h => [.getFile h 1, .ret1 h 0 1, .ret2 h 0 1, .ret3 h 0 1, .ret4 h 0 1]) ++ each olds fun h => [.corrupt h 0 false false]
/-- The key file exists and the new sharing stands, with 17 honest holders; a later read of the 17 honest old places
has captured nothing; eight places of each committee are captured. -/
theorem full_move : ∃ t, Reach S Ex.prim t ∧ (t.kf 1 && decide (stands S t 1) &&
    decide (∀ h ∈ olds, t.share h 0 = none ∧ t.keys h 0 = false ∧ t.adv h 0 = true ∧ t.cap h 0 = false) &&
    decide (∀ h ∈ news, t.share h 1 = some 1 ∧ t.adv h 1 = false) && decide ((S.mem 0).countP (t.cap · 0) = 8) &&
    decide ((S.mem 1).countP (t.cap · 1) = 8)) = true :=
  check_reach S Ex.prim _ move init .init (by decide +kernel)
#print axioms wf
#print axioms full_move
end Lc.Ex25
