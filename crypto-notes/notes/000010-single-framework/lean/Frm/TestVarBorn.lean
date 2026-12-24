import Frm.TestBox
import Frm.DlGen
/-! Tests of the condition that records are created by calls of the adversary, with sources whose state counts these calls. -/
namespace Frm.Test.Born
open Skel Skel.Dist Frm.Dl

/-- After s calls a read of record g gives f s g and moves the state by c. A call returns the number of calls before it. -/
abbrev On (f : Nat → Nat → Option (Nat × Nat)) (c : Nat := 0) :=
  Born (Pt := Unit) (.pure 0) (fun s q => .pure (f s q.2, s + c)) fun s (_ : Unit) => .pure (s, s + 1)

private theorem supp {α : Type} (x : α) : (Dist.pure x).Supp x := ⟨1, List.mem_singleton.2 rfl, by decide +kernel⟩
private theorem inj {α : Type} {x y : α} (h : Dist.pure x = .pure y) : x = y := supp_pure (h ▸ supp x)
private theorem ok {f c} (Z : On f c) : Z.Ok 0 ∧ Z.Ok 1 ∧ Z.Ok 2 :=
  have a := Z.ok0 0 (supp _); have b := Z.okS 0 () _ (supp _) a; ⟨a, b, Z.okS 1 () _ (supp _) b⟩
private theorem read {f} (Z : On f) {s g z} (h : Z.Ok s) (e : f s g = some z) : Z.entry s g = some z ∧ Z.Live s g :=
  have ⟨_, a, b⟩ := Z.read s () g h; b z ((congrArg Prod.fst (inj a)).symm.trans e)

/-- Record 3 can be read from the first call on, and has the public data 1 and the value 7. -/
def late (s g : Nat) : Option (Nat × Nat) := if 0 < s ∧ g = 3 then some (1, 7) else none
def lateBorn : On late where
  entry := late
  val s g := (late s g).map (·.2)
  Live s g := 0 < s ∧ g = 3
  born _ c := if c = 0 then some 3 else none
  Ok _ := True
  ok0 _ _ := trivial
  okS _ _ _ _ _ := trivial
  start _ _ h := by cases supp_pure h; omega
  read s _ g _ := ⟨_, rfl, fun z e => ⟨e, Decidable.byContradiction fun h => by simp [late, h] at e⟩⟩
  keep s _ _ g z h e := by cases supp_pure h; grind [late]
  live s _ _ g h e := by cases supp_pure h; grind
  link s g z e := by simp [e]
  stay s _ _ g z h e := by cases supp_pure h; grind [late]
  fixed s _ _ g h e := by cases supp_pure h; grind [late]

/-- This source meets the condition, and only with the first call as the one that creates record 3, whose value is then 7. -/
theorem created : Nonempty (On late) ∧ ∀ Z : On late, Z.born () 0 = some 3 ∧ Z.val 1 3 = some 7 ∧ Z.val 0 3 ≠ some 8 ∧
    ∀ g, Z.born () 1 = some g → Z.val 2 g ≠ none := by
  refine ⟨⟨lateBorn⟩, fun Z => ?_⟩
  have r := read Z (g := 3) (ok Z).2.1 rfl
  have v := Z.link _ _ _ r.1
  refine ⟨(Z.live 0 () _ 3 (supp _) r.2).resolve_left (Z.start 0 3 (supp _)), v, fun h => ?_, fun g h e => ?_⟩
  · cases v.symm.trans (Z.stay 0 () _ 3 8 (supp _) h)
  · have := Z.fixed 1 () _ g (supp _) h; rw [e] at this; cases this

/-- A source fails the condition if a record can be read at the start, if a read changes the state, or if a record changes. -/
theorem refused : (On (fun _ _ => some (1, 7)) → False) ∧ (On (fun _ _ => none) 1 → False) ∧
    (On (fun s g => if 0 < s ∧ g = 3 then some (s, 7) else none) → False) := by
  refine ⟨fun Z => Z.start 0 0 (supp _) (read Z (ok Z).1 rfl).2, fun Z => ?_, fun Z => ?_⟩
  · have ⟨_, a, _⟩ := Z.read 0 () 0 (ok Z).1; cases congrArg Prod.snd (inj a)
  · cases (Z.keep 1 () _ 3 _ (supp _) (read Z (ok Z).2.1 rfl).1).symm.trans (read Z (ok Z).2.2 rfl).1

end Frm.Test.Born
