import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Witness.Wide
/-! # A batch with guards

Four holders, two of them guards. The program seals the square of a bit in round 1 by its word. The rule seals an input of round 2, and
the square of this input goes with no seal. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.Guards
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false

def under (forced : List ℕ) (on : Bool) (c : Program) : Program := { c with plan.seals := some ⟨3#u32, false, vec (forced.map word), on⟩ }
def input : Step := { bare (word 2) (.Input (word 2)) .Bit (word 1) (one (word 2)) with
  mask := some (word 3), out := some (word 4), «public» := some (word 1) }
def free : Step := { kept .Bit 1 (square 4) 5 6 2 false with round := word 3 }
def mine (ready : ℕ) (op : Op) : Node := { wireOf .Bit 1 ready op with known := one (word 2) }
def m1 := [wireOf .Bit 1 0 (.Drawn (word 0) (word 0))]
def m2 := m1 ++ [wireOf .Bit 1 0 (.Drawn (word 1) (word 0)), wireOf .Bit 1 1 .Shown]
def m3 := m2 ++ [mine 0 (.Drawn (word 2) (word 0)), mine 2 .Shown]
def m4 := m3 ++ [wireOf .Bit 1 0 (.Drawn (word 1) (word 1)), wireOf .Bit 1 3 .Shown]
def t2 := [kept .Bit 1 (square 0) 1 2 0 false]
def reply (r : ℕ) : Shown := ⟨.Bit, word 1, word r, false⟩
def areas (k : ℕ) := [area .Source .Word 1, area .Mask .Word k]
def own : Region := { area .Mask .Word 1 with family := .Known (word 2) 0#u32 }
def d1 (on : Bool) := under [] on (made [] [] [] [] [])
def d2 := under [] true (made m1 [] [] [] [area .Source .Word 1])
def d3 (on : Bool) := under [0] on (made m2 t2 [reply 1] [row .Bit 1 (square 0) 2] (areas 1))
def d4 := under [0] false (made m3 (t2 ++ [input]) [reply 1, reply 2] [row .Bit 1 (square 0) 2] (areas 1 ++ [own]))
def d5 := under [0] false (made m4 (t2 ++ [input, free]) [reply 1, reply 2, reply 3] [row .Bit 1 (square 0) 2, row .Bit 1 (square 4) 6]
  (areas 2 ++ [own]))
attribute [local simp] under input free mine m1 m2 m3 m4 t2 reply areas own d1 d2 d3 d4 d5 c0
section
attribute [local simp] Call.next guard «seal» enrolled source Build.input listed' drawn drawnAs addNode need snoc made new unitOf slotOf knows Admits
  Inner room vec_val word_val zero_word wireOf area word_inj List.range_succ List.filter_cons keep masked sends bare head formWires reads starWires
  readyOf most node addShown newNode addStep addLine Sendable Shaped Panel Starred StarOk IsWire Here wire Binary Within square kept row
  terms parties seven then_eq pure_eq map_eq
theorem f1 : Call.next c0 (.guard 3#u32 false) = d1 false := by
  have : card 3#u32 = 2 := by decide
  simp (disch := first | decide | norm_num) [this]
theorem f2 : Call.next (d1 false) (.seal true) = d1 true := by simp (disch := first | decide | norm_num)
theorem f3 : Call.next (d1 true) (.source .All .Bit (word 1)) = d2 := by simp (disch := first | decide | norm_num)
theorem f4 : Call.next d2 (.keep (square 0) 7#u32 (word 0)) = d3 true := by simp (disch := first | decide | norm_num)
theorem f5 : Call.next (d3 true) (.seal false) = d3 false := by simp (disch := first | decide | norm_num)
theorem f6 : Call.next (d3 false) (.input (word 2) .Bit (word 1) (word 2)) = d4 := by
  have : card 0#u32 = 0 ∧ Nat.testBit 15 2 = true := by decide
  simp (disch := first | decide | norm_num) [this, one_val]
theorem f7 : Call.next d4 (.keep (square 4) 7#u32 (word 0)) = d5 := by simp (disch := first | decide | norm_num)
end
section
attribute [local simp] Call.Ok Call.cost Named Has head formWires reads starWires node made vec_val word_val wireOf room square kept bare word_inj
theorem built : Built d5 400 := by
  have b0 : Built c0 0 := by rw [c0, ← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built (d1 false) 1 := f1 ▸ b0.call _ trivial le_rfl (by norm_num)
  have b2 : Built (d1 true) 2 := f2 ▸ b1.call _ trivial le_rfl (by norm_num)
  have b3 : Built d2 100 := f3 ▸ b2.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num)) (by norm_num)
  have b4 : Built (d3 true) 199 := f4 ▸ b3.call _ (by simp (disch := first | decide | norm_num))
    (by simp (disch := first | decide | norm_num)) (by norm_num)
  have b5 : Built (d3 false) 200 := f5 ▸ b4.call _ trivial le_rfl (by norm_num)
  have b6 : Built d4 300 := f6 ▸ b5.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num)) (by norm_num)
  exact f7 ▸ b6.call _ (by simp (disch := first | decide | norm_num)) (by simp (disch := first | decide | norm_num)) (by norm_num)
end
theorem passes : (finish d5).isSome := by
  refine finish_passes built rfl vec_nil vec_nil ?_ ?_ (fun w hw => ?_) ?_ (.inl ?_) fun _ _ _ _ => nofun
  · simp (disch := first | decide | norm_num) [made, vec_val]
  · simp (disch := first | decide | norm_num) [made, vec_val, word_val, kept, bare]
  · have : w < 7 := by simpa (disch := first | decide | norm_num) [made, vec_val] using hw
    interval_cases w <;> simp (disch := first | decide | norm_num) [made, vec_val, word_val, node, wireOf]
  · simp (disch := first | decide | norm_num) [ServeOnce, made, vec_val, word_val, node, kept, bare, wireOf]
  · simp (disch := first | decide | norm_num) [made, vec_val, wireOf, PlainRing, kept, bare]
/-- finish accepts a program with guards. A place of round 1 is sealed, which only the word of the program does in a batch, an input is
sealed that this word does not name, and a kept place has no seal. -/
theorem accepted : ∃ c n, Built c n ∧ ∃ P ∈ finish c, (∃ p < P.steps.val.length, Sealed P p ∧ (step P p).round.val = 1) ∧
    (∃ p < P.steps.val.length, Sealed P p ∧ SendsLists (step P p) ∧ ∀ S ∈ P.seals, p ∉ nats S.forced.val) ∧
    ∃ p < P.steps.val.length, (step P p).kind = .Kept ∧ ¬ Sealed P p := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 passes
  obtain ⟨run, -, -, keeps, -⟩ := finish_ok built hP
  have s : P.seals = some ⟨3#u32, false, vec [word 0], false⟩ :=
    (finish_some hP).2.2.2 ▸ (OfKind.off (c := d5) (by rintro _ ⟨⟩; rfl)).weighed.checked.2
  have l : d5.plan.steps.val = t2 ++ [input, free] := vec_val (by simp)
  have e {p : ℕ} (hp : p < 3) : p < P.steps.val.length ∧ step P p = (t2 ++ [input, free])[p]! :=
    have x := l ▸ keeps.lists.2.1
    ⟨hp.trans_le x.length_le, prefix_get x hp⟩
  have f : nats (vec [word 0]).val = [0] := by simp [nats, vec_val, word_val]
  refine ⟨d5, _, built, P, hP, ⟨0, (e (by omega)).1, ⟨_, s, .inl (by simp [f])⟩, by simp [(e (p := 0) (by omega)).2, kept, bare, word_val]⟩,
    ⟨1, (e (by omega)).1, ⟨_, s, .inr ?_⟩, .inl ⟨word 2, by simp [(e (p := 1) (by omega)).2, bare]⟩, by simp [s, f]⟩,
    2, (e (by omega)).1, by simp [(e (p := 2) (by omega)).2, kept, bare], ?_⟩
  · simp [(e (p := 1) (by omega)).2, run.batch, bare, word_val, SendsLists]
  · simp [Sealed, guards, s, f, (e (p := 2) (by omega)).2, run.batch, kept, bare, word_val, SendsLists]

end Refine.SeedEngine.Batch.Build.Wide.Guards
