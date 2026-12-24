import Refine.SeedEngine.Proof.Program
import Refine.SeedEngine.Witness.Wide
/-! # The builder gives a plan on fields -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide.OnBits
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false
def m1 := [wireOf .Bit 1 0 (.Drawn (word 0) (word 0))]
def m2 := m1 ++ [wireOf .Bit 1 0 (.Drawn (word 1) (word 0)), wireOf .Bit 1 1 .Shown]
def d1 := made m1 [] [] [] [area .Source .Word 1]
def d2 := made m2 [kept .Bit 1 (square 0) 1 2 0 false] [⟨.Bit, word 1, word 1, false⟩] [row .Bit 1 (square 0) 2] [area .Source .Word 1, area .Mask .Word 1]
theorem f1 : Call.next c0 (.source .All .Bit (word 1)) = d1 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, square, kept, row, terms, parties, seven, then_eq, pure_eq, map_eq, keepUnder, low, region, d1, d2, m1, m2, c0]
theorem f2 : Call.next d1 (.keep (square 0) 7#u32 (word 0)) = d2 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, square, kept, row, terms, parties, seven, then_eq, pure_eq, map_eq, keepUnder, low, region, d1, d2, m1, m2, c0]
theorem bits_built : Built d2 200 := by
  have b0 : Built c0 0 := by rw [c0, ← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built d1 100 := f1 ▸ b0.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17, d1, d2, m1, m2, c0]) (by norm_num)
  exact f2 ▸ b1.call _ (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17, d1, d2, m1, m2, c0]) (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17, d1, d2, m1, m2, c0]) (by norm_num)
theorem bits_pass : (finish d2).isSome ∧ ∀ n ∈ d2.plan.nodes.val, n.ring = .Bit := by
  refine ⟨finish_passes bits_built rfl vec_nil vec_nil ?_ ?_ (fun w hw => ?_) ?_ (.inr ⟨?_, (fun _ a => by cases (vec_nil ▸ a : _ ∈ [])), .inl rfl⟩) fun _ _ _ _ => nofun, ?_⟩
  · simp (disch := first | decide | norm_num) [d2, made, vec_val]
  · simp (disch := first | decide | norm_num) [d2, made, vec_val, word_val, kept, bare]
  · have : w < 3 := by simpa (disch := first | decide | norm_num) [d2, m2, m1, made, vec_val] using hw
    interval_cases w <;> simp (disch := first | decide | norm_num) [d2, m2, m1, made, vec_val, word_val, node, wireOf]
  · simp (disch := first | decide | norm_num) [ServeOnce, d2, m2, m1, made, vec_val, word_val, node, kept, wireOf, row, reads, formWires, starWires, star, square, word_inj, List.filter_cons]
  · simp (disch := first | decide | norm_num) [d2, m2, m1, made, vec_val, wireOf]
  · simp (disch := first | decide | norm_num) [d2, m2, m1, made, vec_val, wireOf]
/-- finish accepts a program whose plan lies on fields. In the proof it squares a source of bits. -/
theorem accepted (w : Words64) : ∃ c n, Built c n ∧ ∃ P ∈ finish c, OnFields P := by
  obtain ⟨P, hP⟩ := Option.isSome_iff_exists.1 bits_pass.1
  exact ⟨d2, 200, bits_built, P, hP, ((closes_holds w _ _ bits_built).2 P hP).2.2.2.2 (fun n h => .inl (bits_pass.2 n h)) rfl⟩
end Refine.SeedEngine.Batch.Build.Wide.OnBits
