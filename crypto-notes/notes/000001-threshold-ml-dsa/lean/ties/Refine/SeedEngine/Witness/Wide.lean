import Refine.SeedEngine.Proof.Program.Closed.Passes
/-! # Programs on the further rings that calls build

Four holders keep a star modulo 2^17, a product modulo P and a product of bits under the low bit of a source. A second program has
sources over K, F and P alone. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Wide
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
set_option linter.unusedSimpArgs false

def terms : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 1#usize⟩
def parties : Parties := ⟨15#u32, 0#u32, 7#u32, 3#u32, true⟩
theorem valid : Valid terms := by unfold Valid; simp [terms]
def z17 : Ring := .Z (word 17)
def star : Form := ⟨vec [], some (word 0), some (word 0, word 0)⟩
def square (a : ℕ) : Form := ⟨vec [(word a, word a)], none, none⟩
def area (u : Use) (unit : program.Unit) (len : ℕ) : Region := ⟨u, .All, unit, word 0, 0#u32, (word 0, word 0), none, false, word len, word 0⟩
def wireOf (ring : Ring) (count ready : ℕ) (op : Op) : Node := ⟨ring, word count, word ready, 0#u32, false, word 0, false, op⟩
def kept (ring : Ring) (count : ℕ) (f : Form) (a o u : ℕ) (read : Bool) : Step :=
  { bare (word 1) .Kept ring (word count) 7#u32 with form := some f, mask := some (word a), out := some (word o), «public» := some (word u),
                                                     read, slot := word 0 }
def row (ring : Ring) (count : ℕ) (f : Form) (o : ℕ) : Line := ⟨ring, word count, f, some (word o), none, some (word 0), ruled 0, none, vec [], word 0⟩
/-- The program with these lists. -/
def made (nodes : List Node) (steps : List Step) (publics : List Shown) (lines : List Line) (regions : List Region) : Program :=
  { new terms parties with plan.nodes := vec nodes, plan.steps := vec steps, plan.publics := vec publics, plan.lines := vec lines,
                           plan.regions := vec regions, refused := false }
theorem zero_word : (0#usize : Usize) = word 0 := word_eq rfl
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : word a = word b ↔ a = b :=
  ⟨fun e => by rw [← word_val ha, e, word_val hb], congrArg _⟩
theorem then_eq {α β : Type} (x : Makes α) (f : α → Makes β) (c : Program) : (x >>= f) c = f (x c).1 (x c).2 := rfl
theorem pure_eq {α : Type} (a : α) (c : Program) : (pure a : Makes α) c = (a, c) := rfl
theorem map_eq {α β : Type} (g : α → β) (x : Makes α) (c : Program) : (g <$> x) c = (g (x c).1, (x c).2) := rfl
theorem seven : card 7#u32 = 3 := by decide
theorem start : new terms parties = made [] [] [] [] [] := by
  have : card 3#u32 = 2 ∧ card 15#u32 = 4 := by decide
  simp [made, new, terms, parties, Within, seven, this]

def n1 := [wireOf z17 256 0 (.Drawn (word 0) (word 0))]
def n2 := n1 ++ [wireOf z17 256 0 (.Drawn (word 1) (word 0)), wireOf z17 256 1 .Shown]
def n3 := n2 ++ [wireOf .P 1 0 (.Drawn (word 2) (word 0))]
def n4 := n3 ++ [wireOf .P 1 0 (.Drawn (word 3) (word 0)), wireOf .P 1 1 .Shown]
def n5 := n4 ++ [wireOf .Bit 1 0 (.Drawn (word 4) (word 0))]
def n6 := n5 ++ [wireOf z17 1 0 (.Drawn (word 0) (word 256))]
def n7 := n6 ++ [wireOf .Bit 1 0 (.Low (word 7)), wireOf .Bit 1 1 .Shown]
def s2 := [kept z17 256 star 1 2 0 false]
def s4 := s2 ++ [kept .P 1 (square 3) 4 5 1 false]
def s7 := s4 ++ [kept .Bit 1 (square 6) 8 9 2 true]
def p2 : List Shown := [⟨z17, word 256, word 1, false⟩]
def p4 : List Shown := p2 ++ [⟨.P, word 1, word 1, false⟩]
def p7 : List Shown := p4 ++ [⟨.Bit, word 1, word 1, false⟩]
def l2 := [row z17 256 star 2]
def l4 := l2 ++ [row .P 1 (square 3) 5]
def l7 := l4 ++ [row .Bit 1 (square 6) 9]
def r1 (len : ℕ) := [area .Source (.Number (word 4)) len]
def r2 (len : ℕ) := r1 len ++ [area .Mask (.Number (word 4)) 256]
def r3 := r2 256 ++ [area .Source .Prime 1]
def r4 (len : ℕ) := r2 len ++ [area .Source .Prime 1, area .Mask .Prime 1]
def r5 (len : ℕ) := r4 len ++ [area .Source .Word 1]
def c0 := made [] [] [] [] []
def c1 := made n1 [] [] [] (r1 256)
def c2 := made n2 s2 p2 l2 (r2 256)
def c3 := made n3 s2 p2 l2 r3
def c4 := made n4 s4 p4 l4 (r4 256)
def c5 := made n5 s4 p4 l4 (r5 256)
def c6 := made n6 s4 p4 l4 (r5 257)
def c7 := made n7 s7 p7 l7 (r5 257)
attribute [local simp] n1 n2 n3 n4 n5 n6 n7 s2 s4 s7 p2 p4 p7 l2 l4 l7 r1 r2 r3 r4 r5 c0 c1 c2 c3 c4 c5 c6 c7
theorem e1 : Call.next c0 (.source .All z17 (word 256)) = c1 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons]
theorem e2 : Call.next c1 (.keep star 7#u32 (word 0)) = c2 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, square, kept, row, terms, parties, seven, then_eq, pure_eq, map_eq]
theorem e3 : Call.next c2 (.source .All .P (word 1)) = c3 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons]
theorem e4 : Call.next c3 (.keep (square 3) 7#u32 (word 0)) = c4 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, square, kept, row, terms, parties, seven, then_eq, pure_eq, map_eq]
theorem e5 : Call.next c4 (.source .All .Bit (word 1)) = c5 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons]
theorem e6 : Call.next c5 (.source .All z17 (word 1)) = c6 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons]
theorem e7 : Call.next c6 (.keepUnder (square 6) 7#u32 (word 0) (word 7)) = c7 := by
  simp (disch := first | decide | norm_num) [Call.next, source, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, Inner, room, vec_val, word_val,
    zero_word, wireOf, area, word_inj, List.range_succ, List.filter_cons, keep, masked, sends, bare, head, formWires, reads, starWires, readyOf, most, node, addShown, newNode, addStep, Build.enrolled, addLine, Sendable,
    Shaped, Panel, Starred, StarOk, IsWire, Here, wire, Binary, Within, star, square, kept, row, terms, parties, seven, then_eq, pure_eq, map_eq, keepUnder, low, region]
theorem ok17 : RingOk z17 := .inr (.inl ⟨_, .inl rfl, by rw [word_val] <;> norm_num, by rw [word_val] <;> norm_num⟩)
theorem built : Built c7 7000 := by
  have b0 : Built c0 0 := by rw [c0, ← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built c1 1000 := e1 ▸ b0.call _ ok17 (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  have b2 : Built c2 3000 := e2 ▸ b1.call _ (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17])
    (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  have b3 : Built c3 3100 := e3 ▸ b2.call _ (.inr (.inr (.inl rfl))) (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  have b4 : Built c4 3200 := e4 ▸ b3.call _ (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17])
    (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  have b5 : Built c5 3300 := e5 ▸ b4.call _ (.inl (.inl rfl)) (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  have b6 : Built c6 3400 := e6 ▸ b5.call _ ok17 (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)
  exact e7 ▸ b6.call _ (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17])
    (by simp (disch := first | decide | norm_num) [Call.Ok, Call.cost, Named, Has, head, formWires, reads, starWires, node, made, vec_val, word_val, wireOf, room, star, square, kept, bare, z17]) (by norm_num)

theorem passes : (finish c7).isSome := by
  refine finish_passes built rfl vec_nil vec_nil ?_ ?_ (fun w hw => ?_) ?_ (.inr ⟨?_, (fun _ a => by cases (vec_nil ▸ a : _ ∈ [])), .inl rfl⟩) fun _ _ _ _ => nofun
  · simp (disch := first | decide | norm_num) [made, vec_val]
  · simp (disch := first | decide | norm_num) [made, vec_val, word_val, kept, bare]
  · have : w < 10 := by simpa (disch := first | decide | norm_num) [made, vec_val] using hw
    interval_cases w <;> simp (disch := first | decide | norm_num) [made, vec_val, word_val, node, wireOf]
  · simp (disch := first | decide | norm_num) [ServeOnce, made, vec_val, word_val, node, kept, wireOf, row, reads, formWires, starWires, star, square, word_inj,
      List.filter_cons]
  · simp (disch := first | decide | norm_num) [made, vec_val, wireOf]
theorem wide_passes : ∃ c n, Built c n ∧ (finish c).isSome ∧ c.plan.parties.folds ∧ (∃ L ∈ c.plan.lines.val, L.ring = zRing 17 ∧ L.form.star.isSome) ∧
    (∃ L ∈ c.plan.lines.val, L.ring = .P) ∧ ∃ s ∈ c.plan.steps.val, ∃ a ∈ s.mask, ∃ w, (node c.plan a.val).op = .Low w :=
  ⟨c7, _, built, passes, rfl, ⟨row z17 256 star 2, by simp (disch := first | decide | norm_num) [made, vec_val], rfl, rfl⟩,
    ⟨row .P 1 (square 3) 5, by simp (disch := first | decide | norm_num) [made, vec_val], rfl⟩, kept .Bit 1 (square 6) 8 9 2 true,
    by simp (disch := first | decide | norm_num) [made, vec_val], word 8, rfl, word 7, by simp (disch := first | decide | norm_num) [made, vec_val, word_val, node, wireOf]⟩

/-! ## outside -/
def o1 := made [wireOf .K 1 0 (.Drawn (word 0) (word 0))] [] [] [] [area .Source .Word 4]
def o2 := made [wireOf .K 1 0 (.Drawn (word 0) (word 0)), wireOf .F 1 0 (.Drawn (word 1) (word 0))] [] [] []
  [area .Source .Word 4, area .Source .String 11]
def o3 := made [wireOf .K 1 0 (.Drawn (word 0) (word 0)), wireOf .F 1 0 (.Drawn (word 1) (word 0)), wireOf .P 1 0 (.Drawn (word 2) (word 0))]
  [] [] [] [area .Source .Word 4, area .Source .String 11, area .Source .Prime 1]
theorem outside_passes : ∃ c n, Built c n ∧ (outside c).isSome ∧ c.plan.nodes.val.map (·.ring) = [.K, .F, .P] := by
  have g1 : Call.next c0 (.source .All .K (word 1)) = o1 := by
    simp (disch := first | decide | norm_num) [o1, Call.next, source, Inner, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, room, vec_val, word_val, zero_word, wireOf, area,
    word_inj, List.range_succ, List.filter_cons]
  have g2 : Call.next o1 (.source .All .F (word 1)) = o2 := by
    simp (disch := first | decide | norm_num) [o1, o2, Call.next, source, Inner, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, room, vec_val, word_val, zero_word, wireOf, area,
    word_inj, List.range_succ, List.filter_cons]
  have g3 : Call.next o2 (.source .All .P (word 1)) = o3 := by
    simp (disch := first | decide | norm_num) [o2, o3, Call.next, source, Inner, drawn, drawnAs, addNode, need, snoc, made, new, z17, unitOf, slotOf, knows, Admits, room, vec_val, word_val, zero_word, wireOf, area,
    word_inj, List.range_succ, List.filter_cons]
  have b0 : Built c0 0 := by rw [c0, ← start]; exact .new terms parties 0 valid (.inl rfl) (by norm_num)
  have b1 : Built o1 100 := g1 ▸ b0.call _ (.inl (.inr (.inr (.inl rfl)))) (by simp (disch := first | decide | norm_num) [Call.cost, room, word_val]) (by norm_num)
  have b2 : Built o2 200 := g2 ▸ b1.call _ (.inl (.inr (.inr (.inr rfl)))) (by simp (disch := first | decide | norm_num) [Call.cost, room, word_val]) (by norm_num)
  have b3 : Built o3 300 := g3 ▸ b2.call _ (.inr (.inr (.inl rfl))) (by simp (disch := first | decide | norm_num) [Call.cost, room, word_val]) (by norm_num)
  refine ⟨o3, _, b3, ?_, by simp (disch := first | decide | norm_num) [o3, made, vec_val, wireOf]⟩
  rw [outside, if_pos (by simp (disch := first | decide | norm_num) [o3, made, new, vec_val, wireOf])]; rfl

end Refine.SeedEngine.Batch.Build.Wide
