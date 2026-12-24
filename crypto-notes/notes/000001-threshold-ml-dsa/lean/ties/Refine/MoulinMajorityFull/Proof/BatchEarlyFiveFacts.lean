import Refine.MoulinMajorityFull.Proof.BatchCircuit
import Refine.MoulinMajorityFull.Proof.BatchEarlyFiveInit
import Refine.MoulinMajorityFull.Proof.OpenFit
open Common Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
open Classical Finset
open Refine.MoulinMajorityFull.Audit (Tab IsQ DrawnIs)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type}

structure FourFacts (p : Role G S) (At : ℕ → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (member : Bool)
    (DyAt : S → (ℕ → Fq) → Prop) (rOf : S → Broadcast G) (wordOf : S → Vals) (o : PartyState G) (sz : dealt.Sizes)
    (pts0 points : dealt.Points) (x : Self) (s : S) (r3 r4 : Broadcast G) (val2 : link.received.Received)
    (c8 : program.Program) (drawn : audit.Drawn) (dy : alloc.vec.Vec field.Fq) (lw mw : program.Wires)
    (circ : batch.Circuit) (e : PreCommit G (Outputs Affine × List OpenedRelation × ℕ)) : Prop where
  hat5 : At 5 x s
  hown : p.own s = o
  hr : rOf s = r3
  hword : wordOf s = r4.word
  hdy : ∃ dyv, DyAt s dyv ∧ Audit.Tab IsQ dy.val (if member then 0 else 5632 * t.attempts) dyv
  hdrawn : DrawnIs drawn t r3.audited r3.rows
  himages : link.received.Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar val2 3#usize
    ⦃ w => Audit.Tab IsQ w.val (1536 * t.attempts) (fun j => (r4.word j).2) ⦄
  hrun : ∃ (c5 c7 : program.Program) (m7 : Prog) (made pq : ℕ → Ys → ℕ → Fp) (cx : program.Wires) (vm : Wv),
    let M4 := fourModel sz pts0 (Key.ptsG t i o) t.attempts r3
    Prog.Is c5 M4 ∧ M4.Fine (Key.ptsG t i o) ∧ M4.Rooted ∧ M4.waiting = 0 ∧ 62716 * t.attempts ≤ M4.signs ∧
    M4.PreTake false (3136 * t.attempts) ∧ M4.Fits (2816 * t.attempts + newRoom t.attempts) ∧ M4.Spare (3136 * t.attempts) ∧
    Circ.Holds M4 cx (5632 * t.attempts) (fun _ => Key.ptsG t i o true) ∧
    Went (Key.ptsG t i o) c5 M4 c7 m7 (2816 * t.attempts + newRoom t.attempts) ∧ m7.waiting = 3136 * t.attempts ∧
    CircuitAt m7 circ t.attempts (M4.sign (Key.ptsG t i o)) made pq ∧ IsW c7 lw (wv lw) ∧ ¬ m7.Waits (wv lw) ∧
    m7.Has (wv lw) (2816 * t.attempts) (fun _ g => Key.ptsG t i o true (2816 * candidateOf t r3 (g / 2816) + g % 2816)) ∧
    (∀ j < 2816 * t.attempts, (wv lw).get m7.lists j = (wv cx).get M4.lists (2816 * candidateOf t r3 (j / 2816) + j % 2816)) ∧
    wv cx = ((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * t.attempts)).1 ∧
    (∀ ys (row : Row) (kept : ℕ → Fp) (lv : ℕ → ℕ), Steps (Key.ptsG t i o) ys M4 m7
      [batchingC row kept (M4.sign (Key.ptsG t i o)) t.attempts lv]
      [stage5 row kept (M4.sign (Key.ptsG t i o)) t.attempts lv (made · ys) (pq · ys)]) ∧
    Prog.Is c8 (m7.land (landedSums m7.waiting r4)) ∧ Ext c7 c8 ∧
    IsW c8 mw vm ∧
    vm = (((startOf sz pts0 (Key.ptsG t i o)).take true (5632 * t.attempts)).2.take true 2816).1 ∧
    ShowsAt t i o (fun a b => Outputs.map' (t.plan.eval t i o) a = b) (t.plan.eval t i o) (Key.plainTw t i o).p
      (Key.keptTw t i o).p
      (fun ys => stage5 t.row (Key.ptsG t i o true) (M4.sign (Key.ptsG t i o)) t.attempts (candidateOf t r3) (made · ys) (pq · ys))
      e (m7.land (landedSums m7.waiting r4)) 5
  hdealt : member = true → Key.DealtAt t i o pts0
  hhub : member = false → (pts0.plain : alloc.vec.Vec field.Fp).val = [] ∧ (pts0.kept : alloc.vec.Vec field.Fp).val = [] ∧
    (pts0.kept_q : alloc.vec.Vec field.Fq).val = []
  hmade : ∃ c0, SizesMade sz pts0 c0 points
  hsz : SizesIs sz t.plan
end Refine.MoulinMajorityFull.Batch
