import Refine.MoulinHelped.Proof.Decode.Spec
open MoulinHelped
/-! # Runs that meet the premises, as claims -/
noncomputable section
namespace Refine.Helped.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset

abbrev seven : Setup := ⟨7, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 5, fun _ => .c32, fun _ => 2⟩
def partyAt (s : ℕ) : Party seven := Fin.ofNat 7 (s - 1)
def vecOf {α : Type} (l : List α) (h : l.length ≤ 7 := by decide) : alloc.vec.Vec α := .from l (h.trans (by scalar_tac))
def sliceOf {α : Type} (l : List α) (h : l.length ≤ 7 := by decide) : Slice α := .from l (h.trans (by scalar_tac))
def allParties : List U8 := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]
def twoLies : decode.Misfit := ⟨vecOf allParties, 2#usize,
  vecOf [.P (vecOf [9#u64, 2#u64, 3#u64, 4#u64, 5#u64, 6#u64, 7#u64]), .Q (vecOf [1#u32, 0#u32, 9#u32, 16#u32, 25#u32, 36#u32, 49#u32])]⟩
def oneLie : decode.Misfit := ⟨vecOf [1#u8, 2#u8, 3#u8, 6#u8, 7#u8], 2#usize,
  vecOf [.P (vecOf [1#u64, 2#u64, 3#u64, 6#u64, 7#u64]), .Q (vecOf [5#u32, 4#u32, 9#u32, 36#u32, 49#u32])]⟩
def Lied (m : decode.Misfit) (L : Finset (Party seven)) : Prop := Formed 7 (seven.f 0) m ∧ Reads 0 partyAt m (pointsOf m) ∧
  Finding.Fair 0 L L (partiesOf partyAt m.parties.val) { misfit := some (pointsOf m) }
def Gives (m : decode.Misfit) (pairs : Slice (U8 × U8)) (narrow : Bool) (names : List U8) (misfits : Bool) (suspects : List U8) :
    Prop := ∃ r, decode.judge m (sliceOf []) pairs narrow = ok r ∧ r.names.val = names ∧ r.misfits = misfits ∧ r.suspects.val = suspects

structure JudgeMet : Prop where
  committee : Committee seven 0 7 5 partyAt
  lied : Lied twoLies {partyAt 1, partyAt 2} ∧ Lied oneLie {partyAt 1}
  names : Gives twoLies (sliceOf []) false [1#u8, 2#u8] false []
  suspects : Gives oneLie (sliceOf []) true [] true [1#u8] ∧ Gives oneLie (sliceOf []) false [] true []
  paired : Gives oneLie (sliceOf [(4#u8, 5#u8)]) true [1#u8] false []
  refuses : ∀ m ∈ [{ oneLie with parties := vecOf [2#u8, 1#u8, 3#u8, 6#u8, 7#u8] },
      { oneLie with values := vecOf [.Q (vecOf [5#u32, 4#u32, 9#u32, 36#u32])] }],
    (¬ Rising m.parties.val ∨ ∃ c ∈ m.values.val, decode.Column.len c ≠ ok (alloc.vec.Vec.len m.parties)) ∧
      Gives m (sliceOf []) true [] false []
  decodes : ∀ xs ys, xs = sliceOf [1#u32, 2#u32, 3#u32, 6#u32, 7#u32] → ys = sliceOf [5#u32, 4#u32, 9#u32, 36#u32, 49#u32] →
    decode.decode field.Fq.Insts.Moulin_coreFieldScalar xs ys 2#usize 1#usize = ok (some (vecOf [0#u32, 0#u32, 1#u32])) ∧
    decode.decode field.Fq.Insts.Moulin_coreFieldScalar xs ys 2#usize 0#usize = ok none

def PlanMet : Prop := let L : Finset (Party seven) := {partyAt 1, partyAt 4}; let all := sliceOf allParties
  L ⊆ seven.members 0 ∧ #L ≤ seven.f 0 ∧ #L + 5 ≤ 7 ∧ Linked partyAt 7 L all ∧ ∃ P0 k1 P1 P2 k2 P3 P4,
    select.Selector.with 7#usize 5#usize 2#usize 8#usize = ok P0 ∧
    select.Selector.pick P0 all = ok (some k1, P1) ∧ k1.parties.val = [1#u8, 2#u8, 3#u8, 4#u8, 5#u8] ∧ k1.attempts = 8#usize ∧
    select.Selector.note P1 ⟨vecOf [], vecOf [(5#u8, 4#u8)], vecOf [], none⟩ = ok P2 ∧ P2.pairs.val = [(4#u8, 5#u8)] ∧
    select.Selector.pick P2 all = ok (some k2, P3) ∧ k2.parties = oneLie.parties ∧ k2.attempts = 4#usize ∧
    select.Selector.note P3 ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩ = ok P4 ∧ P4.named.val = [1#u8] ∧
    Lived 0 partyAt 7#usize 5#usize 2#usize L L 2 P4 ∧ Lived 0 partyAt 7#usize 5#usize 2#usize L univ 2 P4
def SilentMet : Prop := ∃ K P, K ⊆ seven.members 0 ∧ #K + 5 ≤ 7 ∧ Lived 0 partyAt 7#usize 5#usize 2#usize ∅ K 1 P
def UnlinkedMet : Prop := let linked := sliceOf [2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]
  Linked partyAt 7 {partyAt 1} linked ∧ ∃ P0 k P1 P2 P3, select.Selector.with 7#usize 5#usize 2#usize 8#usize = ok P0 ∧
    select.Selector.pick P0 linked = ok (some k, P1) ∧ k.parties.val = [2#u8, 3#u8, 4#u8, 5#u8, 6#u8] ∧ P1.queue.val = [1#u8] ∧
    select.Selector.signed P1 = ok P2 ∧ select.Selector.note P2 ⟨vecOf [], vecOf [], vecOf [], none⟩ = ok P3 ∧
    Lived 0 partyAt 7#usize 5#usize 2#usize ∅ {partyAt 1} 0 P3
def WideMet : Prop := let all := sliceOf allParties; let lie : select.Findings := ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩
  ∃ P0 k1 P1 P2 k2 P3 P4 k3 P5 P6, select.Selector.with 7#usize 5#usize 2#usize 8#usize = ok P0 ∧ select.Selector.pick P0 all = ok (some k1, P1) ∧
    select.Selector.note P1 ⟨vecOf [], vecOf [], vecOf [4#u8, 5#u8], none⟩ = ok P2 ∧ select.Selector.pick P2 all = ok (some k2, P3) ∧
    select.Selector.note P3 lie = ok P4 ∧ P4.suspects.val = [1#u8] ∧ select.Selector.pick P4 all = ok (some k3, P5) ∧ k3.wide = true ∧
    select.Selector.note P5 lie = ok P6 ∧ P6.queue.val = [5#u8] ∧ Lived 0 partyAt 7#usize 5#usize 2#usize {partyAt 1} univ 3 P6
def PackedMet : Prop := let all : List U8 := allParties ++ [8#u8, 9#u8]
  ∃ P0 k P1 S, select.Selector.with 9#usize 7#usize 3#usize 8#usize = ok P0 ∧ select.Selector.pick P0 (.from all ((show all.length ≤ 9 by decide).trans (by scalar_tac))) = ok (some k, P1) ∧
    k.parties.val = allParties ∧ select.Selector.widen P1 k = ok (S, 2#usize, 7#usize) ∧ S.val = all
end Refine.Helped.Plan
