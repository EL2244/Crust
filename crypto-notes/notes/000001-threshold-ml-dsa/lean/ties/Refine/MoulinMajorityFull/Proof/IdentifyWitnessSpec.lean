import Refine.MoulinMajorityFull.Proof.PlanSpec
/-! # Inputs that meet the premises of the claims on identification and on the plan

The committee has seven parties at the points 1 to 7 and t = 5, so f = 2. An honest party s holds the share s in the
column mod P and s² in the column mod q. No witness shows a plan that gives no further set or that stops at its bound
on work. -/
open MoulinMajority
open moulin_majority_full.field.Fq.Insts moulin_majority_full.identify
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

/-- A setup with one committee of seven parties at the points 1 to 7 and threshold 5. Its caps are 0 and its set of
corrupt parties is empty, since each witness names its cheaters itself. -/
abbrev seven : Setup := ⟨7, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 5, fun _ => .c32⟩
/-- The party at the point s, for s from 1 to 7. -/
def partyAt (s : ℕ) : Party seven := Fin.ofNat 7 (s - 1)
/-- A list of at most seven entries as a Rust vector. -/
def vecOf {α : Type} (l : List α) (h : l.length ≤ 7 := by decide) : alloc.vec.Vec α := .from l (h.trans (by scalar_tac))
/-- A list of at most seven entries as a Rust slice. -/
def sliceOf {α : Type} (l : List α) (h : l.length ≤ 7 := by decide) : Slice α := .from l (h.trans (by scalar_tac))
/-- The parties 1 to 7. -/
def allParties : List U8 := [1#u8, 2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]
/-- A misfit on all seven parties. Party 1 has a false share mod P (9 for 1), and party 2 a false share mod q (0 for 4). -/
def twoLies : Misfit := ⟨vecOf allParties, 2#usize,
  vecOf [.P (vecOf [9#u64, 2#u64, 3#u64, 4#u64, 5#u64, 6#u64, 7#u64]), .Q (vecOf [1#u32, 0#u32, 9#u32, 16#u32, 25#u32, 36#u32, 49#u32])]⟩
/-- A misfit on the parties 1, 2, 3, 6 and 7. Party 1 has a false share mod q (5 for 1). -/
def oneLie : Misfit := ⟨vecOf [1#u8, 2#u8, 3#u8, 6#u8, 7#u8], 2#usize,
  vecOf [.P (vecOf [1#u64, 2#u64, 3#u64, 6#u64, 7#u64]), .Q (vecOf [5#u32, 4#u32, 9#u32, 36#u32, 49#u32])]⟩
/-- The misfit is formed, it stands for its own shares, and these shares alone are a fair finding for the cheaters L. -/
def Lied (m : Misfit) (L : Finset (Party seven)) : Prop := Formed 7 (seven.f 0) m ∧ Reads 0 partyAt m (sharesOf m) ∧
  Finding.Fair 0 L L (partiesOf partyAt m.parties.val) { misfit := some (sharesOf m) }
/-- With nobody blamed so far, the translated identify returns on m these blamed parties, this flag and these suspects. -/
def Gives (m : Misfit) (pairs : Slice (U8 × U8)) (narrow : Bool) (names : List U8) (misfits : Bool) (suspects : List U8) :
    Prop := ∃ r, identify m (sliceOf []) pairs narrow = ok r ∧ r.cheaters.val = names ∧ r.misfits = misfits ∧ r.suspects.val = suspects

/-- The committee and both misfits meet the premises, and the translated identify blames, suspects and refuses on them. -/
structure IdentifyMet : Prop where
  committee : Committee seven 0 7 5 partyAt
  lied : Lied twoLies {partyAt 1, partyAt 2} ∧ Lied oneLie {partyAt 1}
  /-- It blames one cheater in each field. -/
  blames : Gives twoLies (sliceOf []) false [1#u8, 2#u8] false []
  /-- Four shares on the polynomial are too few for blame, so the cheater is a suspect, and only in a narrow set. -/
  suspects : Gives oneLie (sliceOf []) true [] true [1#u8] ∧ Gives oneLie (sliceOf []) false [] true []
  /-- With one kept dispute pair, four shares are enough. -/
  paired : Gives oneLie (sliceOf [(4#u8, 5#u8)]) true [1#u8] false []
  /-- Parties that do not rise, and a column that is too short, each meet the premise of IdentifyRefuses and give the
  empty verdict. -/
  refuses : ∀ m ∈ [{ oneLie with parties := vecOf [2#u8, 1#u8, 3#u8, 6#u8, 7#u8] },
      { oneLie with values := vecOf [.Q (vecOf [5#u32, 4#u32, 9#u32, 36#u32])] }],
    (¬ Rising m.parties.val ∨ ∃ c ∈ m.values.val, Column.len c ≠ ok (alloc.vec.Vec.len m.parties)) ∧
      Gives m (sliceOf []) true [] false []
  /-- The decoder finds s² through one false share, and finds nothing where no share may be false. -/
  decodes : ∀ xs ys, xs = sliceOf [1#u32, 2#u32, 3#u32, 6#u32, 7#u32] → ys = sliceOf [5#u32, 4#u32, 9#u32, 36#u32, 49#u32] →
    identify.decode Moulin_majority_fullFieldScalar xs ys 2#usize 1#usize = ok (some (vecOf [0#u32, 0#u32, 1#u32])) ∧
    identify.decode Moulin_majority_fullFieldScalar xs ys 2#usize 0#usize = ok none

/-- Two failed sets with the cheaters 1 and 4, within the premises of SelectionBoundOnCode and SelectionSoundOnCode. The
first set fails with the pair of 4 and 5. The second leaves both out, takes 4 attempts and fails with a misfit, on
which the plan blames party 1. -/
def PlanMet : Prop := let L : Finset (Party seven) := {partyAt 1, partyAt 4}; let all := sliceOf allParties
  L ⊆ seven.members 0 ∧ #L ≤ seven.f 0 ∧ #L + 5 ≤ 7 ∧ Linked partyAt 7 L all ∧ ∃ P0 k1 P1 P2 k2 P3 P4,
    plan.Plan.new 7#usize 5#usize 8#usize = ok (some P0) ∧
    plan.Plan.pick P0 all = ok (some k1, P1) ∧ k1.parties.val = [1#u8, 2#u8, 3#u8, 4#u8, 5#u8] ∧ k1.attempts = 8#usize ∧
    plan.Plan.note P1 ⟨vecOf [], vecOf [(5#u8, 4#u8)], vecOf [], none⟩ = ok P2 ∧ P2.pairs.val = [(4#u8, 5#u8)] ∧
    plan.Plan.pick P2 all = ok (some k2, P3) ∧ k2.parties = oneLie.parties ∧ k2.attempts = 4#usize ∧
    plan.Plan.note P3 ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩ = ok P4 ∧ P4.identified.val = [1#u8] ∧
    Reached 0 partyAt 7#usize 5#usize L L 2 P4 ∧ Reached 0 partyAt 7#usize 5#usize L univ 2 P4
/-- One set fails with no cheater and at most two faulty parties, so its finding holds a silent party. -/
def SilentMet : Prop := ∃ K P, K ⊆ seven.members 0 ∧ #K + 5 ≤ 7 ∧ Reached 0 partyAt 7#usize 5#usize ∅ K 1 P
/-- Party 1 has no link. The pick queues it and gives the parties 2 to 6, and the set signs and then ends with an empty
finding, so no failure counts. -/
def UnlinkedMet : Prop := let linked := sliceOf [2#u8, 3#u8, 4#u8, 5#u8, 6#u8, 7#u8]
  Linked partyAt 7 {partyAt 1} linked ∧ ∃ P0 k P1 P2 P3, plan.Plan.new 7#usize 5#usize 8#usize = ok (some P0) ∧
    plan.Plan.pick P0 linked = ok (some k, P1) ∧ k.parties.val = [2#u8, 3#u8, 4#u8, 5#u8, 6#u8] ∧ P1.queue.val = [1#u8] ∧
    plan.Plan.signed P1 = ok P2 ∧ plan.Plan.note P2 ⟨vecOf [], vecOf [], vecOf [], none⟩ = ok P3 ∧
    Reached 0 partyAt 7#usize 5#usize ∅ {partyAt 1} 0 P3
/-- Three failed sets within the premises of SelectionSoundOnCode, where the parties 4 and 5 are silent and party 1
cheats. Party 1 becomes a suspect, the next pick is wide, and at a misfit that blames nobody the front party leaves
the queue. -/
def WideMet : Prop := let all := sliceOf allParties; let lie : plan.Finding := ⟨vecOf [], vecOf [], vecOf [], some oneLie⟩
  ∃ P0 k1 P1 P2 k2 P3 P4 k3 P5 P6, plan.Plan.new 7#usize 5#usize 8#usize = ok (some P0) ∧ plan.Plan.pick P0 all = ok (some k1, P1) ∧
    plan.Plan.note P1 ⟨vecOf [], vecOf [], vecOf [4#u8, 5#u8], none⟩ = ok P2 ∧ plan.Plan.pick P2 all = ok (some k2, P3) ∧
    plan.Plan.note P3 lie = ok P4 ∧ P4.suspects.val = [1#u8] ∧ plan.Plan.pick P4 all = ok (some k3, P5) ∧ k3.wide = true ∧
    plan.Plan.note P5 lie = ok P6 ∧ P6.queue.val = [5#u8] ∧ Reached 0 partyAt 7#usize 5#usize {partyAt 1} univ 3 P6
/-- On nine parties with t = 7, so f = 3, the pick takes the first seven, and widen adds two helpers and gives two slots.
This states the values of the calls alone, with no committee of the game beside them. -/
def PackedMet : Prop := let all : List U8 := allParties ++ [8#u8, 9#u8]
  ∃ P0 k P1 S, plan.Plan.new 9#usize 7#usize 8#usize = ok (some P0) ∧ plan.Plan.pick P0 (.from all ((show all.length ≤ 9 by decide).trans (by scalar_tac))) = ok (some k, P1) ∧
    k.parties.val = allParties ∧ plan.Plan.widen P1 k = ok (S, 2#usize, 7#usize) ∧ S.val = all
end Refine.MoulinMajorityFull.Plan
