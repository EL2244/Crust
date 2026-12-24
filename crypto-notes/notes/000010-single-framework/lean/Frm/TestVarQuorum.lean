import Frm.TestProg
import Frm.LateKey
import Frm.LateExact
import Frm.QuoLss
import Frm.StdDef
/-! Tests of the conditions on quorums and policies for late signer sets, and of the example with two halves of a key. -/
namespace Frm.Test.Quorum
open Skel Skel.Prog Skel.Dist Comp Comp.Tests Frm.Late

/-- Sessions name sets among the holders, the quorums are listed, and party 4 can be reset. -/
def among (l : List (List Nat)) : Par Nat := ⟨fun H W => W ⊆ H, fun _ V => V ∈ l, (· == 4), false⟩

/-- A usable quorum lies in an allowed set among the holders and has an honest member. -/
theorem usable : Usable pol (among [[3, 9]]) [3, 4, 5, 9] [3, 9] ∧ ¬ Usable pol (among [[3, 9]]) [3, 9] [3, 9] ∧
    ¬ Usable pol (among [[3, 9]]) [3, 4, 9] [4, 9] ∧ ¬ Usable pol (among [[3, 5]]) [3, 4, 5, 9] [3, 5] ∧
    ¬ Usable pol (among [[9]]) [3, 4, 9] [9] ∧ ¬ Usable pol (among [[]]) [3, 4, 9] [] ∧
    Usable pol ⟨fun H W => H.length < W.length, fun W V => V.length < W.length, fun _ => false, false⟩ [] [3, 4] := by
  simp [Usable, among, pol]

/-- One slot with the holders H. -/
def slot (once : Bool) (H : Option (List Nat)) : Prg Nat Nat Nat Unit Nat Nat Nat Nat := ⟨once, fun _ => [], fun _ _ => H, fun _ _ _ _ => .ret none, 0⟩

/-- Two usable quorums of a one-time slot must share a party that is neither corrupt (9) nor resettable (4). -/
theorem meets :
    let P : Pol Nat := ⟨(· == 9), fun _ => True⟩
    let H := some [2, 3, 4, 9]
    Meets (slot true H) P (among [[3, 4], [3, 9], [9]]) ∧ Meets (slot true H) P (among [[3], [5]]) ∧ Meets (slot true none) P (among [[2], [3]]) ∧
      Meets (slot false H) P (among [[2], [3]]) ∧ ¬ Meets (slot true H) P (among [[2], [3]]) ∧
      ¬ Meets (slot true H) P (among [[2, 9], [3, 9]]) ∧ ¬ Meets (slot true H) P (among [[2, 4], [3, 4]]) := by
  have u : ∀ l H V, Usable ⟨(· == 9), fun _ => True⟩ (among l) H V ↔ V ∈ l ∧ V ⊆ H ∧ ∃ i ∈ V, i ≠ 9 := fun l H V =>
    ⟨fun ⟨_, _, a, b, c, i, d, e⟩ => ⟨b, c.trans a, i, d, by simpa using e⟩,
      fun ⟨a, b, i, d, e⟩ => ⟨V, trivial, b, a, List.Subset.refl _, i, d, by simpa using e⟩⟩
  simp only [Meets, u]
  refine ⟨fun _ _ _ _ V V' e => ?_, fun _ _ _ _ V V' e => ?_, fun _ _ _ _ _ _ => nofun, nofun, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cases e; revert V V'; simp +contextual [among, or_imp, forall_and]
  · cases e; revert V V'; simp +contextual [among, or_imp, forall_and]
  · simpa using h rfl () [] _ [2] [3] rfl
  · simpa using h rfl () [] _ [2, 9] [3, 9] rfl
  · simpa [among] using h rfl () [] _ [2, 4] [3, 4] rfl

/-- With one-time slots the ideal policy must accept what a quorum with an honest member approved, and with reusable slots what
one honest member approved. It has the same corrupt parties. -/
theorem counts :
    let Z := among [[3, 9], [9], [3, 5]]
    Counts true Nat pol ⟨pol.cor, (· = [3])⟩ Z ∧ ¬ Counts true Nat pol pol Z ∧ ¬ Counts true Nat pol ⟨pol.cor, (· = [4])⟩ Z ∧
      ¬ Counts true Nat pol ⟨(· == 8), (· = [3])⟩ Z ∧ Counts true Nat pol ⟨pol.cor, fun _ => False⟩ (among [[9], [3, 5]]) ∧
      Counts true Nat pol pol (among [[3, 4]]) ∧ Counts false Nat pol pol Z ∧ ¬ Counts false Nat pol ⟨pol.cor, (· = [3])⟩ Z := by
  refine ⟨⟨rfl, ?_⟩, fun h => ?_, fun h => ?_, fun h => ?_, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, ?_⟩, fun h => ?_⟩
  · simp +contextual [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and]
  · simpa [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and] using h.2 [(3, 8, none)] _ 8 rfl
  · simpa [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and] using h.2 [(3, 8, none)] _ 8 rfl
  · exact absurd (congrFun h.1 8) (by decide)
  · simp +contextual [pol, among, or_imp, forall_and]
  · simp +contextual [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and]
  · simp +contextual [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and]
  · simpa [pol, among, Par.Approved, Pol.Signed, Pol.Gate, Approved, or_imp, forall_and] using h.2 [(4, 8, none)] _ 8 rfl

/-- The policy with quorums allows the allowed sets and their quorums with an honest member. -/
theorem quorum_policy :
    let P := quorumPol pol (among [[3, 9], [9], [3, 5]])
    P.ok [3, 4, 9] ∧ P.ok [3, 9] ∧ ¬ P.ok [9] ∧ ¬ P.ok [3, 5] ∧ ¬ P.ok [4, 9] ∧ P.cor 9 = true ∧ P.cor 3 = false ∧
      (quorumPol pol ⟨fun _ _ => True, fun W V => V.length < W.length, fun _ => false, false⟩).ok [3] := by
  simp [quorumPol, among, pol]

/-- The tests on sets: all of W, W among at most m distinct holders, and at least T distinct members of W. -/
theorem sets : (whole [1, 2] [1, 2] ∧ ¬ whole [1, 2] [1]) ∧
    (Among 3 [1, 2, 3] [1, 1] ∧ Among 4 [1, 2, 3] [3] ∧ ¬ Among 3 [1, 2] [1, 3] ∧ ¬ Among 3 [1, 2, 2] [1] ∧ ¬ Among 2 [1, 2, 3] [1]) ∧
    Quo.atLeast 2 [1, 2, 3, 3] [1, 2] ∧ Quo.atLeast 1 [1, 2, 3] [1, 2] ∧ ¬ Quo.atLeast 2 [1, 2] [1, 1] ∧ ¬ Quo.atLeast 2 [1, 2] [1, 3] ∧
      ¬ Quo.atLeast 2 [1, 2, 3] [1] := by
  simp [whole, Among, Quo.atLeast]

/-- In the example the first f parties are corrupt and the next e can be reset. -/
theorem twice_parties : [0, 1, 2, 3].map (Twice.pol 3 2).cor = [true, true, false, false] ∧
    ((Twice.pol 2 0).ok [1, 2] ∧ (Twice.pol 2 0).ok [1, 2, 3] ∧ ¬ (Twice.pol 2 0).ok [1, 1] ∧ ¬ (Twice.pol 2 0).ok [1]) ∧
    [0, 1, 2, 3, 4, 5, 6].map (Twice.place 3 2 whole true).res = [false, false, false, true, true, false, false] ∧
    (Twice.place 3 2 whole true).use [1, 2] [1] ∧ ¬ (Twice.place 3 2 whole true).use [1] [1, 2] := by
  simp [Twice.pol, Twice.place]

/-- Only the first read of record 0 shows the key. The input selects the half of the key that the one opening gives. -/
theorem twice_source :
    let k := Twice.half 3 4
    let st := Twice.srcH Nat Nat
    (k false = 3 ∧ k true = 4) ∧
    Gives st (k, false) [((7, 1), some (some (none, k))), ((7, 2), some (some (none, k))), ((7, 0), some (some (some k, k))),
      ((7, 1), some (some (none, k))), ((7, 0), some none), ((7, 0), some none)] ∧
    let Γ := Twice.prg [5, 6] 0
    Γ.once = true ∧ Γ.G () = [1] ∧ Γ.W () [] = some [5, 6] ∧
      ∀ m, Std.trace Γ () [] m (fun g => if g = 1 then k else fun _ => 9) 3 [] = .ret [k m] := by
  refine ⟨⟨rfl, rfl⟩, ?_, rfl, rfl, rfl, fun _ => rfl⟩
  repeat first | exact True.intro | refine ⟨_, fun G => by simp [Twice.srcH, Twice.ans]; rfl, ?_⟩

/-- The two halves of the key are independent and uniform, and record 0 has not been read. -/
theorem twice_key : ((Twice.src Nat (Fin 2)).init.map fun s => (s.1 false, s.1 true, s.2)).atoms =
    [((0, 0, false), 1 / 4), ((0, 1, false), 1 / 4), ((1, 0, false), 1 / 4), ((1, 1, false), 1 / 4)] := by
  decide +kernel

end Frm.Test.Quorum
