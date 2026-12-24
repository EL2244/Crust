import Frm.ConOffDef
import Frm.SigTop
import Frm.CmaCost
import Frm.SumSeed
import Frm.LssTagDef
/-! Tests of costs in budgets and of numberings. -/
namespace Frm.Test

/-- The costs count calls of H on either interface, activations of parties, openings and signatures. -/
theorem costs_more :
    let l : List (SH Nat Nat Nat ⊕ (Nat × Act Nat Nat) ⊕ Unit ⊕ Nat) := [.inl (.hash 0), .inl (.key 0), .inr (.inl (0, .next 0 0)), .inr (.inr (.inl ())), .inr (.inr (.inr 0))]
    let o : List (Con.OQ Nat Nat Nat Nat) := [.inl (.hash 0), .inl (.key 0), .inr (.hash 0), .inr (.sign 0 0), .inr .pub]
    let q : List (Sig.Qy Nat Nat Nat) := [.inl (.hash 0), .inl (.key 0), .inr (.inl (.opn 0 0)), .inr (.inl (.bind 0 0)), .inr (.inr (.inr 0))]
    l.map Sig.tH = [1, 0, 1, 0, 1] ∧ l.map Sig.tA = [0, 0, 1, 0, 0] ∧ l.map (sCost 2 3) = [2, 0, 3, 0, 2] ∧ o.map Con.oH = [1, 0, 1, 0, 0] ∧
      o.map Con.oS = [0, 0, 0, 1, 0] ∧ q.map Sig.cH = [1, 0, 0, 0, 1] ∧ q.map Sig.cS = [0, 0, 1, 0, 0] := by
  decide

/-- Messages are numbered for each sender, and the mask of a slot lies in the record that its first step opens. -/
theorem numberings : Tag.cnt [(1, 7), (2, 8), (1, 9)] 1 = 2 ∧ Tag.nth [(1, 7), (2, 8), (1, 9)] 1 1 = some 7 ∧
    Tag.nth [(1, 7), (2, 8), (1, 9)] 2 0 = some 8 ∧ Tag.nth [(1, 7), (2, 8), (1, 9)] 2 1 = none ∧
    ∀ {K Y : Type} [Lean.Grind.CommRing K] [Mod K Y] (S : Sig.Sigma K K Y Unit Unit Unit) (x : Sum.GReq Unit (Lab Nat Unit) K K) y p q,
      (Sum.seedPrg (Pt := Unit) S).next x.r.lab.1 [.key y, p, q] () [] = .ret (some (· (Sum.seedRec x))) := by
  refine ⟨?_, ?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩ <;> simp [Tag.cnt, Tag.nth]

end Frm.Test
