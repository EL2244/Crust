import SetW.SpendRun
import QuantumJoin.ScriptedLog
/-! The hypotheses on the block proof with the key, on the toy run at W's grinding bits. -/
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
noncomputable section
namespace SetW.Spend
open QuantumRewinding QueryEngine FlatLedger.Gate.OneCallLayout LedgerJoin LedgerJoin.KeyRoute
attribute [local instance 2000] bytes60
local instance : Mode := ⟨False⟩
local instance : Grind := ⟨bits, fun i => by unfold bits; split_ifs <;> omega⟩
local instance {n : ℕ} : LinearOrder (Fin n × Bv 256 × Option Bool) := linearOrderOfSTO WellOrderingRel
/-- Digests of 256 bits, links of 8, the approved deposit and spend. The verdict in place of a block proof meets the clauses
and gives the bodies; on some state the native tests pass, Π holds and both entries pass Check. -/
theorem bodies_closed :
    let bit := fun (_ : Unit) (_ : Bv 256) => false
    let P := Pf (N := 0) (Lk := Bv 8) bit 0 (idle (0, 0, none))
    P.Ok 0 ∧ (∀ b, (Lg (Bv 8)).Native (chain4 0 _ _) 4 (P.log b.1.1) (out 0 bit 0 b.1.1) b.2 → P.Pi b →
      (Lg (Bv 8)).Bodies (chain4 0 _ _) (out 0 bit 0) (bd bit 0) b) ∧
    ∃ b, (Lg (Bv 8)).Native (chain4 0 _ _) 4 (P.log b.1.1) (out 0 bit 0 b.1.1) b.2 ∧ P.Pi b ∧
      (Lg (Bv 8)).Bodies (chain4 0 _ _) (out 0 bit 0) (bd bit 0) b ∧ (out 0 bit 0 b.1.1).es.length = 2 ∧
      ∀ e ∈ (out 0 bit 0 b.1.1).es, ∃ Z ds ρ y, (sys (Lk := Bv 8) 0 bit 0).cmp.Check Z ds ρ y ∧
        ds = ((Lg (Bv 8)).record (out 0 bit 0 b.1.1) e).ds := by
  intro bit P
  refine ⟨(rp 0 bit 0).native_ok (β := Script.β 6 0 0) (idle _).plainFl _ _ le_rfl (Nat.cast_nonneg _)
    ((Nat.one_le_cast.2 Fintype.card_pos).trans_eq (one_mul _).symm), fun _ _ p => p.1, ?_⟩
  let c : (S (Bv 8)).T.fam.Draws := Classical.arbitrary _
  let v : Cell (Bv 8) := (0, fun t => ((c t).1, (c t).2.1, ((c t).2.2.1.1, 0), (c t).2.2.2), fun _ => false, Classical.arbitrary _, ())
  let x : Ws (Bv 8) (Bv 256) Unit := ((), (rp 0 bit 0).run (fun _ => 0) (fun _ => v) ())
  obtain ⟨-, -, t⟩ := (pn 0 (Bv 8) bit 0).tape (Lg (Bv 8)).A hd (fun _ => 0) (fun _ => v) (w := x) rfl
  have a := acc (N := 0) bit 0 x (fun _ => v) (fun _ => 0) rfl
    (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S (Bv 8)).T.ok_zero Unit _ _ _ _ i) (.inl (.inr rfl))
  exact ⟨((x, P.log x), fun _ => v), a.1, ⟨a.2, Script.cons_log _ _ _ x, trivial⟩, a.2, rfl,
    fun e he => ⟨_, _, _, _, (a.2 e he).1, rfl⟩⟩
end SetW.Spend
