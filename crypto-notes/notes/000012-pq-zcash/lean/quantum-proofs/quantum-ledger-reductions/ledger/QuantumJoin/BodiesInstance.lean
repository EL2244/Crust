import QuantumJoin.DepositSpendRun
import QuantumJoin.ScriptedLog
/-! The hypotheses on the block proof with pins, on the toy run at the base set's grinding bits. -/
open Classical
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4000
noncomputable section
namespace LedgerJoin.SpendWitness
open QuantumRewinding QueryEngine FlatLedger.Gate.OneCallLayout LedgerJoin.PinRoute
attribute [local irreducible] node m0
/-- The verdict of the run is the claim on the bodies. -/
theorem claim [Grind] {Lk Y W : Type} [Fintype Lk] [Nonempty Lk] [Fintype W] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [LinearOrder (Fin 4 × Y × Option Bool)] [DecidableEq (Point 4 Y (Option Bool) Lk Unit)] (bit : W → Y → Bool) (y0 : Y)
    (𝒯 : Two W (Fin 4 × Y × Option Bool) Y (Point 4 Y (Option Bool) Lk Unit) (Cell Lk)) (b)
    (a : (attack bit y0 𝒯).Pf.acc b.1.1 b.2) : (attack bit y0 𝒯).Bodies b := a
local instance : Grind := ⟨bits6, fun i => by unfold bits6; split_ifs <;> omega⟩
local instance {n : ℕ} : LinearOrder (Fin n × Bv 256 × Option Bool) := linearOrderOfSTO WellOrderingRel
/-- Digests of 256 bits, links of 8, the approved deposit and spend. The verdict in place of a block proof meets the clauses
and gives the bodies; on some state the native tests pass, Π holds and both entries pass Check. -/
theorem bodies_closed :
    let A := attack (Lk := Bv 8) (fun (_ : Unit) (_ : Bv 256) => false) 0 (idle (0, 0, none))
    A.Pf.Ok 0 ∧ (∀ b, A.Native b.1.1 b.2 → A.Pf.Pi b → A.Bodies b) ∧
    ∃ b, A.Native b.1.1 b.2 ∧ A.Pf.Pi b ∧ A.Bodies b ∧ (A.out b.1.1).es.length = 2 ∧ ∀ e ∈ (A.out b.1.1).es,
      ∃ Z ds ρ y, A.sys.cmp.Check Z ds ρ y ∧ ds = ((S (Bv 8)).record (A.out b.1.1) e).ds := by
  intro A
  refine ⟨(rp _ 0).native_ok (β := Script.β 5 0) (idle _).plainFl _ _ le_rfl (Nat.cast_nonneg _)
    ((Nat.one_le_cast.2 Fintype.card_pos).trans_eq (one_mul _).symm), fun b _ p => claim _ _ _ b p.1, ?_⟩
  let c : (S (Bv 8)).T.fam.Draws := Classical.arbitrary _
  let v : Cell (Bv 8) := (0, fun t => (((c t).1.1, 0), (c t).2), fun _ => false, Classical.arbitrary _, Classical.arbitrary _, ())
  let x : Ws (Bv 8) (Bv 256) Unit := ((), (rp (fun _ _ => false) 0).run (fun _ => 0) (fun _ => v) ())
  obtain ⟨-, -, t⟩ := (pn (Bv 8) (fun (_ : Unit) (_ : Bv 256) => false) 0).tape (Wl (Bv 8)) hd (fun _ => 0) (fun _ => v) (w := x) rfl
  have a := accepted (fun _ _ => false) 0 (idle (0, 0, none)) (x := x) (fun _ => 0) (fun _ => v) rfl
    (fun a ha i hi => (t ⟨a, by omega⟩ ha).1 i hi ▸ (S (Bv 8)).T.ok_zero _ _ _ _ _ i) (.inl rfl)
  have y : A.Bodies ((x, A.Pf.log x), fun _ => v) := claim _ _ _ _ a.2
  exact ⟨((x, A.Pf.log x), fun _ => v), a.1, ⟨a.2, Script.cons_log _ _ _ x, trivial⟩, y, rfl,
    fun e he => ⟨_, _, _, _, (y.1 e he).1, rfl⟩⟩
end LedgerJoin.SpendWitness
