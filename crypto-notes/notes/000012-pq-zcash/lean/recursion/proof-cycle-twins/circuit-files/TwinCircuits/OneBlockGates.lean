import TwinCircuits.TwinFileMeaning
import RecursiveGate.WideOpening
/-! One-block gates (history calls): a table of the file with their outputs moved, read through ν, meets the premise of the ledger model's q_know on the file before, for any relation that holds its pairs. -/
namespace TwinCircuits.FileTests
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider Leaf List
open CompiledCircuits hiding Rg
variable (ν : ℕ → ℕ) (b : ByteArray) (cap : ℕ)
/-- ν moves output words only, second halves where the control word is that of a 64-byte keyed call with both halves -/
def histOk : Bool := let T := tableC b; let x := index T; (range (256 * cap)).all fun c => ν c = c ∨ c % 256 < 188 ∧ (184 ≤ c % 256 ∨ 180 ≤ c % 256 ∧ let r := toRow (eqR (vr (256 * (c / 256) + 167)) (ck 0x8100001b00000040)); T[x.find r]? = some r)
/-- one to one, onto aux words that no row reads -/
def auxOk : Bool := let l := ((range (256 * cap)).filter fun c => ν c ≠ c).map ν; let U := mark cap l
  cnt U = l.length && l.all (fun c => 193 ≤ c % 256 ∧ c % 256 < 208) && allM b fun _ _ l => l.all (U.get! ·.1 = 0)
variable {ν b cap}
theorem hist {s : Shp} {k b' x y Lg} (e : blkEq k = true) (o : cOk b s.zb s.nb = true ∧ cOk b' s.zb s.nb = true) (t : isTwin ν b b' = true) (h : histOk ν b cap = true) (l : 0 < cap ∧ cap + s.zb ≤ 2 ^ s.nb)
    (r : RowsW s (kr k) (Gm b') (1 :: x) y) : let z := y ∘ ν; (∀ j < cap, Gate Lg (RowChecker.blk z j)) → z 168 = 1#64 ∧ (∀ j < cap, BK Lg (RowChecker.blk z j)) ∧ (glueC b).Sat z := fun p => by
  simp only [histOk, all_eq_true, mem_range, decide_eq_true_eq] at h
  have g : (glueC b).Sat (y ∘ ν) := RecursiveGate.glue_of (kl := fun _ _ => []) (x := (range 8).map fun j => y (ν (168 + j))) o.1 ⟨fun j n => by interval_cases j <;> rfl, fun _ _ _ _ => rfl, (twin_iff t _).1 r.2.2⟩
  have f : ∀ j < cap, ∀ i < 256, i < 180 ∨ 188 ≤ i → RowChecker.blk (y ∘ ν) j i = RowChecker.blk y j i := fun j a i c d => congrArg y ((h _ (by omega)).resolve_right (by omega))
  have one : (y ∘ ν) 168 = 1#64 := (f 0 l.1 168 (by omega) (by omega)).trans (r.1 0 (by omega))
  refine ⟨one, fun j a => ⟨p j a, fun u c d => ?_, ?_⟩, g⟩ <;> have q := ((rows_end e o.2 r).2.1 j (by omega)).2
  · obtain n | ⟨-, n | ⟨-, n⟩⟩ := h (256 * j + (180 + u % 4)) (by omega); swap; omega
    · rw [f j a _ (by omega) (by omega)] at d; rw [f j a (Block.inW u) (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega), ← q.1 u c d]; exact congrArg y n
    have := (holds_eq ..).1 ((holds_toRow _).1 (tableC_holds g _ (Array.mem_of_getElem? n)))
    rw [show (256 * j + (180 + u % 4)) / 256 = j by omega, ev_vr, ev_ck one] at this; rw [RowChecker.blk, this] at d; interval_cases u <;> cases d
  · unfold Block.AluRel Block.cin; simp (disch := omega) only [f j a]; exact q.2
#print axioms hist
end TwinCircuits.FileTests
