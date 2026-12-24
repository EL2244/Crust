import NistP.Word.Embed
import Isa.A64.LayerSound
/-! # A word that lies in memory with alternate bits flipped: flipping twice is no change -/
namespace NistP.Routines.A64.Times384
open Isa

def veil : W := 0x5555555555555555

/-- `k`: a node, and the word that it veils. -/
def cancel : Nat → Option (Nat × Atom) → List Stmt → List Stmt
  | _, _, [] => []
  | i, k, s :: r =>
    match s, k with
    | .op .xor a (.c v) _, some (j, b) => if v = veil ∧ a = .n j then .cat [⟨b, 0, 64⟩] :: cancel (i + 1) none r else s :: cancel (i + 1) k r
    | .op .xor a (.c v) _, none => s :: cancel (i + 1) (if v = veil then some (i, a) else none) r
    | _, _ => s :: cancel (i + s.width) k r

theorem cancel_sat {F : Calls} {σ : Nat → W} : ∀ {l i k}, (∀ j b, k = some (j, b) → σ j = Atom.eval σ b ^^^ veil) → Sat F σ i l → Sat F σ i (cancel i k l)
  | [], _, _, _, h => h
  | s :: r, i, k, hk, ⟨h, t⟩ => by
    unfold cancel
    split
    · rename_i j b
      split
      · rename_i c
        obtain ⟨rfl, rfl⟩ := c
        refine ⟨?_, cancel_sat nofun t⟩
        change σ i = σ j ^^^ veil at h
        change σ i = catEval σ [⟨b, 0, 64⟩]
        rw [h, hk j b rfl, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        simp [catEval, catNat, Nat.mod_eq_of_lt (Atom.eval σ b).isLt]
      · exact ⟨h, cancel_sat hk t⟩
    · refine ⟨h, cancel_sat (fun j b e => ?_) t⟩
      split at e <;> cases e
      subst_vars; exact h
    · exact ⟨h, cancel_sat hk t⟩

def bare (f : Fn) : Fn := ⟨f.nIn, cancel f.nIn none f.body, f.outs⟩

theorem bare_eval (F : Calls) {f : Fn} (h : (wfBody f.nIn f.body && (bare f).wf) = true) (x : List W) : f.eval F x = (bare f).eval F x := by
  rw [Bool.and_eq_true] at h
  rw [← A64.eval_range F (bare f), show (List.range (bare f).nIn).map (x.getD · 0) = (List.range (bare f).nIn).map (f.nodes F.fn x) from
    List.map_congr_left fun i hi => (f.nodes_in F x i (List.mem_range.1 hi)).symm, (bare f).eval_of_sat h.2 (cancel_sat nofun (f.nodes_sat F x h.1))]
  rfl

end NistP.Routines.A64.Times384
