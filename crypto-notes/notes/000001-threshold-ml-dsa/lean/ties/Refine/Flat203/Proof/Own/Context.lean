import Refine.Flat203.Proof.Same.Merkle
import Refine.Flat203.Proof.Three
import Refine.Flat203.Proof.Keyed
/-! # The run of the forms on held keys: its context and its key -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Flat Refine.Flat203 aggregate_flat_verify_203
open Refine.Aggregate (le wordAt slice)
open Aggregate.Flat3 (Srt Val cv dig whole)
open Aggregate.Reader (cut Nw)
open Aggregate.Outer (keyCell)

variable [X : Ext] {G : Keyed.In → Val} {T : (Fin 8 → Fin 256) → Fin 5474 → Word}
  (hf : rounds.withStreams.Frames X.sha512 (both G T))

include hf in
theorem framed_word (x : Keyed.In) (w : Fin 216) (hw : w.val < rounds.width x) :
    G x w = wordAt (X.sha512 (slice (rounds.frame x (w.val / 8)))) (w.val % 8) := (dif_pos w.isLt).symm.trans (hf (.inl x) w hw)
include hf in
theorem framed_low (x : Keyed.In) (hw : rounds.width x = 8) (w : Fin 216) (h8 : w.val < 8) :
    G x w = wordAt (X.sha512 (slice (rounds.frame x 0))) w.val := by
  rw [framed_word hf x w (h8.trans_eq hw.symm), Nat.div_eq_of_lt h8, Nat.mod_eq_of_lt h8]

/-- The context under the key k of the proof. -/
def heldCtx (k : Fin 8 → Word) : Ctx where
  F := whole
  hw := rfl
  g x := G (keyCell k x)
  key := k
  rounds cls i v m w := framed_word hf (some k, .round cls i v m) w w.isLt
  trees t _ := ⟨fun index row hr j => framed_low hf (some k, .leaf t index row) (if_pos hr) (Fin.castLE (by decide) j)
      (j.isLt.trans (by decide)), fun height index l r h0 j => by
    have := framed_low hf (some k, .node ⟨t, height, index⟩ l r) (if_neg h0) (Fin.castLE (by decide) j) (j.isLt.trans (by decide))
    have e : le 2 (List.ofFn l ++ List.ofFn r).length = [12, 0] := by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]; decide
    simpa only [keyCell, dig, rounds, treeBytes, e, Fin.val_castLE, List.append_assoc, List.cons_append, List.nil_append]
      using this⟩
theorem tape_held (k : Fin 8 → Word) : tape (heldCtx hf k) = tapeThree (heldCtx hf k).g :=
  congrArg (tapeWhole (heldCtx hf k).g nw) (funext fun w => limbs fun l => Fields.word (w l))
include hf in
theorem held_key (b : Cls) {m : List Word} (hm : m.length ≤ Nw) :
    cv (G (none, .round b 0 0 (cut m))) = eight X.sha512 (keyBytes keyLabel b m) := funext fun j => by
  have := framed_low hf (none, .round b 0 0 (cut m)) (by simp [rounds]) (Fin.castLE (by norm_num) j) j.isLt
  simp only [rounds, cut_val hm, Fin.val_castLE] at this
  exact this

end Refine.Flat203.Code
