import Common.Hops.Proof.ExpandA.Fill
import Common.Hops.Proof.ExpandA.Transform
import Refine.MoulinMajorityFull.Proof.SpongeClaim
open Common Common.ExpandA Moulin.Engine
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Keccak
open Classical Shared.Games Moulin.Proof
open Common.ExpandA (fill rej)

def standard (X : Tables) : Tables := { X with
  fn := fun
    | .hash y => sha3 y
    | .g s y => fun i => cshake256 [] s y i
    | .prf k s y => fun i => kmacxof256 k y s i
  more := fun
    | .hash _ => 0
    | .g s y => cshake256 [] s y
    | .prf k s y => kmacxof256 k y s
  ora := fun
    | .h y => fun i => shake256 y i
    | .a rho => fun r s => ExpandA.intt (rej (entryOut (rho, r, s)))
    | .tie rid ω => fun r n =>
      cshake256 [] (label "tie") (encode [List.ofFn rid, _root_.MoulinMajority.pack [(false, 12)] (ofP (nth ω)), le 2 r]) n
  hx := shake256
  x128 := shake128
  ux := fun p => if h : 256 ≤ (taken (entryOut p)).length then ⟨ExpandA.fill 0 (entryOut p), by rwa [taken_fill]⟩ else X.ux p }

variable (X : Tables)
theorem standard_hash (y : Bytes) : HashAt (standard X) y := rfl
theorem standard_g (s y : Bytes) : GAt (standard X) s y := funext fun i => by
  unfold Tables.gx Xof.join
  split
  · next hi =>
    unfold Tables.call
    dsimp only
    split
    · next h =>
      dsimp only
      split
      · next hn => rw [nth, dif_pos hn]; conv_rhs => rw [h.1, h.2.choose_spec]
                   rfl
      · rfl
    · rfl
  · rfl
theorem standard_prf (k s y : Bytes) : PrfAt (standard X) k s y := funext fun i => by
  unfold Tables.prfx Xof.join
  split <;> rfl
theorem standard_shake256 (y : Bytes) : (standard X).shake256 y = shake256 y := funext fun i => by
  unfold Tables.shake256
  split <;> rfl
theorem standard_shake128 (y : Bytes) (h : ∀ p, y = Tables.entryBytes p → 256 ≤ (taken (entryOut p)).length) :
    (standard X).shake128 y = shake128 y := funext fun i => by
  unfold Tables.shake128
  split
  · next c =>
    have e := c.1.choose_spec
    generalize c.1.choose = p at e
    have full := h p e
    have : (standard X).entryStream p = entryOut p := by
      show ExpandA.fill (ExpandA.ntt (ExpandA.intt (rej (entryOut p)))) (dite _ _ _ : Full).1 = _
      rw [rightInverse, dif_pos full, fill_fill]
    rw [this]; exact congrArg (shake128 · i) e.symm
  · rfl
@[reducible] def standardExt (X : Rust.Ext) : Rust.Ext :=
  { X with toTables := standard X.toTables, calls := .of _ }
end Refine.MoulinMajorityFull.Keccak
