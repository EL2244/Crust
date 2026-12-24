-- Copied by test/flat-copies.py. Do not edit.
import Refine.Flat203.Proof.Same.Abs
import Aggregate.Flat.Statement.Digest
import Rust.FlatVerify203.Funs.Held
/-! # The same for the forms on held keys, and the claims on their steps -/
noncomputable section
namespace Refine.Flat203.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_203
open Aggregate.Flat (cat eqR Digested coefficient)
open Aggregate.Reader (wordsOf)
variable [X : Ext]

/-- The class has the sizes of S. -/
structure PinIs (pin : pins.Pin) (dig : Bool) (S : Digested) : Prop where
  n : pin.n.val = S.n
  r : pin.row_bits.val = S.r
  sizes : (S.n, S.r) ∈ [(6, 5), (8, 6), (10, 7), (10, 6)]
  digest : pin.digest = if dig then (if S.rounded then .Rounded else .Unrounded) else .Absent
  plain : ¬ dig → S.rounded = false
  slots : 1 ≤ S.s ∧ S.slots ≤ 2 ^ S.n
/-- The key gives the rows of signer j, and its pair if there is a digest. -/
def SignerIs (key : keys.Key) (dig : Bool) (S : Digested) (j : ℕ) : Prop :=
  (∀ (k m i : Usize) (hk : k.val < 6) (hi : i.val < 256), m.val < 6 → key.value k m i ⦃ x => x.val =
    (if hm : m.val < 5 then S.A j ⟨k, hk⟩ ⟨m, hm⟩ ⟨i, hi⟩ else S.t j ⟨k, hk⟩ ⟨i, hi⟩).val ⦄) ∧
  (dig → ∀ (h t : Usize) (hh : h.val < 2), t.val < 4096 → key.matrix_value h t ⦃ x => x.val = (S.mat ⟨h, hh⟩ j t).val ⦄)
/-- The statement holds the data S. -/
structure StIs (st : statement.held.Statement) (dig : Bool) (S : Digested) : Prop where
  pin : PinIs st.pin dig S
  count : st.indices.length = S.s
  signer : ∀ j : Usize, j.val < S.s → st.signer j ⦃ key => SignerIs key dig S j ⦄
  mu : st.mu.length = S.s ∧ ∀ j (hj : j < st.mu.val.length) (i : Fin 8), (wordsOf (bytes st.mu.val[j].val)).getD i 0 = S.mu j i
  ct : dig → st.ct.length = 8 * Aggregate.Flat.digestWords S.rounded ∧
    S.shown = coefficient S.rounded (wordsOf (bytes st.ct.val))
/-- The link's result. -/
def LinkIs (lk : link.held.Link) (dig : Bool) (S : Digested) (x : Points Fq Fp) (l : Linked L) : Prop :=
  IsF lk.ring_rows (rowsF A S x l) ∧ IsG lk.digest_rows (if dig then rowsG A B S x l else 0) ∧
    BitsIs lk.bits S.n (cat (S.r - 4) (drop 4 l.bits.row) l.bits.word) (cat 4 l.bits.row (drop S.high l.bits.word)) l.bits.bit
      l.bits.value ∧ LeafIs lk.leaves (dq + if dig then dp else 0) (S.wide + 6) dig l
/-- The sums over keys, with c weights w of segments and the value ring that the rows over F must take. -/
def SidesIs (sd : primes.held.Sides) (dig : Bool) (S : Digested) (x : Points Fq Fp) (c : ℕ) (w : ℕ → Fq) (ring : Fq) : Prop :=
  Pt IsF sd.ring_weights.val c w ∧ IsF sd.ring_want ring ∧ (dig → Pt IsG sd.digit_weights.val 16 (eqR 4 x.yg)) ∧
    IsG sd.side (if dig then sideG B S x else 1) ∧ IsG sd.digest_claim (if dig then x.claim' else 0)
/-- The shape of the link for S. -/
def ShapeIs (sh : link.Shape) (S : Digested) : Prop := sh.n.val = S.n ∧ sh.r.val = S.r ∧ sh.slots.val = S.slots

end Refine.Flat203.Code
