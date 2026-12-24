import Refine.AllLive.Statement.Coordinator
import Refine.Gauss.Statement
/-! # The calls that read a value, and the parts that other crates may call

The module parts makes the ends of the local test and steering public. The claims on these calls have premises on their
arguments, which the protocol's own calls meet. Outside them nothing is claimed, and a call can fail, as parts::table
does on a low part of under six polynomials. -/
noncomputable section
namespace AllLive.Tie
open Classical Aeneas Aeneas.Std Result Rust all_live
open Common hiding fixed
open AllLive (Row Record rows Filter)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder vi)

/-- The challenge that a polynomial of words below q holds, mod± q. -/
def chal (c : Poly) : Rime.Challenge := fun k => modpm (c.val[k.val]!).val q
/-- The code's pick x holds the offset, the high bits, the hash and the challenge of p. -/
structure IsPick (x : steer.Pick) (p : Picked) : Prop where
  offset : x.offset.val = p.C.shift.val
  w1 : x.w1.val.length = 6 ∧ AllUnder 16 x.w1.val 6 ∧ vi x.w1.val 6 = polys fun i => ((p.C.w1 p.j i).val : ℤ)
  hash : bytes x.hash.val = p.ct
  c : Red x.c ∧ chal x.c = p.c

variable [X : all_live.Ext] (O : Oracles)
/-- The claims on these calls, for the relations R. -/
structure Reads (R : (r : Row) → Links r) : Prop where
  /-- A signer shows the group that it loaded. -/
  signer_group : ∀ x, party.Signer.group x ⦃ g => g = x.g ⦄
  /-- The public key of a group is that of its record. -/
  public_key : ∀ r ∈ rows, ∀ g rec, (R r).group g rec → group.Group.public_key g ⦃ k => bytes k.val = pkBytes rec ⦄
  /-- The row of a group is that of its record. -/
  row : ∀ r ∈ rows, ∀ g rec, (R r).group g rec → group.Group.impl.row g ⦃ x => IsRow x r ⦄
  /-- A row shows its numbers and its table, and a clone is equal. -/
  sizes : ∀ x r, IsRow x r → params.Row.parties x ⦃ n => n.val = r.N ⦄ ∧ params.Row.impl.attempts x ⦃ n => n.val = r.K ⦄ ∧
    params.Row.numbers x ⦃ a => nats a.val = [r.V, r.bnd, r.m, r.bits, r.hid] ⦄ ∧
    params.Row.impl.table x ⦃ s => nats s.val = r.tab ⦄ ∧ params.Row.Insts.CoreCloneClone.clone x ⦃ y => y = x ⦄
  /-- The variance of a draw for a pad, and the pad of any three draws. -/
  pad_of : accept.PAD_DRAW ⦃ v => v.val = 2 ^ 31 ⦄ ∧
    ∀ a b c : I32, accept.pad a b c ⦃ v => v.val = a.val + 2 ^ 14 * b.val + 2 ^ 28 * c.val ⦄
  /-- The end of the local test, for an entry of at most 2^63. -/
  coin : ∀ e coin : U64, e.val ≤ 2 ^ 63 → accept.accept e coin ⦃ b => b.val = if coin.val / 2 < e.val then 1 else 0 ⦄
  /-- The filter, for words below q that hold -1, 0 or 1. -/
  admissible : ∀ c : Poly, Red c → (∀ k, |chal c k| ≤ 1) →
    steer.admissible c ⦃ b => b = true ↔ Filter (chal c) ⦄
  /-- The offset, for a number below 4,096. -/
  offset : ∀ (k : U32) (κ : Fin 4096), k.val = κ.val →
    steer.offset k ⦃ v => v.length = 5 ∧ AllRed v.val 5 ∧ fqs 5 v.val = Rime.shiftOf κ ⦄
  /-- Steer, for a matrix and a low part t₀ in range, any deviation and six polynomials below q. From 2^15 on, where no row
  lies, it gives no pick. -/
  steers : ∀ a A (t0 : Slice SignedPoly) t, IsMat a A → t0.length = 6 → Refine.Gauss.flat 6 t0.val = low t →
    steer.table a t0 ⦃ T => ∀ (r : Row) (hidden : U64) mu (w : Slice Poly), hidden.val = r.hid → w.length = 6 →
      AllRed w.val 6 → steer.steer T hidden mu w ⦃ o => (r ∈ rows → r.hid < 2 ^ 15) ∧ Option.Rel IsPick o
        (if r.hid < 2 ^ 15 then steerAt O.fips r A t (bytes mu.val) (fqs 6 w.val) else none) ⦄ ⦄
end AllLive.Tie
