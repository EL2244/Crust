import Refine.MoulinUnaided.Statement.Claims
import Refine.MoulinUnaided.Statement.Online
import MoulinUnaided.Statement.Scheme
/-! # Loading the key and the nonces of a batch

src/load.rs and src/batch/lifting.rs, after the final check, compute the messages of BatchShare and the attempts of
Fetched in MoulinUnaided.Statement. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- The 5,895 values of K, of masks M or of sums D, three to an element. -/
def authValues (M : Auth) : Fin (2946 + 3 + 2946) → Fp := Fin.append (Fin.append (ungroup M.1) (coords M.2.1)) (ungroup M.2.2)
/-- A key row of the code has nine masks, three to an element: m_j, then m', then m' m_j - m''_j. -/
def joined (h : Held (Fin 9)) : Held (Fin 3) :=
  let three (v : Fin 9 → F) (i : Fin 3) := ∑ a : Fin 3, basis a * v (![6, 0, 3] i + a.castLE (by norm_num))
  (h.1, three h.2.1, three h.2.2)
/-- What loading keeps: the shares of M and the key rows. -/
def KeptIs (k : load.Kept) (first : Bool) (M : Auth) (rows : Fin 982 → Held (Fin 3)) : Prop :=
  Below P k.shares.val (authValues M) ∧ ∃ S : RowsOf 982 9, Stores k.rows first S ∧ ∀ j, rows j = joined (S.held first j)
/-- The rows of an attempt before loading. The digit rows are bare, and the ties of x are the slots of its public part. -/
structure RowsAre (c : Setting) (pub : Vec 5 Fp × Vec 6 Fp) (r : online.AttemptRows) : Prop where
  digits : ∃ S, Stores r.digits c.first S ∧ DigitsAre c S ∧ S.tie = 0
  test : TestIs c r.test
  ties : Below P (r.test.ties.val.take 2816) (Fin.append (slots pub.1) (slots pub.2))
  cells : CellsAre c r.cells
  cover : CoverIs c r.cover

variable [X : Ext]
/-- The load L_i sh_i - M, the share L_i sq_i, and the claims on the key rows for any returned D. -/
def Load : Prop :=
  (∀ w (l : Fp) (share : Slice U64) sh kept first M rows, Word w l → Below P share.val (authValues sh) → KeptIs kept first M rows →
    load.opened_share w share kept ⦃ v => Below P v.val (authValues (l • sh - M)) ⦄) ∧
  (∀ w (l : Fq) (share : Slice U32) (sq : Vec 5 Fq), Word w l → Below q share.val sq →
    load.signing_share w share ⦃ v => Below q v.val (l • sq) ⦄) ∧
  ∀ kept first M rows (sums : Slice U64) D, KeptIs kept first M rows → Below P (sums.val.take 5895) (authValues D) →
    load.key_claims kept sums ⦃ o =>
      OpensAs o first (.refl _) rows (keyRowClaim D) fun j => -(keyRowClaim D j).target ⦄
/-- The check share of several openings is the sum of theirs. -/
def CheckShare : Prop := ∀ first (sets : alloc.vec.Vec _) (δ : List F), List.Forall₂ (SetChecks first) sets.val δ →
  mac.check_share sets ⦃ r => Elt r δ.sum ⦄

/-- Attempt a of what a party fetched, with the returned sums d and dw. -/
def settingOf (me : Fetched) (party first : Bool) (k : Size) (pk : PK) (d : KeyVec) (dw : Fin 768 → Fp) (a : Slot) : Setting :=
  ⟨party, first, k, pk, d, dw, liftVec k.lift₁ (me.pub a).1 0, me.attempt first k pk.A a⟩
/-- The lifted share of y with the packed commitment less mw, the attempt on any returned dw, and what all attempts read
on any returned d. Dithers are at most 2^62 in size. -/
def Lifting : Prop := ∀ (me : Fetched) party first k pk d dw a params, ParamsAre params k →
  let c := settingOf me party first k pk d dw a
  (∀ m rows (pad : Slice U64) (e₁ e₂ : Slice I64), MatrixIs m pk.rho pk.A → RowsAre c (me.pub a) rows →
    Below P pad.val (Fin.append (me.pads.1 a).1 (me.pads.1 a).2) → IntsAre e₁.val (me.dithers a).1 →
    IntsAre e₂.val (me.dithers a).2 → size (me.dithers a).1 ≤ 2 ^ 62 → size (me.dithers a).2 ≤ 2 ^ 62 →
    batch.lifting.hide_commitment params m rows pad e₁ e₂ ⦃ r => Below q r.1.val (me.lifted first k a).1 ∧
      Below P r.2.val (packed pk.A (me.lifted first k a) - (me.batch.2.2 a).2.2) ⦄) ∧
  (∀ rows (y : alloc.vec.Vec U32) (sums : Slice U64), RowsAre c (me.pub a) rows → (party → Below q y.val (me.lifted first k a).1) →
    Below P sums.val dw → batch.lifting.attempt params rows y sums ⦃ t => AttemptIs c t ⦄) ∧
  ∀ key (sums : Slice U64), KeyIs key pk → Below P (sums.val.take 2944) d.values →
    batch.lifting.loaded key params sums ⦃ l => LoadedIs c l ⦄
end Refine.MoulinUnaided
