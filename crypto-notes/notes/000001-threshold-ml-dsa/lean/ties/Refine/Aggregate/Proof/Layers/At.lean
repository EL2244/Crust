import Refine.Aggregate.Proof.Layers.Fe
import Refine.Aggregate.Proof.Layers.Top
import Refine.Aggregate.Proof.Rounds.Rounds
open Aggregate.Reader Refine.Aggregate.Rounds aggregate_verify aggregate_verify.outer.rounds.Rounds.Insts

namespace Refine.Aggregate.Layers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Aggregate.Iop
open aggregate_verify.outer.rounds (Rounds)

variable [X : aggregate_verify.Ext] {g : Compile.Cell Srt → Val} {I : Implements X g} {bits : ℕ}

theorem txOk_rounds : TxOk Aggregate_verifyOuterKeccak_layersFrontTxS2 toE2 g (Rounds.Rep I bits) where
  read _ _ h := front_read h
  pow _ _ deg h _ _ := front_pow h deg
  chal _ _ h hf hr := front_chal h (.inr ⟨hf, hr⟩)
  list _ _ h := front_read_list h 64#usize

@[step] theorem front_at {tr : outer.rounds.Rounds} {t : Tx} (h : Rounds.Rep I bits tr t) (lay : base.Layout) {ly : Layout}
    (hl : LayoutOk lay ly) :
    outer.lincheck.front subfield.S2.Insts.Aggregate_verifySubfieldFe
      Aggregate_verifyOuterKeccak_layersFrontTxS2 tr lay
      ⦃ r tr' => Meets (Rounds.Rep I bits) (FrontOk toE2 ly) r tr' ((Ref.step3 ly).on g t) ⦄ :=
  front_spec feOk_S2 txOk_rounds tr t h lay hl

end Refine.Aggregate.Layers
