import MoulinMajority.Proof.Reduction.DitherEval
open Moulin.Proof.Chain.Dither
noncomputable section
namespace MoulinMajority.Reduction.Dither
open Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Classical Function Shared.Games Common
open scoped ENNReal
open Shared.Gauss (Chal)
variable {κ κ' : Kernel} {W : Weight}

theorem step_form {C g pk} {a a' : (u : Use) → Ans u.Value} {blk blk' b1 b1' b2 b2' b3 b3'}
    (e : ∀ u x, (keys x.1.blocks).Nodup → a u x = form C g pk blk b1 b2 b3 u x)
    (e' : ∀ u x, (keys x.1.blocks).Nodup → a' u x = form C g pk blk' b1' b2' b3' u x)
    (h0 : ∀ no a, Dither.Step κ κ' W (onBlock C no (blk a)) (onBlock C no (blk' a)))
    (h1 : ∀ i m Wq n, LocLe (κ i) (κ' i) (W n) (first1 C (muOf g pk m) (b1 m Wq)) (first1 C (muOf g pk m) (b1' m Wq)))
    (h2 : ∀ i c n, LocLe (κ i) (κ' i) (W n) (second c (b2 c)) (second c (b2' c)))
    (h3 : ∀ i n, LocLe (κ i) (κ' i) (W n) (third (b3 i)) (third (b3' i))) (u : Use) : Dither.Step κ κ' W (a u) (a' u) := by
  cases u with
  | block no x => exact Step.congr (e _) (e' _) (h0 no x)
  | commit no i m Wq => exact step_try (e _) (e' _) (h1 i m Wq)
  | test no i c => exact step_try (e _) (e' _) (h2 i c)
  | release no i => exact step_try (e _) (e' _) (h3 i)
end MoulinMajority.Reduction.Dither
