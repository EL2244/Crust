import Graupel.Proof.UpSumBase
open Common.Hop
noncomputable section
namespace Graupel.Proof.Up.Sums
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel (Key)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Engine Top Caps Yields)
open scoped ENNReal
variable {E : Engine} (g : (z : Sign.Top) → z.Ans E)

theorem val_masks {Q σ α : Type} {R : Q → Type} {H : (x : Q) → σ → PMF (R x × σ)} {up} (h : Reads g H up) {n : ℕ} (τ)
    (j : Fin n → Party) (sd : Fin n → Key) (k : _ → Prog Q R α) (fin s) :
    Hop.val H fin ((each n fun i => if i.val = 0 then pure 0 else masking up τ (j i) (sd i)) >>= k) s =
      Hop.val H fin (k fun i => if i.val = 0 then 0 else maskOf g τ (j i) (sd i)) s := by
  refine Yields.each (ev := (Hop.val H fin · s)) (fun i => ?_) k
  split_ifs
  exacts [.pure _, yields_mask (h.yields _ _) _ _ _]
end Graupel.Proof.Up.Sums
