import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldKp
import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Rust.MoulinMajorityFull.Types.PackedClaims
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

structure ShowsLaw {Self : Type} (I : packed.claims.Reveals Self) (s : Self) (V : View) : Prop where
  shows : I.reveals s ⦃ n => n.val = V.shows ⦄
  kind : ∀ sh : Usize, sh.val < V.shows → I.kind s sh ⦃ k => kdOf k = V.kind sh.val ⦄
  values : ∀ sh : Usize, sh.val < V.shows → I.values s sh ⦃ n => n.val = V.values sh.val ⦄
  pairs : ∀ sh : Usize, sh.val < V.shows → I.pairs s sh ⦃ n => n.val = V.pairs sh.val ⦄
  pair : ∀ sh p side i : Usize, sh.val < V.shows → p.val < V.pairs sh.val → side.val < 2 → i.val < V.values sh.val →
    I.pair s sh p side i ⦃ x => Check.IsP x (V.pair sh.val p.val side.val i.val) ⦄
  v : ∀ sh i : Usize, sh.val < V.shows → i.val < V.values sh.val → I.v s sh i ⦃ x => Check.IsP x (V.v sh.val i.val) ⦄
  out : ∀ sh i : Usize, sh.val < V.shows → I.out s sh i ⦃ x => Check.IsP x (V.out sh.val i.val) ⦄

end Refine.MoulinMajorityFull.Packed
