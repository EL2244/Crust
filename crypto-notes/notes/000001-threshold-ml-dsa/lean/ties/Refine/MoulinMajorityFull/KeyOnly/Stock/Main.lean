import Refine.MoulinMajorityFull.KeyOnly.Stock.Proof.Formats
import Refine.MoulinMajorityFull.Stock.Proof.Size
/-! # From the standard's verifier to forgery of ML-DSA-65: the theorems -/
namespace Refine.MoulinMajorityFull
open MoulinMajority MoulinMajority.OnBytes Common KeyOnly
/-- The claim holds on the translated Signer, under the premises of Main.Signer on words and on the outside class. -/
theorem stock_from_stock (hw : System.Platform.numBits = 64) (E : Tables → Rust.Ext) (hE : ∀ g, (E g).toTables = g)
    (laws : ∀ g, moulin_majority_full.ring.HeldLaws (E g)) (N : ℕ) : StockFromStock N fun G => signerProgram (G := G) E := by
  intro G k M ok tk caps reach r stop c
  have light (o : Stock.Forgery G) : o.read.Counts false := Stock.decoded_hints _
  refine ⟨fun A q d h hA hq hd hh hs => ?_, fun A h hA hh hs => ?_⟩
  · have hv := Mix.claim _ _ _ _ _ A q d h hA
    have u := under_of_counts (h := h + own M) ok caps light hv hs (fun s l => by
      rw [mixed_under, mixed_under]; exact ⟨fine_mixed hq hd hh l, finer_mixed hq hd (by omega)⟩)
      (fun a b c => by simp only [mixed_under, add_assoc]) (Stock.transfer_stock hw E hE laws k ok tk N r _ _ M reach hv hs)
    exact circuits_of ok hA hs rfl u
  · have hv := (Hop.tools.meets _ _ _ _ _).1 A h hA
    exact lifted_of ok hA hs rfl <| under_of_counts (q := 0) (d := 0) ok caps light hv hs (fun s l => by
      rw [counted_under, counted_under]; exact ⟨by simpa using fine_counted hh l, finer_counted (by omega)⟩)
      (fun a b c => by simp only [counted_under, add_assoc]) (Stock.transfer_stock hw E hE laws k ok tk N r _ _ M reach hv hs)
theorem stock_stops : StockStops := fun _ _ _ _ _ _ caps reach clash hq hd hh =>
  ⟨Stock.rest_mixed caps reach clash hq hd hh, Stock.rest_counted caps reach clash hh⟩
theorem forger_formats : ForgerFormats := Formats.forger_formats
end Refine.MoulinMajorityFull
