import Refine.GlazeDealer.Proof.Deal
import Refine.GlazeDealer.Proof.Keys.Held
/-! # What the keys meet -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


theorem assembledKeys : AssembledKeys := assembledKeys_of assembles
theorem dealtKeys : DealtKeys := dealtKeys_of deals assembles
theorem entriesLoad : EntriesLoad := entriesLoad_of entries_holds
theorem listedLoad : ListedLoad := listedLoad_of dealsListed

end Refine.Glaze.Dealer
