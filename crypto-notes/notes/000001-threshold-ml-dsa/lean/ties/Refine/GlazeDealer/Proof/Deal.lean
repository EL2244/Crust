import Refine.GlazeDealer.Proof.Entries
import Refine.GlazeDealer.Proof.Deal.Calls
/-! # The deal at N = T -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real)
open Refine.Mldsa (par Gives read)
open List (range Forall₂)


/-- The pieces have l + k polynomials with entries of at most 2^12, one for each party. -/
theorem deal_shape {r} (hr : IsRow r ∨ IsListed r) {hash seed y} (e : deal r hash seed = some y) :
    y.pieces.length = r.n.val ∧ y.rho.length = 32 ∧ ∀ x ∈ y.pieces, x.length = polys r ∧ ∀ a ∈ x, ∀ v ∈ a, |v| ≤ 2 ^ 12 :=
  let ⟨a, b, c⟩ := deal_short hr e; ⟨a, b, fun x hx => ⟨(c x hx).1, c.mem hx⟩⟩
theorem deal_pieces_runs [Ext] (hw : Words64) {r} (hr : IsRow r ∨ IsListed r) (π seed) (h : Dealable r π) :
    Runs (dealer.deal_pieces r π seed) (deal r π.hash_bytes.val (bytes seed.val)) fun x y =>
      ∃ p M, x = .Ok (p, M) ∧ y.Held r p M.val := pieces_runs hw publics proved_spec hr π seed h
theorem deals : Deals := deals_of publics proved_spec find_spec
theorem dealsListed : DealsListed := dealsListed_of publics proved_spec entries_holds

end Refine.Glaze.Dealer
