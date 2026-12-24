import Refine.SeedEngineFirm.Statement.SearchOwner
import Refine.SeedEngineFirm.Proof.Dispute.Laws
/-! # What the machines give to the search -/
noncomputable section
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit

structure Yields (aes : Cipher) (b : Seen) (A : ℕ) (d : ℕ → Dying) (E : Desk) (T : Table) (H : ℕ → ℕ → Vec) : Prop where
  each : ∀ j ∈ members A, GivenOnce aes { (d j).x with asked := some 0 } ∧ Failed aes (d j) E ∧ (d j).x.me = j ∧
    ∀ w, ((d j).x.mem.points w).There → (d j).x.mem.points w = T.points j w
  deals : ∀ c ∈ dealers b.P, c.owner.val ∈ members A → ∀ L ∈ b.P.link, ∀ y ∈ b.link,
    DealsTruly b.P y.1 (b.views (L.after.val + 3)) y.2 { T.mem with publics := b.x.publics } c
  sums : ∀ j ∈ members A, ∀ i carried, ∀ a ∈ summed b.P, Sends (step b.P a.place.val) j → ∀ n < (step b.P a.place.val).count.val,
    Sent deadF (viewIn deadF (d j).b i) (ownIn deadF aes (d j) carried i) (fun r j => (E.log.getD r []).getD j []) a.place.val n
      (deadF.lane .Residue (H j a.place.val) n)
  blinds : ∀ {R S : Type} [CommRing R] (C : Dead R S), Known b.P C → ∀ i < (ringsOf b.P 0).length, (ringsOf b.P 0)[i]! = C.whole →
    ∃ β, ∀ s a, (testAt b.P 0 i).rows.val[s]? = some (some a) →
      Batch.OnCurve C.point (C.slot b.P.terms s) A b.P.terms.f.val (fun j => point C (d j).b a.val 0) β

end Refine.SeedEngineFirm.Dispute.Owner
