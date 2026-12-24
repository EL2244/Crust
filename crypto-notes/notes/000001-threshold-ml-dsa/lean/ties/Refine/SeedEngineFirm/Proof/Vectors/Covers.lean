import Refine.SeedEngineFirm.Proof.Vectors.WideCovers
import Refine.SeedEngineFirm.Proof.Pads
/-! # The clauses of Vectors on covers -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
variable {P : Plan} {r : ℕ}

theorem cover_carried (W : Words64) (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) {a l} (hl : l ∈ loads P r) (ha : IsLoad a l) :
    ∀ c (j : Usize) (L : Label) d v, Manned P.terms c → j.val < P.terms.n.val → l.Packed → LaneRing l.ring → L.«class» = classAt l.ring →
      IsPoints (deg P) l.ring l.count d v → bundle.firm.cover P.terms c j L a d ⦃ d' => IsPoints (deg P) l.ring l.count d'
        (v.add (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) l 0 j.val)) ⦄ :=
  cover_spec W padStreams_holds (spaced h.laid) h1 h2 hl ha
theorem wide_covers_carried (W : Words64) (h : Carried P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) :
    ∀ c (j : Usize) (L : Label) (a : Slice program.firm.Load), let all := loads P r; let Wide (l : Load) := l.Packed ∧ ∃ n, l.ring = .Z n
    Manned P.terms c → j.val < P.terms.n.val → L.«class» = .Wide → List.Forall₂ IsLoad a.val all →
    (∀ l ∈ all, ∀ l' ∈ all, Wide l → Wide l' → l.slots = l'.slots) → (∀ l ∈ all, ∀ n, l.ring = .Z n → n.val ≤ 32) →
    bundle.firm.wide_covers P c j L a ⦃ o => o.val.length = all.length ∧ ∀ i (h : i < o.val.length), if Wide all[i]! then
      IsPoints (deg P) all[i]!.ring all[i]!.count o.val[i]
        (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val) all[i]! (coverAt (deg P) all i) j.val) else o.val[i] = .None ⦄ :=
  fun c j L a hc hj hL ha same low => spec_mono (wide_covers_spec W padStreams_holds padUnits_holds (spaced h.laid) h1 h2 c j L a hc hj hL ha same low)
    fun _ ho => ⟨ho.1, fun i hi => by have := ho.2 i hi; unfold Vectors.Wide at this; convert this⟩

end Refine.SeedEngineFirm.Proof.Vectors
