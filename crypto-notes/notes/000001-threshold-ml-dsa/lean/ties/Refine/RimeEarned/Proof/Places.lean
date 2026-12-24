import Refine.RimeEarned.Proof.Places.Ranks
/-! # Gains, scores and places -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
theorem gains_spec (h : IsRow x g.ρ) (base : Slice U16) (o : Slice U32) {O} (hb : base.length = g.ρ.nP) (ho : IsImage g.ρ o.val O) :
    view.gains x base o ⦃ v => NatsAre (g.ρ.nP - 256) v.val fun i => g.gain (nats base.val) O (256 + i) ⦄ :=
  Offsets.gains_spec h base o hb ho
theorem score_spec (h : IsRow x ρ) (v : Slice U8) (hv : v.length ≤ 2048) :
    view.score x v ⦃ s => s.val = ((nats v.val).map fun e => min ((e - ρ.d0) ^ 3) ρ.cap).sum ⦄ := Offsets.score_spec h v hv
theorem score_eq (_hρ : g.ρ ∈ rows) (base O) : (((List.range (g.ρ.nP - 256)).map fun i => g.gain base O (256 + i)).map
    fun e => min ((e - g.ρ.d0) ^ 3) g.ρ.cap).sum = g.score base O := Offsets.score_eq g base O
theorem places_spec (C : Laws φ) (h : IsRow x g.ρ) (vw) (seeds : Slice U8) (j : U16) (base : Slice U16) (o : Slice U32) {O}
    (hs : seeds.length ≤ 2 ^ 20) (hb : base.length = g.ρ.nP) (ho : IsImage g.ρ o.val O) : view.places x vw seeds j base o
      ⦃ (Option.Rel (IsPlaces g.ρ) · (g.places φ (bytes vw.val) (bytes seeds.val) j.val (nats base.val) O)) ⦄ :=
  Ranks.places_spec C h vw seeds j base o hs hb ho
end Refine.RimeEarned
