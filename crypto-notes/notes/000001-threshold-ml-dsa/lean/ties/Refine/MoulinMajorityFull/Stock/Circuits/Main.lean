import Refine.MoulinMajorityFull.Main.Held
import Refine.MoulinMajorityFull.Stock.Circuits.Proof.Narrow
import Refine.MoulinMajorityFull.Stock.Proof.Streams
/-! # Forgery by the verifier of FIPS 204, with the solvers read at named circuits: the theorems -/
namespace Refine.MoulinMajorityFull.Stock.Circuits
open moulin_majority_full.ring (heldExt_tables heldExt_laws)
theorem bound_at_circuits : Claim := fun hw =>
  have h (E hE laws N) : Bounds N fun G => signerProgram (G := G) E :=
    have b := onCode hw E hE laws N; have p := plain_of b
    ⟨onCode_iff.2 b, plainFor_iff.2 p.defeated, plainFor_iff.2 p.forged, plainFor_iff.2 p.unbacked, plainFor_iff.2 p.underapproved,
      plainFor_iff.2 p.unapproved⟩
  ⟨h, fun C N => h _ (heldExt_tables C) (heldExt_laws C) N⟩
theorem streams_at_circuits : StreamsClaim := fun hw =>
  have h (E hE laws N) : OnStreams N fun G => signerProgram (G := G) E := onStreams_iff.2 (onStreams_holds hw E hE laws N)
  ⟨h, fun C N => h _ (heldExt_tables C) (heldExt_laws C) N⟩
theorem same_programs : SamePrograms := fun _ _ => ⟨onCode_iff, fun _ => plainFor_iff, onStreams_iff⟩
theorem same_premise : SamePremise := fun _ _ _ _ _ _ _ ok =>
  ⟨fun _ a s _ => atCircuits ok a s, fun _ a s _ => atWiderCircuits ok a s,
    fun _ a s kem mlwe sis _ _ => have t := ((atCircuits ok a s (claim := fun _ _ => True)).2 fun _ _ _ => trivial).2 kem mlwe sis
      solved_iff ok t.1.2 (fun κ => (t.2.1 κ).1.2) fun κ => (t.2.1 κ).2.2,
    fun _ a s kem mlwe sis _ _ => have t := ((atWiderCircuits ok a s (claim := fun _ _ => True)).2 fun _ _ _ => trivial).2 kem mlwe sis
      solved_iff ok (same_wider t.1) (fun κ => same_wider (t.2.1 κ).1) fun κ => same_wider (t.2.1 κ).2,
    fun _ _ => overLayers ok⟩
end Refine.MoulinMajorityFull.Stock.Circuits
