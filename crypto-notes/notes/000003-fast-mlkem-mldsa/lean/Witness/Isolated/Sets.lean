import Witness.Isolated.Schemes
/-! # The middle parameter sets -/
set_option maxRecDepth 100000
namespace PQ.Isolated.Schemes
open NistP.Edge Controls Api Api.Claims Spec

open Kem Kem.Claims Twin.Kem in
open Standards.Fips203 (ML_KEM_768) in
theorem ek768 : ¬PreparesEk "768" ML_KEM_768 := fun s =>
  have mem : params ML_KEM_768 ∈ sets := .tail _ (.head _)
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) ((inputs _ mem).2.1 [] (.head _)).1 (ek_samples mem)
    (no_encaps mem (Zero.lazy (n := 4) (by decide +kernel))) (.head _) fun m p q k => s m p q k (.tail _ (.head _))

open Dsa Dsa.Run Math.Dsa in
open Standards.Fips204 (ML_DSA_65) in
theorem mu65 : ¬PreparesSk "65" ML_DSA_65 "sign_prepared_mu" (MlDsa.signMuC ML_DSA_65) := fun s =>
  let ⟨_, _, _, _, _, h, _⟩ := signing (.inr (.inl rfl))
  unprepared (Zero.lazy (n := 3) (by decide +kernel)) h.1 trivial (no_sign_mu (P := ML_DSA_65) (Zero.lazy (n := 4) (by decide +kernel)) h)
    (.tail _ (.head _)) fun m p q k => s m p q k (.tail _ (.head _))

end PQ.Isolated.Schemes
