import Model.RO.Kem
/-! A KEM whose secret key is a seed. -/
namespace E2E.AN
open Skel E2E E2E.RO

/-- The law of public key and seed, and the secret key from the seed. -/
structure Seeds (K : Kem1) where
  gen : Dist (K.EK × Bytes)
  dk : Bytes → K.DK
abbrev Seeds.kem {K : Kem1} (Z : Seeds K) : Kem1 where
  EK := K.EK
  DK := Bytes
  CT := K.CT
  gen := Z.gen
  ok := K.ok
  enc := K.enc
  dec x := K.dec (Z.dk x)
  encI := K.encI
  enc_eq := K.enc_eq

end E2E.AN
