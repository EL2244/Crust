import Refine.MoulinMajorityFull.Proof.FipsShake
import Refine.MoulinMajorityFull.Proof.StreamXof
/-! # The oracle calls as functions that code can run

The tables choose some answers by cases that a program cannot test. Calls holds the five functions that the models of
hash.rs read, each with the proof that it is the tables' own, and Calls.of gives them for all tables. -/
namespace Refine.MoulinMajorityFull
open Common (Bytes Dig)

/-- The whole output of G: the 2^25 bytes of the game's stream, and then the bytes of the table more. -/
noncomputable def Tables.gx (X : Tables) (s y : Bytes) : Xof := .join (X.call (.g s y)) (X.more (.g s y))
/-- The whole output of the PRF, formed in the same way. -/
noncomputable def Tables.prfx (X : Tables) (k s y : Bytes) : Xof := .join (X.call (.prf k s y)) (X.more (.prf k s y))

/-- Five functions, each equal to the corresponding function of the tables X. -/
structure Calls (X : Tables) where
  /-- The hash on an input. -/
  (hash : Bytes → Dig)
  /-- G on a label and an input. -/
  (g : Bytes → Bytes → Xof)
  /-- The PRF on a key, a label and an input. -/
  (prf : Bytes → Bytes → Bytes → Xof)
  /-- SHAKE256 and SHAKE128 at the tables, in this order. -/
  (shake256 shake128 : Bytes → Xof)
  hash_eq : ∀ y, hash y = X.call (.hash y)
  g_eq : g = X.gx
  prf_eq : prf = X.prfx
  shake256_eq : shake256 = X.shake256
  shake128_eq : shake128 = X.shake128
/-- The functions of the tables X themselves. -/
noncomputable def Calls.of (X : Tables) : Calls X :=
  ⟨fun y => X.call (.hash y), X.gx, X.prfx, X.shake256, X.shake128, fun _ => rfl, rfl, rfl, rfl, rfl⟩
end Refine.MoulinMajorityFull
