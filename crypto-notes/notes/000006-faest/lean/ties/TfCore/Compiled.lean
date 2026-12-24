import Faest.Spec.AES
import Standards.Fips197.Fast
import Standards.Fips202.Fast
/-! Compiled code calls the faster forms of AES and Keccak that note 000014 proves equal to the definitions. -/
open Standards

recompile Faest.aes
