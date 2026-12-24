/-! The widths and the level that all suites share. Written by params/emit_par.py; do not edit. -/
namespace Sylvanite.Par

/-- A digest, a seed or an output, in words, bytes and bits. -/
abbrev digestWords : Nat := 7
abbrev digestBytes : Nat := 56
abbrev digestBits : Nat := 448
/-- Each round of a proof errs with probability at most `2 ^ -level`. -/
abbrev level : Nat := 202
/-- An element of F_p in limbs of 29 bits, in bytes and in words; `2 ^ fpBits < p < 2 ^ (fpBits + 1)`. -/
abbrev limbs : Nat := 24
abbrev fpBytes : Nat := 83
abbrev fpWords : Nat := 11
abbrev fpBits : Nat := 661
/-- The exponents g and l in words. -/
abbrev gWords : Nat := 8
abbrev lWords : Nat := 4
/-- What is reduced mod p to hash or sample into F_p, in words. -/
abbrev wideWords : Nat := 12
/-- The sum of the absolute values and of the squares of the coefficients of t, for d = 256 and d = 64. -/
abbrev t256L1 : Nat := 11
abbrev t256Sq : Nat := 41
abbrev t64L1 : Nat := 1531
abbrev t64Sq : Nat := 1672029
/-- A bound on the variance of the squared norm of a lift, for d = 256. -/
abbrev liftVar : Nat := 3744
/-- The longest public key and the shortest and longest request of each suite, in bytes. -/
abbrev maxKeyP192T : Nat := 86650
abbrev minReqP192T : Nat := 23480
abbrev maxReqP192T : Nat := 40728
abbrev maxKeyV192 : Nat := 423178
abbrev minReqV192 : Nat := 50816
abbrev maxReqV192 : Nat := 69632
abbrev maxKeyV192T : Nat := 665402
abbrev minReqV192T : Nat := 57344
abbrev maxReqV192T : Nat := 76944
abbrev maxKeyB192 : Nat := 720914
abbrev minReqB192 : Nat := 170224
abbrev maxReqB192 : Nat := 191392

end Sylvanite.Par
