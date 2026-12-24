/-! The constants of the attacks. Written by tools/gen/witness_nums.py; do not edit. -/
namespace Sylvanite.Par

/-- Bounds on the coefficients of t P_v and of the lifted key, and log2 of about q / 2. -/
abbrev rootV_P192T : Nat := 155
abbrev rootV_V192 : Nat := 148304
abbrev rootV_V192T : Nat := 208902
abbrev rootV_B192 : Nat := 236080
abbrev rootK_P192T : Nat := 45
abbrev rootK_V192 : Nat := 5494
abbrev rootK_V192T : Nat := 7770
abbrev rootK_B192 : Nat := 5494
abbrev half_P192T : Nat := 30
abbrev half_V192 : Nat := 47
abbrev half_V192T : Nat := 47
abbrev half_B192 : Nat := 47
/-- A short key whose squared norm wraps around q, and the norm of t times its second part. -/
abbrev longX_P192T : Nat := 46335
abbrev longX_V192 : Nat := 16770686
abbrev longX_V192T : Nat := 16770686
abbrev longX_B192 : Nat := 16770686
abbrev longY_P192T : Nat := 166
abbrev longY_V192 : Nat := 4947
abbrev longY_V192T : Nat := 4949
abbrev longY_B192 : Nat := 4949
abbrev longD_P192T : Nat := 1063
abbrev longD_V192 : Nat := 6396816
abbrev longD_V192T : Nat := 6399402
abbrev longD_B192 : Nat := 6399402
/-- One nonce forges the key proof with probability at least 2^-odds, without and with grinding. -/
abbrev oddsBare_P192T : Nat := 181
abbrev oddsBare_V192 : Nat := 183
abbrev oddsBare_V192T : Nat := 183
abbrev oddsBare_B192 : Nat := 183
abbrev odds_P192T : Nat := 203
abbrev odds_V192 : Nat := 205
abbrev odds_V192T : Nat := 205
abbrev odds_B192 : Nat := 205
/-- A compressed value that t moves beyond the range of decryption. -/
abbrev far_P192T : Nat := 13825
abbrev far_V192 : Nat := 1047779
abbrev far_V192T : Nat := 1047788
abbrev far_B192 : Nat := 1047777
/-- ClientPlain: typical sizes of w and beta, the error and the multiplier. -/
abbrev typW_P192T : Nat := 1036000
abbrev typB_P192T : Nat := 33
abbrev plainE_P192T : Nat := 1396360
abbrev plainD_P192T : Nat := 2792721
/-- OmuProbes: the range, the ciphertext, the first coefficient of t, and the number of requests. -/
abbrev probeM_P192T : Nat := 476
abbrev probeY_P192T : Nat := 48
abbrev tHead_P192T : Nat := 6
abbrev probes_P192T : Nat := 2193408
/-- Controls: the arguments of numA. -/
abbrev q_P192T : Nat := 2146959361
abbrev qb_P192T : Nat := 31
abbrev psi_P192T : Nat := 923748721
abbrev k_P192T : Nat := 34
abbrev rows_P192T : Nat := 97
abbrev ell_P192T : Nat := 22
abbrev eta_P192T : Nat := 25
abbrev thr_P192T : Nat := 56
/-- ClientAlgebra: the bound on a blind, three multipliers and two digits. -/
abbrev blindMax_V192 : Nat := 171472
abbrev blindMax_V192T : Nat := 300076
abbrev blindMax_B192 : Nat := 163817
abbrev mul1_V192 : Nat := 816893019
abbrev mul1_V192T : Nat := 465855971
abbrev mul1_B192 : Nat := 854022567
abbrev mul2_V192 : Nat := 206751704650
abbrev mul2_V192T : Nat := 77922071591
abbrev mul2_B192 : Nat := 164980442145
abbrev mul3_V192 : Nat := 56029711960210
abbrev mul3_V192T : Nat := 13313542517588
abbrev mul3_B192 : Nat := 34975853734791
abbrev digit1_V192 : Nat := 1355
abbrev digit1_V192T : Nat := 3588
abbrev digit1_B192 : Nat := 1696
abbrev digit2_V192 : Nat := 5
abbrev digit2_V192T : Nat := 21
abbrev digit2_B192 : Nat := 8
/-- TokDesk: the text of the list of keys, and SHA-256 of the two keys. -/
abbrev listingLen : Nat := 339
abbrev listingText : Nat := 0x7b226973737565722d726571756573742d757269223a22222c22746f6b656e2d6b657973223a5b7b226e6f742d6166746572223a343030303030302c226e6f742d6265666f7265223a3832303830302c22746f6b656e2d6b6579223a2241775145424151454241514542415145424151454241514542415145424151454241514542415145424151454241514542415145424151454241514542415145424151454241514542415145222c22746f6b656e2d74797065223a32313235317d2c7b226e6f742d6166746572223a313831343430302c226e6f742d6265666f7265223a302c22746f6b656e2d6b6579223a2241774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d4441774d44222c22746f6b656e2d74797065223a32313235317d5d7d
abbrev sumOld : Nat := 0x22235e9b6d156bd9ef14ebf1f26ad8c80651378577cc3db50ae7eea14c1ce97e
abbrev sumNew : Nat := 0x5d57d542b651bb40e225bf0d2e226de898f1132d8147cb755a4292185be6d375

end Sylvanite.Par
