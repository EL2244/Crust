/-!
# Labels

The index of the instruction at each label of the aarch64 routines, written by `tools/bytes.py`. No
claim names them.
-/

namespace FrodoAsm.Arm.Frodo

abbrev as_dot.at_to_plain : Nat := 156
abbrev as_dot.at_state : Nat := 157
abbrev as_dot.at_round : Nat := 197
abbrev as_dot.at_to_round : Nat := 645
abbrev as_dot.at_to_state : Nat := 689
abbrev as_dot.at_plain : Nat := 690
abbrev as_dot.at_group : Nat := 705
abbrev as_dot.at_to_group : Nat := 820
abbrev as_dot.at_return : Nat := 856
abbrev as_mla.at_to_plain : Nat := 247
abbrev as_mla.at_state : Nat := 248
abbrev as_mla.at_round : Nat := 288
abbrev as_mla.at_to_round : Nat := 614
abbrev as_mla.at_to_state : Nat := 658
abbrev as_mla.at_plain : Nat := 659
abbrev as_mla.at_group : Nat := 668
abbrev as_mla.at_to_group : Nat := 884
abbrev as_mla.at_return : Nat := 901
abbrev prep_dot.at_loop : Nat := 19
abbrev prep_dot.at_to_loop : Nat := 111
abbrev prep_dot.at_return : Nat := 115
abbrev prep_mla.at_loop : Nat := 16
abbrev prep_mla.at_to_loop : Nat := 122
abbrev prep_mla.at_return : Nat := 123
abbrev rows_as_dot.at_loop : Nat := 26
abbrev rows_as_dot.at_to_loop : Nat := 116
abbrev rows_as_dot.at_return : Nat := 145
abbrev rows_as_mla.at_loop : Nat := 11
abbrev rows_as_mla.at_to_loop : Nat := 57
abbrev rows_as_mla.at_return : Nat := 64
abbrev rows_sa_dot.at_column : Nat := 2
abbrev rows_sa_dot.at_high : Nat := 21
abbrev rows_sa_dot.at_to_high : Nat := 56
abbrev rows_sa_dot.at_low : Nat := 76
abbrev rows_sa_dot.at_to_low : Nat := 107
abbrev rows_sa_dot.at_to_column : Nat := 135
abbrev rows_sa_dot.at_return : Nat := 136
abbrev rows_sa_mla.at_column : Nat := 0
abbrev rows_sa_mla.at_row : Nat := 11
abbrev rows_sa_mla.at_to_row : Nat := 51
abbrev rows_sa_mla.at_to_column : Nat := 63
abbrev rows_sa_mla.at_return : Nat := 64
abbrev sa_dot.at_to_plain : Nat := 124
abbrev sa_dot.at_state : Nat := 125
abbrev sa_dot.at_round : Nat := 165
abbrev sa_dot.at_to_round : Nat := 559
abbrev sa_dot.at_to_state : Nat := 603
abbrev sa_dot.at_plain : Nat := 604
abbrev sa_dot.at_group : Nat := 618
abbrev sa_dot.at_to_group : Nat := 715
abbrev sa_dot.at_low : Nat := 733
abbrev sa_dot.at_to_low : Nat := 771
abbrev sa_dot.at_return : Nat := 812
abbrev sa_mla.at_to_plain : Nat := 183
abbrev sa_mla.at_state : Nat := 184
abbrev sa_mla.at_round : Nat := 224
abbrev sa_mla.at_to_round : Nat := 549
abbrev sa_mla.at_to_state : Nat := 593
abbrev sa_mla.at_plain : Nat := 594
abbrev sa_mla.at_group : Nat := 605
abbrev sa_mla.at_to_group : Nat := 820
abbrev sa_mla.at_return : Nat := 837
abbrev sample.at_loop : Nat := 22
abbrev sample.at_to_loop : Nat := 79
abbrev sample.at_return : Nat := 80
abbrev squeeze2.at_block : Nat := 88
abbrev squeeze2.at_round : Nat := 90
abbrev squeeze2.at_round1 : Nat := 159
abbrev squeeze2.at_round2 : Nat := 228
abbrev squeeze2.at_round3 : Nat := 297
abbrev squeeze2.at_to_round : Nat := 371
abbrev squeeze2.at_to_block : Nat := 423
abbrev squeeze2.at_return : Nat := 435
abbrev squeeze3.at_block : Nat := 126
abbrev squeeze3.at_round : Nat := 136
abbrev squeeze3.at_round1 : Nat := 351
abbrev squeeze3.at_round2 : Nat := 566
abbrev squeeze3.at_round3 : Nat := 781
abbrev squeeze3.at_to_round : Nat := 1001
abbrev squeeze3.at_to_block : Nat := 1085
abbrev squeeze3.at_return : Nat := 1097
abbrev squeeze4.at_block : Nat := 178
abbrev squeeze4.at_half : Nat := 183
abbrev squeeze4.at_round : Nat := 185
abbrev squeeze4.at_round1 : Nat := 553
abbrev squeeze4.at_round2 : Nat := 921
abbrev squeeze4.at_round3 : Nat := 1289
abbrev squeeze4.at_to_round : Nat := 1665
abbrev squeeze4.at_to_half : Nat := 1756
abbrev squeeze4.at_to_block : Nat := 1808
abbrev squeeze4.at_return : Nat := 1820
abbrev sha3_keccak_f1600_x1_scalar.at_round : Nat := 48
abbrev sha3_keccak_f1600_x1_scalar.at_round1 : Nat := 151
abbrev sha3_keccak_f1600_x1_scalar.at_round2 : Nat := 254
abbrev sha3_keccak_f1600_x1_scalar.at_round3 : Nat := 357
abbrev sha3_keccak_f1600_x1_scalar.at_to_round : Nat := 465
abbrev sha3_keccak_f1600_x1_scalar.at_return : Nat := 511
abbrev sha3_keccak_f1600_x1_sha3.at_round : Nat := 30
abbrev sha3_keccak_f1600_x1_sha3.at_round1 : Nat := 97
abbrev sha3_keccak_f1600_x1_sha3.at_round2 : Nat := 164
abbrev sha3_keccak_f1600_x1_sha3.at_round3 : Nat := 231
abbrev sha3_keccak_f1600_x1_sha3.at_to_round : Nat := 300
abbrev sha3_keccak_f1600_x1_sha3.at_return : Nat := 320

end FrodoAsm.Arm.Frodo
