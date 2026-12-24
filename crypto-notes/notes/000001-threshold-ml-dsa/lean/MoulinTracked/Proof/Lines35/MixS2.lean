import MoulinTracked.Proof.Lines35.MixS2A
import MoulinTracked.Proof.Lines35.MixS2B
import MoulinTracked.Proof.Lines35.MixS2C
import MoulinTracked.Proof.Lines35.MixS2D

namespace MoulinTracked.Proof.Lines35.Mix

set_option maxRecDepth 100000

lemma base2 : T2.Base := by decide +kernel

lemma psi_chk : ∀ k < 53, PsiQ (3 / 2) (at1 rad k) (at1 exq k) (at1 psi2 k) k := by decide +kernel

lemma step2 (L : ℕ) (hL : L ≤ 52) : T2.step L = true := by
  interval_cases L
  exacts [s2_0, s2_1, s2_2, s2_3, s2_4, s2_5, s2_6, s2_7, s2_8, s2_9, s2_10, s2_11, s2_12, s2_13,
    s2_14, s2_15, s2_16, s2_17, s2_18, s2_19, s2_20, s2_21, s2_22, s2_23, s2_24, s2_25, s2_26, s2_27,
    s2_28, s2_29, s2_30, s2_31, s2_32, s2_33, s2_34, s2_35, s2_36, s2_37, s2_38, s2_39, s2_40, s2_41,
    s2_42, s2_43, s2_44, s2_45, s2_46, s2_47, s2_48, s2_49, s2_50, s2_51, s2_52]

end MoulinTracked.Proof.Lines35.Mix
