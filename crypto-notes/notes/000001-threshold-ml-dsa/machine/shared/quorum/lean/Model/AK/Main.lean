import Model.AK.OneMain
import Model.AK.OneByte
import Model.AK.OnePair
import Model.AK.OneCorruption
import Model.AK.OneKem
import Model.AK.Count
import Model.AK.Split
import Model.AK.TwoMain
import Model.AK.Alias
namespace E2E.AK
open E2E.RO E2E.SB Classical

theorem hopOne (K : Kem1) : StmtOne K := one_of fun q => match q with
  | .adv c => step1_adv c
  | .corruption p => step1_corruption p
  | .q (.hash x) => step1_hash x
  | .q (.ro c) => step1_ro c
  | .q (.ek _) => step1_ek _
  | .q (.hedge _) => step1_hedge _
  | .q (.derive a c) => if h : treeCall c then step1_tree a c h else step1_key a c h
  | .q (.enc ..) => step1_enc _ _ _ _ _
  | .q (.encTo ..) => step1_encTo _ _ _ _ _
  | .q (.dec ..) => step1_dec _ _
  | .q (.pair ..) => step1_pair _ _ _ _ _ _ _
  | .q (.eval ..) => step1_eval _ _
  | .q (.check ..) => step1_check _ _ _ _
  | .q (.vkey ..) => step1_vkey _ _ _ _
  | .q (.seal ..) => step1_seal _ _ _ _ _ _
  | .q (.sum ..) => step1_sum _ _
  | .q (.mention _) => step1_mention _
  | .q (.tell _) => step1_tell _
theorem hopAlias (K : Kem1) : StmtAlias K := alias_of hopS (hopOne K) (hopCount K) (hopSplit K) (hopTwo K)

end E2E.AK
