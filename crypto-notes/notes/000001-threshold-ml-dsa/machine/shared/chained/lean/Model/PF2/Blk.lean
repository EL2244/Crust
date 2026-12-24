import Model.PF2.BlkEasy
import Model.PF2.BlkEnd
import Model.PF2.BlkSample
import Model.PF2.BlkPsi
import Model.PF2.BlkChalIx
namespace E2E.PF2

theorem blocks : StBlocks := Bk.blocks_of fun E k w n q => match q with
  | .hash x => Bk.step_hash E k w n x
  | .kg q => Bk.step_kg E k w n q
  | .sample f K H xk => Bk.step_sample E k w n f K H xk
  | .psi b I M kn ts => Bk.step_psi E k w n b I M kn ts
  | .test b I => Bk.step_test E k w n b I
  | .chalIx b I g => Bk.step_chalIx E k w n b I g
  | .encResp b I i j => Bk.step_encResp E k w n b I i j
  | .key b I i j y => Bk.step_key E k w n b I i j y

end E2E.PF2
