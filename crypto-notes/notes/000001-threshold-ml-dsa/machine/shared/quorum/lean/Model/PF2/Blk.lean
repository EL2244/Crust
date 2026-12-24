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
  | .chalIx b I => Bk.step_chalIx E k w n b I
  | .key b I g => Bk.step_key E k w n b I g

end E2E.PF2
