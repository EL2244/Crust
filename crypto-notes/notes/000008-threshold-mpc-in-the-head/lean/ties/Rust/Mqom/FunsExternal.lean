import Rust.Mqom.Types
import TfCore.Funs
/-! The model of the guard does not call these. -/
open Aeneas Aeneas.Std Result

def mqom.keys.SecretKey.Insts.Tf_coreGuardSpare.clear_spare (k : mqom.keys.SecretKey) : Result mqom.keys.SecretKey := ok k
def mqom.presignature.Presignature.Insts.Tf_coreGuardSpare.clear_spare (p : mqom.presignature.Presignature) :
    Result mqom.presignature.Presignature := ok p
