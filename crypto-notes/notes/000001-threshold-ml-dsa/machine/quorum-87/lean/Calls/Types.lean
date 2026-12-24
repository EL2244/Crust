import Calls.AskAll
import Calls.Basics
import Model.PK.Main
import Model.PF.KoOf
namespace Vecs
open Skel E2E Classical
noncomputable section

abbrev T48 := Fin 64 → Fin 256
def cut48 (y : Y) : T48 := fun i => y ⟨i.val, by omega⟩
instance : Add Wv := ⟨fun a b n => a n + b n⟩
end
end Vecs
