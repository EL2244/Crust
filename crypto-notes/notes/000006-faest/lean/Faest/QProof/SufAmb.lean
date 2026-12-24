import Faest.QProof.HopAmb
import Faest.QProof.SufDefsQ
namespace Faest
open Ctx
theorem suf_amb {C : Ctx} {q : Tag → Nat} {qs d : Nat} {rt : Rat → Rat} {B : QProg C.WSig C.P.M d (Bits × Bits)}
    (hC : C.OK) (hem : C.P.em = false) (hB : C.QBnd B q qs) (hrt : IsRoot rt) (pk) :
    probQROM (C.G6 pk B (C.finAmb C.finSuf pk)) ≤ C.qEpsAmb rt q qs := hop_amb_gen hC hem hB hrt _ pk
end Faest
