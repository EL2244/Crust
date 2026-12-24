import Common.Tools.Norm
import Cost.Proof.LogicParts
import Shared.Games.Spec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 100000
namespace Cost
open Classical Shared.Games Cost.Val
open Cost.Data (code)
variable {E : Library} {v : Val} {c c' : Code} {a b k m m' n : ℕ}

section
instance {x : Vec n ℤ} {i : Fin n} {r} [h : Ev E v (fun k : Fin 256 => x (finProdFinEquiv (i, k))) (table r) c m] :
    Ev E v (part x i) (table r) c m := h
instance {x : Vec 6 Fq} {r r'} [h : Ev E v x (table r) c m] [h' : ∀ z : Held (table r : Rep (Vec 6 Fq)),
    Ev E (under v z.w) (fun i => (((2 ^ (b + 1) * (z.a i).val + q) / (2 * q) : ℕ) : ZMod (2 ^ b))) (table r') c' m'] :
    Ev E v (enc' b x) (table r') (.comp c' c) (m + m' + 1) := h.once (f := enc' b) h'
end

end Cost
