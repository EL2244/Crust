import Rime.Counted.Proof.KeyBox.Fee
import Rime.Counted.Proof.Signing.Join
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 400
namespace Rime.Counted.KeyBox
open Classical Function Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog call sample unif each)
open Cost.Data (code)
open scoped ENNReal
variable {x : Caps} {v w a : _root_.Cost.Val} {α β : Type} {b j k lv m n n' : ℕ}

def asked (x : Caps) (lv : ℕ) : Price := let p := served lv (stepPrice x.ρ)
  { p with a := p.a + 26000000, β := p.β + 16, cell := p.cell + 40, call := p.call + pick3 lv 1 0 0, bit := p.bit + pick3 lv 267 0 0 }
def heavy (x : Caps) (lv : ℕ) : Price :=
  if lv = 13 then opening lv else (opening lv).sup ((loaded x).sup ((asked x lv).sup (if lv = 3 then drawn x else {})))
def rates (x : Caps) (lv : ℕ) : Rates :=
  { op := more (light lv) 1200, req := more (heavy x lv) 1200, call := { a := 17000, call := 1, bit := pick3 lv 3125 4096 4096 }
    big := { a := pick3 lv 3000 126001000 126001000, big := pick3 lv 1 1 2, call := pick3 lv 0 1 6, bit := pick3 lv 1820 4096 8031 }, bit₀ := 1, bit₁ := 1 }
end Rime.Counted.KeyBox
