import Rime.Counted.Proof.Protocol.Party
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
noncomputable section
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.checkSynthOrder false
namespace Rime.Counted.Protocol
open Classical Finset Common Cost.Val
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog)
open Cost.Data (code)
open Cost.Met (bytes_size list_size fun_size fq_size mat_size vec_size)
open scoped ENNReal
variable {α β : Type} {x : Caps} {a a' b b' e e' k m m' n s N : ℕ}

def redraw (x : Caps) : ℕ := if x.ρ.t < x.ρ.n then 0 else checkSteps + 400000
def draws (x : Caps) : ℕ := hold x * redo x
def piecePrice (x : Caps) : Price :=
  { a := redo x * (pieceSteps + redraw x + 320 * blockSteps + 10000) + 2000, ψ := 320 * redo x, call := redo x + 1, bit := 538 * redo x + 789 }
def loadPrice (x : Caps) : Price :=
  { a := draws x * (pieceSteps + redraw x + 320 * blockSteps + 10000) + hold x * (checkSteps + shareSteps + imageSteps + 720000) + 2900000,
    ψ := 320 * draws x + 5,
    call := draws x + hold x + 6, big := 1, bit := 538 * draws x + 789 * hold x + 3143 }
def checkPrice : Price := { a := 429000, β := 1, long := 1, call := 7, big := 2, bit := 418830 }
def recoverPrice (x : Caps) : Price := let p := loadPrice x
  { a := p.a + 14800000, β := 1, long := 1, ψ := p.ψ, call := p.call + 8, big := 4, bit := p.bit + 424242, op := 2 }
def unboxedPrice : Price := { a := 12800000, β := 1, long := 1, call := 8, big := 3, bit := 424242, op := 2 }
def startPrice (x : Caps) : Price :=
  { a := 20300 + 2730 * hold x, β := 1, long := 1, call := 10 + 4 * hold x, bit := 12806 + 2148 * hold x, op := 4 + 4 * hold x }
def stepPrice (x : Caps) : Price := let p := loadPrice x
  { a := p.a + 152900150, β := 1, long := 1, ψ := p.ψ, μ := 9, call := draws x + 48 + 6 * hold x, big := 9, bit := 2025394,
    op := 6 + 5 * hold x }
def spillPrice (x : Caps) : Price :=
  { a := 126400 + 700 * hold x, μ := 5, call := 12 + hold x, bit := 123175 + 537 * hold x, op := 6 + hold x }
end Rime.Counted.Protocol
