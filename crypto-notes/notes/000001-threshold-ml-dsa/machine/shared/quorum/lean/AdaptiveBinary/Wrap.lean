import Adaptive.Corruption
import MoulinBinary.JoinClock
import Model.QM.Game
/-! The adversary against the program, in games with adaptive corruption. an gives the answer of the machine from that of the program; none after a fault. -/
namespace Threshold.Moulin.On
open Skel Skel.Q
open E2E (Y)

variable {C X σ F : Type} (an : C × X → Ans → Option Ans)
def bare : Adaptive (C × X) → Adaptive C | .base c => .base c.1 | .corrupt p => .corrupt p
def answerL : Adaptive (C × X) → Ans ⊕ Loot σ → Option (Ans ⊕ Loot σ)
  | .base c, .inl a => (an c a).map .inl
  | _, a => some a
def wrapL [Inhabited F] : Prog (Adaptive (C × X)) (Ans ⊕ Loot σ) F → Prog (Adaptive C) (Ans ⊕ Loot σ) F
  | .ret o => .ret o
  | .ask c k => .ask (bare c) fun a => (answerL an c a).elim (.ret default) fun a => wrapL (k a)
  | .coin d k => .coin d fun b => wrapL (k b)
def wrapLQ [Inhabited F] {G : Reg XQ Y} : QP G (Adaptive (C × X)) (Ans ⊕ Loot σ) F → QP G (Adaptive C) (Ans ⊕ Loot σ) F
  | .ret o => .ret o
  | .ask c k => .ask (bare c) fun a => (answerL an c a).elim (.ret default) fun a => wrapLQ (k a)
  | .coin d k => .coin d fun b => wrapLQ (k b)
  | .meas I k => .meas I fun o => wrapLQ (k o)
  | .qry u k => .qry u (wrapLQ k)
end Threshold.Moulin.On
