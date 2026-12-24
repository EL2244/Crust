import Rime.Counted.Proof.KeyBox.Plan
import Rime.Counted.Proof.Protocol.Price
open Rime.Counted.Protocol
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
variable {x : Caps} {φ : Fees} {v w a : _root_.Cost.Val} {α β : Type} {b j k lv m n n' : ℕ}

def _root_.Rime.Counted.Price.sup (p q : Price) : Price := ⟨max p.a q.a, max p.β q.β, max p.ψ q.ψ, max p.μ q.μ, max p.γ q.γ, max p.call q.call,
  max p.big q.big, max p.cell q.cell, max p.bit q.bit, max p.long q.long, max p.op q.op, max p.req q.req⟩
def _root_.Rime.Counted.Price.Le (p q : Price) : Prop := p.a ≤ q.a ∧ p.β ≤ q.β ∧ p.ψ ≤ q.ψ ∧ p.μ ≤ q.μ ∧ p.γ ≤ q.γ ∧ p.call ≤ q.call ∧ p.big ≤ q.big ∧
  p.cell ≤ q.cell ∧ p.bit ≤ q.bit ∧ p.long ≤ q.long ∧ p.op ≤ q.op ∧ p.req ≤ q.req
theorem _root_.Rime.Counted.Price.Le.«at» {p q : Price} (h : p.Le q) (φ : Fees) : p.at φ ≤ q.at φ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := h; unfold Price.at; gcongr
theorem le_sup (p q : Price) (φ : Fees) : p.at φ ≤ (p.sup q).at φ ∧ q.at φ ≤ (p.sup q).at φ := by
  constructor <;> refine Price.Le.at ?_ φ <;> simp [Price.Le, Price.sup]
def more (p : Price) (k : ℕ) : Price := { p with a := p.a + k }
theorem more_at (p : Price) : (more p k).at φ = p.at φ + k := by simp only [more, Price.at]; omega
def serving (lv : ℕ) : Rates :=
  { op := { a := 8000, ψ := 1, cell := pick3 lv 0 1 1 }
    req := { a := pick3 lv 18000 4000 4000, cell := pick3 lv 40 0 0, call := pick3 lv 3 0 0, bit := pick3 lv 14385 0 0 }
    call := { a := 60, call := 1 }, big := { a := 60, big := 1 }, bit₀ := 1, bit₁ := 1 }
def served (lv : ℕ) (p : Price) : Price := let r := serving lv
  { a := p.a + 60 * (p.call + p.big) + p.bit + p.op * r.op.a + p.req * r.req.a, β := p.β + p.long, ψ := p.ψ + p.op * r.op.ψ + p.req * r.req.ψ
    μ := p.μ, γ := p.γ, call := p.call + p.req * r.req.call, big := p.big, cell := p.cell + p.op * r.op.cell + p.req * r.req.cell
    bit := p.bit + p.req * r.req.bit, long := p.long }
theorem served_at (p : Price) : p.at ((serving lv).at φ) = (served lv p).at φ := by
  simp only [Price.at, Rates.at, served, serving]; ring
def light (lv : ℕ) : Price :=
  { a := 150000, call := pick3 lv 4 1 1, bit := pick3 lv 14908 13339 13339, cell := 80, ψ := pick3 lv 1 0 0, μ := pick3 lv 0 2 2 }
def drawn (x : Caps) : Price := let n := redo x
  { a := n * (pieceSteps + redraw x + 2570000) + 9000, ψ := 320 * n, call := n + 1, bit := 538 * n + 789, cell := 40 }
def loaded (x : Caps) : Price := { a := hold x * (checkSteps + shareSteps + imageSteps + 2000000) + 2000000 }
def opening (lv : ℕ) : Price :=
  { a := pick3 lv 500000000 900000000 900000000, call := pick3 lv 5 6 11, big := pick3 lv 5 5 10, bit := pick3 lv 6016 8292 12227, cell := 40 }
def firstPrice : Price := { a := 8000000 }
def lastPrice : Price := { a := 1947000000, β := 304, call := 14, bit := 79556, long := 4 }
end Rime.Counted.KeyBox
