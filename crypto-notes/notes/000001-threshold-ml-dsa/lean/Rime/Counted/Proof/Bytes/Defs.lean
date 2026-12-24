import Rime.Counted.Proof.Flat
open Cost
noncomputable section
namespace Rime.Counted
open Classical Common Cost.Val
open Rime
open Common (Bytes Prog)
open Cost.Data (code)
variable {x : Caps} {Z Z' : Type} {V : Z → Type} {V' : Z' → Type}

def pieceFee (t : Fees) : ℕ × Val → ℕ
  | (1, v) => (v.snd.nat / 1088 + 2) * t.cell + t.bit * v.fst.size | (2, v) => t.call + t.bit * v.size | (_, v) => t.big + t.bit * v.size
def kept (t : Fees) : Fees := { t with cell := t.cell + 2 ^ 13, call := t.call + 2 ^ 14, big := t.big + 2 ^ 23 + 2 ^ 6, bit := t.bit + 2 }
def Piece.Fits : Piece → Prop | .xof y => y.length = 34 | .bits _ n => n < 2 ^ 16 | _ => True
def pieceReply (L : ℕ) : (p : Piece) → _root_.Cost.Rep (p.Ans L)
  | .str _ | .long _ => exact (α := B L) | .xof _ => exact (α := B 1344) | .bits _ n => exact (α := B n)
def piecePort (θ : Ghost x) (a : ℕ) (t : Fees) : Port Piece (Piece.Ans x.L) :=
  ⟨fun p u => u = .inl (pair (num (pieceAt θ p).1) (pieceAt θ p).2) ∧ (pieceAt θ p).2.size ≤ a ∧ p.Fits, pieceReply x.L,
    fun p => pieceFee t (pieceAt θ p)⟩
def Ways (E : Library) (W : Port Z V) (J : Port Z' V') (route : (z : Z) → Prog Z' V' (V z)) (c : Code) : Prop :=
  ∀ z v, W.call z (.inl v) → Sim 0 J (fun a (y : Val × ℕ) g => W.reply z a y.1 ∧ y.2 + g + 64 ≤ W.fee z) (route z) (run E c v)
def lightWork : ℕ := 2 ^ 22 + 2 ^ 21
def heavyWork : ℕ := 2 ^ 30 + 2 ^ 29 + 2 ^ 25
def cellWork : ℕ := 40960
def bitWork : ℕ := 72
structure Pays (φ t : Fees) : Prop where
  call : t.big + 2 ^ 15 * t.bit + lightWork ≤ φ.call
  big : t.big + 2 ^ 22 * t.bit + heavyWork ≤ φ.big ∧ 30 * t.call + 2 ^ 14 * t.bit + heavyWork ≤ φ.big
  cell : 2 * t.cell + 2 ^ 10 * t.bit + cellWork ≤ φ.cell
  bit : t.bit + bitWork ≤ φ.bit
def wayRates : Rates := { call := { a := lightWork + 2 ^ 23 + 2 ^ 17, big := 1, bit := 2 ^ 15 }, bit₀ := bitWork + 2, bit₁ := 1
                          big := { a := heavyWork + 2 ^ 25, call := 30, big := 1, bit := 2 ^ 22 } }
def wayCell : Price := { a := cellWork + 2 ^ 15, cell := 2, bit := 2 ^ 10 }
def strMore (z : Ora x.T) : ℕ := if Heavy z then 2 ^ 22 else 2 ^ 11
def strWork (z : Ora x.T) : ℕ := if Heavy z then 2 ^ 30 else 2 ^ 18
def listWork (z : Ora x.T) : ℕ := if Heavy z then 2 ^ 14 else 2 ^ 12
def readWork (z : Ora x.T) : ℕ := if Heavy z then 2 ^ 29 else 2 ^ 22 + 2 ^ 20
end Rime.Counted
