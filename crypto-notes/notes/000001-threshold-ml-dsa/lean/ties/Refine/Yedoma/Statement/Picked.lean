import Refine.Yedoma.Statement.Laid
/-! # The lists of places and digits

Each place of a nonce and each digit takes a line of its own, whose opened top is not zero, and the lines of a pool serve in order. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open _root_.seed_engine.program (Public)
open Deal (Lines)
open Pieces (number)

/-- The lines of a pool whose top is not zero, in order. -/
def Replies.good (y : Replies) (l : Lines) (top : List Public) (pool : ℕ) : List ℕ :=
  ((List.range (l.pools[pool]!.2 * l.each)).map (l.lane pool)).filter fun k => number y top k ≠ some 0
/-- No line but noLane stands twice, and each one has a top other than zero. -/
def Replies.Fresh (y : Replies) (top : List Public) (x : List ℕ) : Prop :=
  (x.filter (· ≠ noLane)).Nodup ∧ ∀ k ∈ x, k ≠ noLane → ∃ h ∈ number y top k, h ≠ 0

/-- **The lines that serve.** A pool gives its first good lines. Part number i of a pool of nonces takes those from the places of the
parts before it on, and need i of a pool of digits takes the lines 2 i and 2 i + 1. No line serves twice in a slot. -/
def PicksFresh : Prop := ∀ (L : Layout) n U carried (y : Replies), L.Stands n U carried → L.Links n → ∀ l ∈ L.slots,
  (∀ x ∈ l.2.places y, y.Fresh l.2.top x.flatten ∧ ∀ k < l.2.pools.length, ∀ i (h : i < l.2.pools[k]!.length),
    let (g, a) := (l.2.pools[k]!)[i]
    ∀ t < l.2.lots[g]!.size, (x[g]!)[a * l.2.lots[g]!.size + t]! =
      (y.good l.2.nonces l.2.top k).getD (placesOf l.2.lots (l.2.pools[k]!.take i) + t) noLane) ∧
  ∀ x ∈ l.2.picked L.profile L.order y, y.Fresh l.2.digitTop x.flatten.flatten ∧ ∀ r < L.profile.slots,
    ∀ i (h : i < (needs L.profile L.order l.2.lots r).length), let (g, lane) := (needs L.profile L.order l.2.lots r)[i]
      ∀ s < 2, ((x[g]!)[s]!)[lane]! = (y.good l.2.digits l.2.digitTop r).getD (2 * i + s) noLane

end Refine.Yedoma
