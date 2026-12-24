import Refine.MoulinMajorityFull.Proof.CircuitPath
import Refine.MoulinMajorityFull.Proof.PackedProgBase
import Refine.MoulinMajorityFull.Proof.PackedShowGame
import Refine.MoulinMajorityFull.Proof.ProgramIs
import MoulinMajority.Proof.Packed.Plan
import MoulinMajority.Proof.Packed.SizeForms
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full moulin_majority_full.packed.reveal
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority
variable {G : Setup}

def lastFirst (count first j : ℕ) : ℕ := if j < count - first then first + j else j - (count - first)
def ptsW (t : MoulinMajority.Task G) (V : Dealt) : Bool → ℕ → Fp :=
  fun b j => if b then 0 else V false (lastFirst (count t false).1 (rest t false) j)
def ptsS (t : MoulinMajority.Task G) (V : Dealt) : Bool → ℕ → Fp :=
  fun b j => if b then V true (lastFirst (count t true).1 (rest t true) j) else 0

def flat (l : List Reveal) : List (Kind × ℕ) :=
  l.flatMap fun s => s.covers.val.map fun x => (s.kind, x.val)
def placed : ℕ → List Reveal → List (ℕ × Reveal)
  | _, [] => []
  | p, s :: l => (p, s) :: placed (p + s.covers.val.length) l
def roundAt (t : MoulinMajority.Task G) (p : ℕ) : ℕ × ℕ :=
  ((List.range' 3 9).find? fun e => decide (p < placesTo t (e + 1))).elim (12, 0) fun e => (e, p - placesTo t e)
def EndsFit : Kind → packed.program.Ends → Prop
  | .Square, .Roots => True
  | .Mixed, .Mixed _ => True
  | .Nx, .Kept _ => True
  | .Tie, .Clear _ => True
  | _, _ => False
def outNumber : packed.program.Ends → Option ℕ
  | .Kept q => some q.val
  | .Clear q => some q.val
  | _ => none
def landedAt (t : MoulinMajority.Task G) (V : Dealt) (r : Broadcast G) (e j : ℕ) : Fp :=
  match kindAt t r e j with
  | .Square => V false (place t false 3 + j)
  | .Masked | .Mixed => V false (place t false e + j - if e = 6 then polysPerVector t else 0)
  | _ => 0
def landedTo (t : MoulinMajority.Task G) (V : Dealt) (r : Broadcast G) (n : ℕ) : List Fp :=
  (List.range' 3 (n - 3)).flatMap fun e => (List.range (openedIn t e)).map (landedAt t V r e)
def evalP (V : Dealt) (x : SlotRelation) : List (Fp × Fp) × Fp := (x.pairs.map fun p => (MoulinMajority.read V p.1, MoulinMajority.read V p.2), MoulinMajority.read V x.l)
def outW (c : packed.program.Packed) (q : ℕ) : program.Wires := c.outs.val.getD q ⟨0#u32, 0#u32, 0#u32, 0#u32⟩
def servedBit (c : packed.program.Packed) (x : ℕ) : Bool := ((c.served.val.getD (x / 64) 0#u64).val.testBit (x % 64))

structure Is (c : packed.program.Packed) (t : MoulinMajority.Task G) (seat keeps : Bool) (V : Dealt) (vq : ℕ → Fq)
    (cov : ℕ → Fp) (γ : ℕ → Broadcast G) (n : ℕ) (mw ms : Prog) : Prop where
  round : 3 ≤ n ∧ n ≤ 12 ∧ t.slots ≠ 0
  okT : Ok t
  layout : LayoutIs c.layout t
  wide : Prog.Is c.wide mw ∧ mw.Fine (ptsW t V) ∧ mw.follows = !seat
  summed : Prog.Is c.summed ms ∧ ms.Fine (ptsS t V) ∧ ms.follows = !keeps
  dealt : mw.dealt false = (count t false).1 ∧ mw.dealt true = 0 ∧ ms.dealt false = 0 ∧ ms.dealt true = (count t true).1
  zero : (keeps = false → V true = 0) ∧ (seat = false → V = 0)
  indexed : keeps = true → seat = true
  covers : wordsP c.covers = (if seat then (List.range (coverCount t)).map cov else []) ∧ OkP c.covers
  keptQ : wordsQ c.kept_q = (if keeps then (List.range (count t true).2).map vq else []) ∧ OkQ c.kept_q
  kept : (c.kept : alloc.vec.Vec field.Fp).val = []
  zeros : c.zeros.val = start t (max n 4)
  ties : c.ties.val = ((c.named.val.filter fun e => e.2.1.kind = .Tie).map (·.2.1.covers.val.length)).sum
  served : c.served.val.length = (Packed.width t * (mixing t + tied t) + 63) / 64 ∧
    ∀ x < Packed.width t * (mixing t + tied t),
      servedBit c x = decide (x ∈ c.named.val.flatMap fun e => e.2.1.covers.val.map (·.val))
  named : c.next.val ≤ c.named.val.length ∧ (c.named.val.map (·.1.val)).Pairwise (· < ·) ∧
    (∀ e ∈ c.named.val, EndsFit e.2.1.kind e.2.2) ∧
    (∀ e ∈ c.named.val.take c.next.val, e.1.val < c.places.val) ∧ (∀ e ∈ c.named.val.drop c.next.val, c.places.val ≤ e.1.val) ∧
    (c.named.val.filterMap fun e => outNumber e.2.2) = List.range c.outs.val.length
  flying : c.in_transit.val = []
  places : c.places.val = placesTo t n ∧ mw.landed = placesTo t n ∧ mw.values = landedTo t V (γ 3) n
  shows : flat c.reveals.val = roundsTo t (γ 3) n
  given : wordsP c.given = (if seat then (List.range (place t false n - place t false 3)).map
      (fun g => V false (place t false 3 + g)) else []) ∧
    wordsP c.given_kept = (if keeps then (List.range (place t true n - place t true 3)).map
      (fun g => V true (place t true 3 + g)) else [])
  delta : if n = 3 then c.delta.len.val = 0 else mw.Has (wv c.delta) (roots t)
    (fun _ j => V false (place t false 3 + roots t + j))
  clear : c.clear.val.map (fun e => (e.1.val, wordsP e.2)) = ((placed 0 c.reveals.val).filter (·.2.kind = .Good)).map
    fun e => (e.1, outsOf t V γ .Good 11 (e.1 - placesTo t 11) e.2.covers.val.length)
  outs : ∀ e ∈ c.named.val, ∀ q, outNumber e.2.2 = some q → q < c.outs.val.length ∧
    if e.1.val < c.places.val then (∃ f, ms.Has (wv (outW c q)) (t.slots * e.2.1.covers.val.length) f) ∧
      ((keeps = true ∨ e.2.1.kind ≠ .Tie) → ms.Has (wv (outW c q))
        (t.slots * e.2.1.covers.val.length) fun _ y => (outsOf t V γ e.2.1.kind (roundAt t e.1.val).1 (roundAt t e.1.val).2
          e.2.1.covers.val.length).getD y 0)
    else (outW c q).len.val = 0
  masks : ∀ e ∈ c.named.val, ∀ m, e.2.2 = .Mixed m → IsW c.wide m (wv m) ∧
    mw.Has (wv m) e.2.1.covers.val.length (fun _ j => V false (e.2.1.covers.val.getD j 0#u32).val) ∧
    ∀ a ∈ e.2.1.covers.val, a.val < Packed.width t * mixing t
  reads : (seat = true → c.reads.val = []) ∧ c.reads.val.length ≤ c.reveals.val.length
  outputs : c.outputs.val.length = c.reveals.val.length ∧ ∀ i < c.reveals.val.length,
    wordsP (c.outputs.val.getD i default) = match (placed 0 c.reveals.val)[i]? with
      | none => []
      | some (p, s) => if seat = false ∨ (keeps = false ∧ (s.kind = .Nx ∨ s.kind = .Tie)) then []
          else outsOf t V γ s.kind (roundAt t p).1 (roundAt t p).2 s.covers.val.length
  closed : c.closed = false
  ok : OkP c.given ∧ OkP c.given_kept ∧ ∀ o ∈ c.outputs.val, OkP o
  tieCovers : ∀ e ∈ c.named.val, ∀ x ∈ e.2.1.covers.val,
    Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates ≤ x.val → x.val < Packed.width t * (mixing t + tied t) →
      x.val < Packed.width t * mixing t + 11 * polysPerUnit t * t.candidates + c.ties.val
  okClear : ∀ e ∈ c.clear.val, OkP e.2
  within : ∀ p ∈ placed 0 c.reveals.val, (roundAt t p.1).2 + p.2.covers.val.length ≤ openedIn t (roundAt t p.1).1
  plain : (wv c.delta).listed = 0 ∧ ∀ q, (wv (outW c q)).listed = 0
  squares : (c.named.val.head?.map fun e => (e.1.val, e.2.1.kind, e.2.1.covers.val.length)) = some (0, .Square, roots t) ∧
    ∀ e ∈ c.named.val.tail, e.2.1.kind ≠ .Square
  inWide : ∀ e ∈ c.named.val, 0 < e.2.1.covers.val.length ∧ e.1.val + e.2.1.covers.val.length ≤ mw.count
  boarded : (c.named.val.take c.next.val).map (fun e => (e.1.val, e.2.1)) =
    (placed 0 c.reveals.val).filter fun p => p.2.kind ∈ [.Square, .Mixed, .Nx, .Tie]
  landedClaims : ∀ ys, (mw.board (mw.path ys)).take mw.landed =
    (List.range' 3 (n - 3)).flatMap fun e => (showsAt t (γ 3) e).map (evalP V)
  records : (∀ r ∈ c.wide.claims.val, 0 < r.len.val) ∧ c.wide.received.val = c.reveals.val.length ∧
    (c.wide.claims.val.take c.wide.received.val).map (·.len.val) = c.reveals.val.map (·.covers.val.length)
  headPer : (c.wide.claims.val.head?.map (·.per.val)) = some 1
end Refine.MoulinMajorityFull.Packed
