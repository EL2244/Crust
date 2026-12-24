import Refine.MoulinMajorityFull.Proof.PackedCheckView
import Refine.MoulinMajorityFull.Proof.PackedProgBase
import Refine.MoulinMajorityFull.Proof.ProgramIs
open Common Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Classical MoulinMajority

variable {G : Setup}

def kdOf : packed.reveal.Kind → Kd
  | .Square => .square | .Masked => .masked | .Mixed => .mixed | .Nx => .nx | .Tie => .tie | .Good => .good

structure ViewOf (c : packed.program.Packed) (V : View) (m : Prog) (ys : ℕ → Fp) : Prop where
  count : c.reveals.val.length = V.shows ∧ c.wide.claims.val.length = V.shows ∧ c.outputs.val.length = V.shows
  each : ∀ s < V.shows, ∃ r sh o, c.wide.claims.val[s]? = some r ∧ c.reveals.val[s]? = some sh ∧
    c.outputs.val[s]? = some o ∧ kdOf sh.kind = V.kind s ∧ sh.covers.val.length = V.values s ∧
    r.len.val = V.values s ∧ r.per.val = V.pairs s ∧
    (∀ i < V.values s, ∀ p < V.pairs s, m.val ys ((wv r.x).get m.lists (r.per.val * i + p)) = V.pair s p 0 i ∧
      m.val ys ((wv r.y).get m.lists (r.per.val * i + p)) = V.pair s p 1 i) ∧
    (∀ i < V.values s, V.v s i = if r.v.len.val = 0 then 0
      else if r.less.val = 0 then m.val ys ((wv r.v).get m.lists i) else -m.val ys ((wv r.v).get m.lists i)) ∧
    OkP o ∧ ∀ i, V.out s i = (wordsP o).getD i 0

def plainAt (t : MoulinMajority.Task G) (v : Dealt) (j : ℕ) : Fp := let e := (count t false).1 - rest t false
  if j < e then v false (rest t false + j) else v false (j - e)
def keptAt (t : MoulinMajority.Task G) (v : Dealt) (j : ℕ) : Fp := let e := (count t true).1 - rest t true
  if j < e then v true (rest t true + j) else v true (j - e)
def givenCount (t : MoulinMajority.Task G) (b : Bool) : ℕ := place t b 11 - (count t b).1

structure ReadyCheck (c : packed.program.Packed) (t : MoulinMajority.Task G) (v : Dealt) (vq : ℕ → Fq)
    (l : List SlotRelation) (l' : List OpenedRelation) (seat keeps : Bool) : Prop where
  layout : LayoutIs c.layout t
  indexed : keeps = true → seat = true
  served : c.closed = false ∧ c.next.val = c.named.val.length ∧ c.in_transit.val = [] ∧ c.ties.val = 242 * attemptGroups t ∧
    c.zeros.val + Packed.width t * (mixing t + tied t) = c.layout.covers.val
  wide : ∃ m, Prog.Is c.wide m ∧ m.follows = !seat ∧ m.values.length = m.count ∧ m.dealt true = 0 ∧
    m.dealt false = (count t false).1 ∧ m.taken false = start t 11 ∧ m.taken true = 0 ∧
    (∀ j < (count t false).1, m.wait j = false) ∧
    (seat = true → ∃ y V, ViewOf c V m (m.path y) ∧ (Reads V t v l keeps ∧ ∀ sh < V.shows, V.kind sh = .square → 0 < V.pairs sh) ∧
      ∀ j < (count t false).1, m.val (m.path y) j = plainAt t v j)
  summed : ∃ m, Prog.Is c.summed m ∧ m.follows = !keeps ∧ m.values.length = m.count ∧ m.dealt false = 0 ∧
    m.dealt true = (count t true).1 ∧ m.taken false = 0 ∧ m.taken true = 2816 + 256 * t.attempts ∧
    (∀ j < (count t true).1, m.wait j = false) ∧
    (keeps = true → ∃ y, m.seen (m.path y) = l'.map (fun x => ((x.1.1.map fun p => (MoulinMajority.read v p.1, MoulinMajority.read v p.2), MoulinMajority.read v x.1.2), x.2)) ∧
      ∀ j < (count t true).1, m.val (m.path y) j = keptAt t v j)
  given : OkP c.given ∧ wordsP c.given = if seat then (List.range (givenCount t false)).map
    (fun j => v false ((count t false).1 + j)) else []
  givenKept : OkP c.given_kept ∧ wordsP c.given_kept = if keeps then (List.range (givenCount t true)).map
    (fun j => v true ((count t true).1 + j)) else []
  keptQ : OkQ c.kept_q ∧ wordsQ c.kept_q = if keeps then (List.range (count t true).2).map vq else []
  kept : c.kept.val = []
  short : l.length ≤ 2 ^ 24
end Refine.MoulinMajorityFull.Packed
