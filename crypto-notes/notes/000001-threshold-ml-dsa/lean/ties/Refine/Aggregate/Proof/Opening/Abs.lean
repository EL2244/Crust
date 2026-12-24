import Refine.Aggregate.Proof.Field.Cmp
import Refine.Aggregate.Proof.Field.Points
import Refine.Aggregate.Proof.Field.Two
import Refine.Aggregate.Proof.Opening.MathFold
import Refine.Aggregate.Proof.Opening.Pins
open Aggregate.Reader aggregate_verify.outer.opening aggregate_verify.outer.params

namespace Refine.Aggregate.Opening
open Aeneas Aeneas.Std Result Aeneas.Std.WP Aggregate.Iop Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading aggregate_verify
open Refine.Aggregate.Math.Opening Refine.Aggregate.Math.Rows
open Aggregate.Iop.Fields (K E2 E4)

abbrev S2 := subfield.S2
abbrev Vec := alloc.vec.Vec

noncomputable abbrev l2 (l : List S2) : List E2 := l.map toE2
noncomputable abbrev lk (l : List U64) : List K := l.map toK
abbrev ln (l : List U64) : List ℕ := l.map fun x => x.val

noncomputable def pairs5 (a : Array (Array S2 2#usize) 5#usize) : Fin 5 → E2 × E2 :=
  fun s => (toE2 a.val[s.val]!.val[0]!, toE2 a.val[s.val]!.val[1]!)

noncomputable def elems (w : List Word) : List E2 :=
  (List.range (w.length / 2)).map fun j => e2 (w.getD (2 * j) 0, w.getD (2 * j + 1) 0)

noncomputable def absSamples (l : List (S2 × Vec S2)) : List (E2 × List E2) := l.map fun e => (toE2 e.1, l2 e.2.val)
noncomputable def absQueries (l : List (S2 × Vec U64)) : List (E2 × List K) := l.map fun e => (toE2 e.1, lk e.2.val)
noncomputable def absBatch (b : Batched) : Batch K E2 :=
  ⟨b.n.val, absSamples b.samples.val, absQueries b.queries.val⟩

def FoldRel (k : ℕ) (f : Fold) (cf : List (E2 × E2)) : Prop :=
  f.r.val.length = k ∧ f.beta.val.length = k ∧ cf = Math.Opening.pairsOf (l2 f.r.val) (l2 f.beta.val)

structure StRel (s : State) (st : St E2 5) : Prop where
  claim : toE2 s.claim = st.claim
  ro : st.ro = (l2 s.drawn.val).reverse
  mer : st.mer = s.merged.val.map fun m => (toE2 m.g, toE2 m.z, toE2 m.y)
  pt : pairs5 s.ahead = st.pt
  hv : pairs5 s.sent = st.hv
  old : pairs5 s.served.points = st.old
  V : ∀ i : Fin 5, toE2 s.served.values.val[i.val]! = st.V i

def OutRel (mu : ℕ) (b : Vec Batched) (out : List (ℕ × E2 × E2)) : Prop := Weighs mu (b.val.map absBatch) out

structure OpenedRel (mu n : ℕ) (o : Opened) (G : ℕ → E2) (st : St E2 5) : Prop where
  point : l2 o.point.val = st.ro
  len : o.point.val.length = mu
  claim : toE2 o.claim = st.claim
  out : OutRel mu o.batched st.out
  table : pt (l2 o.table.val) = G
  n : o.n.val = n

def Passes (w : E2) (n : ℕ) (G : ℕ → E2) (st : St E2 5) : Prop :=
  (w + (st.out.map fun e => e.2.1 * ∏ b ∈ Finset.range e.1,
      (1 + st.ro.getD b 0 + st.ro.getD b 0 * sb e.2.2 b)).sum) *
    ∑ j ∈ Finset.range (2 ^ n), eqv n (fun b => st.ro.getD b 0) j * G j = st.claim

structure LvFits (cols i before : ℕ) (l : Level) (lv : Lv) : Prop where
  k : l.k.val = lv.k
  n : l.n.val = before - lv.k
  depth : l.depth.val = before - lv.k + lv.rate
  words : l.words.val = if i = 0 then cols else 2 * 2 ^ lv.k
  gq : l.gq.val = lv.gq
  t : l.t.val = lv.t
  range : LvRange cols i before lv

def LevelsFit (cols : ℕ) : ℕ → ℕ → List Level → List Lv → Prop
  | _, _, [], [] => True
  | i, before, l :: ls, lv :: lvs => LvFits cols i before l lv ∧ LevelsFit cols (i + 1) (before - lv.k) ls lvs
  | _, _, _, _ => False

end Refine.Aggregate.Opening
