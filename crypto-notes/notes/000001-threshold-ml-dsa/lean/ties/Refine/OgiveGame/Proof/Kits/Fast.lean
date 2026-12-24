import Refine.OgiveGame.Proof.Kits.Forms
import Refine.Ogive.Proof.Circuit.Counts
/-! # A copy of the text's program that keeps layers and forms -/
namespace Refine.Ogive.Play.Kit
open Circ.Fast (force)

/-- The count of steps, the layer and the form of each step, the counts of random wires and gates, the gates with their layers (the last one first), and the outputs. -/
structure Tally where (size : ℕ) (layer form : ℕ → ℕ) (rands gates : ℕ) (dots : List (List (ℕ × ℕ) × ℕ)) (masks verdicts : List ℕ)
abbrev Fast := StateM Tally
namespace Fast
def put (l u r g : ℕ) (d : ℕ → List (List (ℕ × ℕ) × ℕ)) : Fast ℕ := fun t => force t.size fun n => force l fun l => force u fun u =>
  force (t.rands + r) fun r => force (t.gates + g) fun g =>
    (n, ⟨n + 1, fun i => if i = n then l else t.layer i, fun i => if i = n then u else t.form i, r, g, d l ++ t.dots, t.masks, t.verdicts⟩)
def one : Fast ℕ := put 0 1 0 0 fun _ => []
def sole (x h : ℕ) : Fast ℕ := fun t => put 0 (part h (t.form x)) 0 0 (fun _ => []) t
def rand : Fast ℕ := fun t => put 0 (spread (1 + t.rands)) 1 0 (fun _ => []) t
def sum (x : List ℕ) : Fast ℕ := fun t => put ((x.map t.layer).foldl max 0) ((x.map t.form).foldl (· ^^^ ·) 0) 0 0 (fun _ => []) t
def dot (x : List (ℕ × ℕ)) : Fast ℕ := fun t =>
  put (((x.flatMap fun y => [y.1, y.2]).map t.layer).foldl max 0 + 1) (spread (256 + t.gates)) 0 1 (fun l => [(x, l)]) t
def masks (r : List ℕ) : Fast PUnit := modify fun t => { t with masks := r }
def verdict (b : ℕ) : Fast PUnit := modify fun t => { t with verdicts := t.verdicts ++ [b] }
def each {α : Type} (a b : ℕ) (f : ℕ → Fast α) : Fast (List α) :=
  (List.range' a (b - a)).foldlM (fun l j => do pure (l ++ [← f j])) []
def prefixes (n : ℕ) : Fast (List ℕ) := do
  (List.range' 1 (n - 1)).foldlM (fun p j => do let r ← rand; pure (p ++ [← dot [(p[j]!, r)]])) [0, ← rand]
def mono (x : List ℕ) : Fast (List ℕ) := (List.range' 1 (2 ^ x.length - 1)).foldlM (fun m s => do
  let u := (((Make.setBits s).take ((Make.setBits s).length / 2)).map (2 ^ ·)).sum
  pure (m ++ [← if u = 0 then pure x[(Make.setBits s).head!]! else dot [(m[u]!, m[s - u]!)]])) [0]
def table (m : List ℕ) (f : ℕ → Bool) : Fast ℕ := sum (((List.range m.length).filter (Make.anf f m.length.log2)).map (m[·]!))
def add (x y : List ℕ) (out : Bool) : Fast (List ℕ × ℕ) := do
  let s ← sum [x[0]!, y[0]!]
  (List.range' 1 (x.length - 1)).foldlM (fun (s, c) j => do
    let s := s ++ [← sum [x[j]!, y[j]!, c]]
    if j < x.length - 1 ∨ out then pure (s, ← sum [← dot [(← sum [x[j]!, c], ← sum [y[j]!, c])], c]) else pure (s, c))
    ([s], ← dot [(x[0]!, y[0]!)])
def block (m thr : List ℕ) (k : ℕ) : Fast (ℕ × ℕ) := do
  let p ← prefixes 8
  let terms ← each 0 8 fun j => do pure (← sum [p[j]!, p[j + 1]!], ← table m fun i => thr[i]!.testBit (79 - 8 * k - j))
  pure (← dot terms, p[8]!)
def keep (m thr : List ℕ) : Fast ℕ := do
  let blocks ← each 0 10 (block m thr)
  let t ← (List.range' 1 8).foldlM (fun t k => do
    pure (t ++ [(← dot [(t[k - 1]!.1, blocks[k]!.2)], blocks[k + 1]!.1)])) [(blocks[0]!.2, blocks[1]!.1)]
  sum [blocks[0]!.1, ← dot t]
def low (g : ℕ) : Fast (List ℕ) := do
  let idx ← each 0 g fun _ => rand
  let m ← mono idx
  let keep ← keep m (aliasTable g).1
  each 0 g fun b => do
    let al ← table m fun i => (aliasTable g).2[i]!.testBit b
    sum [al, ← dot [(keep, ← sum [idx[b]!, al])]]
def number (g nb a : ℕ) : Fast (List ℕ) := do
  let low ← low g
  let nc := 2 ^ (nb - g) - a
  let p ← prefixes nc
  let e ← each 0 g fun b => do sum [low[b]!, p[nc]!, ← dot [(low[b]!, p[nc]!)]]
  let hot := (← each 0 (nc - 1) fun j => sum [p[j]!, p[j + 1]!]) ++ [p[nc - 1]!]
  pure (e ++ (← each 0 (nb - g) fun b => sum (((List.range nc).filter fun j => (j + a).testBit b).map (hot[·]!))))
def masked (nb : ℕ) : Fast (List ℕ) := do
  let r ← each 0 nb fun _ => rand
  masks r
  let cy ← each 0 (nb - 1) fun j => do
    let x ← sole r[j]! 0; let y ← sole r[j]! 1; let z ← sole r[j]! 2
    sum [← dot [(← sum [x, z], ← sum [y, z])], z]
  pure (r[0]! :: (← add (r.drop 1) cy false).1)
def tables (m : List ℕ) (f : ℕ → ℕ → Bool) : Fast (List ℕ) := each 0 m.length fun t => table m (f t)
def kit (g nb a : ℕ) : Fast Unit := do
  let _ ← one
  let e ← number g nb a
  let src ← masked nb
  let (dst, wrap) ← add src e true
  let h := nb - nb / 2
  let fh ← mono (src.drop h); let fl ← mono (src.take h); let th ← mono (dst.drop h); let tl ← mono (dst.take h)
  let fb ← tables fh fun u x => x < u; let tb ← tables th fun u x => x < u
  let fe ← tables fh fun u x => x = u; let te ← tables th fun u x => x = u
  let fw ← tables fl fun w x => x ≤ w; let tw ← tables tl fun w x => x < w
  let _ ← each 0 (2 ^ nb) fun v => do
    let u := v / 2 ^ h; let w := v % 2 ^ h
    let b ← sum [fb[u]!, tb[u]!, wrap, ← dot [(fe[u]!, fw[w]!), (te[u]!, tw[w]!)]]
    verdict b
end Fast
end Refine.Ogive.Play.Kit
