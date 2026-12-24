import Mathlib

open Finset

namespace Rime.Lemmas.Hybrids.C

def ONE : ℤ := 2 ^ 30
def LIMIT : ℤ := 2 ^ 27
def shr (x : ℤ) (k : ℕ) : ℤ := x / 2 ^ k

def psiZ (u : ℤ) : ℤ :=
  let x := shr (u * u) 30 + 1
  (List.range 24).foldl (fun p i =>
    let j : ℤ := 24 - i
    ONE + shr ((shr (x * p) 30 + 1) * ((2 : ℤ) ^ 40 / ((2 * j + 1) * (2 * j + 2)) + 1)) 40 + 1) (2 * ONE)

def ext (a : Array ℤ) (i : ℕ) : ℤ :=
  if 1 ≤ i % 512 ∧ i % 512 ≤ 127 then a.getD (i % 512) 0
  else if 129 ≤ i % 512 ∧ i % 512 ≤ 255 then -a.getD (256 - i % 512) 0
  else if 257 ≤ i % 512 ∧ i % 512 ≤ 383 then -a.getD (i % 512 - 256) 0
  else if 385 ≤ i % 512 ∧ i % 512 ≤ 511 then a.getD (512 - i % 512) 0
  else 0
def square (a : Array ℤ) (j : ℕ) : ℤ := ∑ i ∈ range 256, ext a i * ext a (i + j)
def clampL (x : ℤ) : ℤ := max (-LIMIT) (min x LIMIT)
def posZ (x : ℤ) : ℤ := max x 0

def stepZ (cut : ℕ → ℤ) (k : ℕ) (a : Array ℤ) : Array ℤ × ℤ × Bool :=
  let inRange := (List.range 127).all fun i => decide (|a.getD (i + 1) 0| ≤ LIMIT)
  let e : Array ℤ := Array.ofFn (n := 128) fun j => if j.1 = 0 then 0 else clampL (a.getD j 0)
  let energy := square e 0
  let ct := shr (2 * (Int.toNat energy / 255).sqrt * cut (k - 2)) 8
  let u := (k - 1 : ℤ) * ct + 2 * ∑ j ∈ (univ : Finset (Fin 128)).erase 0, posZ (2 * |e.getD j 0| - ct)
  let scale := shr (2 * psiZ (min u (8 * ONE)) * ((2 : ℤ) ^ 40 / (256 - k + 1) + 1)) 40 + 1
  (Array.ofFn (n := 128) fun j => if j.1 = 0 then 0 else e.getD j 0 + shr (scale * square e j.1) 60,
    (k - 1 : ℤ) * (shr (scale * energy) 60 + 1), inRange && decide (u ≤ 8 * ONE))

def logMgf (cut : ℕ → ℤ) (a : Array ℤ) : ℤ × Bool :=
  let r := (List.range 48).foldl (fun (s : Array ℤ × ℤ × Bool) i =>
    let o := stepZ cut (49 - i) s.1
    (o.1, s.2.1 + o.2.1, s.2.2 && o.2.2)) (a, 0, true)
  (r.2.1, r.2.2)

structure CheckP where
  cap : ℤ
  invNominal : ℤ
  lines : List (ℤ × ℤ)
  energy : ℤ
  cut : ℕ → ℤ

def passes (p : CheckP) (g : Array ℤ) (frac : ℕ) : Bool :=
  let unit : Array ℤ := Array.ofFn (n := 128) fun j => shr (g.getD j 0 * p.invNominal) (frac - 8)
  let mean := shr (49 * unit.getD 0 0) 10 + 1
  let room := p.cap - mean
  let off := ∑ j ∈ (univ : Finset (Fin 128)).erase 0, unit.getD j 0 ^ 2
  (p.lines.any fun l =>
    let r := logMgf p.cut (Array.ofFn (n := 128) fun j => shr (l.1 * unit.getD j 0) 10)
    r.2 && decide (l.2 + l.1 * mean + r.1 ≤ 0))
  && decide (0 ≤ room) && decide (shr (2 * p.energy * off) 20 < room * room)

end Rime.Lemmas.Hybrids.C
