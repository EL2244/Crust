import NistP.Small.Extra.Stage
/-! # The tree of a group, computed in steps -/
namespace NistP.Small.Extra
open NistP.SmallBase NistP.SmallBase.Trace Expect Expect.Batch

abbrev Datum := Option DT × Option (Option Poly)
def stageSig (A : Atoms) (sp : List (List ℕ)) : Sig (Option Poly) Datum :=
  let S := lift (cap A.sig)
  with' S (sp.zipIdx.map fun e => (4000 + e.2, f S "table" (e.1.map S.num)))

def Folds {σ : Type} (g : σ → ℕ → σ) (a : σ) (n : ℕ) (b : σ) : Prop := (List.range n).foldl g a = b
theorem Folds.zero {σ : Type} {g : σ → ℕ → σ} {a} : Folds g a 0 a := rfl
theorem Folds.next {σ : Type} {g : σ → ℕ → σ} {a n b c} (h : Folds g a n b) (e : g b n = c) : Folds g a (n + 1) c := by
  rw [Folds, List.range_succ, List.foldl_append, h]; exact e

variable {α δ : Type} (S : Sig α δ) (K : Consts) (c : Case)

def begun : Made δ := let t := call S K 2 []; (needs t, kept S (vals t) 3, kept S (vals t) 4, [])
def headed (s : Made δ) (b : ℕ) : List δ × Made δ :=
  let t := call S K 3 [(13, S.num K.b), (30, s.2.1), (31, s.2.2.1)] fun j => S.inp (c.tooth (7 * Batch.side K * b + j / 2) + j % 2)
  (vals t, s.1 ++ needs t, kept S (vals t) 1, kept S (vals t) 2, s.2.2.2)
def lowOf (i : ℕ) : ℕ := K.size - strip K / 8 * (i + 1)
def firstRow (l : List (RTree δ)) (ts : List (δ × δ)) (met : δ) (i : ℕ) : Added δ := let p := picked S K c l ts (lowOf K i) 0; (p.1, met, p.2)
def appended (a : List δ) (u : Added δ) : Added δ :=
  let t := call S K 9 ((List.range 4).map fun j => (20 + j, nth S a j)) (p := nth S u.2.2)
  (needs t, u.2.1, (List.range 4).map fun j => kept S (vals t) (1 + j))
def summed (met : δ) : Added δ := let o := vals (call S K 2 []); ([], met, [S.inp 30, S.inp 31, kept S o 5, kept S o 6])
def ended (x y : ℕ) (h : Needs δ × List δ) (m : Made δ) (s : Added δ) : RTree δ :=
  let z := call S K 10 [(30, m.2.1), (31, s.2.1)]
  let e := equal (with' S ((10, S.num x) :: (11, S.num y) :: (List.range 4).map fun j => (20 + j, nth S s.2.2 j)))
  sorted S K c (.fork (h.1 ++ (stowed S K c h.2).flatMap needs ++ m.1 ++ s.1 ++ needs z) (isZero S (nth S (vals z) 1))
    (.fork [] (isZero S (nth S (vals z) 2)) (status S 2) (.fork (needs e) (isZero S (nth S (vals e) 2)) (status S 2) (.fork [] (isZero S (nth S (vals e) 1)) (status S 0) (status S 1))))
    (status S 1)) 0 c.count

variable {S K c}
theorem tables_step {s b hs o n r} (h : headed S K c s b = (hs, o)) (k : (64 * min (Batch.side K) (c.all - Batch.side K * b) + strip K - 1) / strip K = n) (e : Folds (makeStrip S K hs) o n r) : makeTables S K c s b = r := by
  cases h; cases k; exact e
theorem row_step {l ts low r} {N : Needs δ} {s u : Added δ} (e : addRow S K c l ts low ([], s.2) r = u) : addRow S K c l ts low (N, s.2) r = (N ++ u.1, u.2) := by
  cases e; simp only [addRow, List.append_assoc, List.nil_append]
theorem strip_step {l ts i n} {N M : Needs δ} {s p u v : Added δ} (first : firstRow S K c l ts s.2.1 i = p) (k : (if lowOf K i < strip K / 4 then c.all else c.rows) - 1 = n)
    (e : Folds (addRow S K c l ts (lowOf K i)) (N ++ p.1, p.2) n (M, u.2)) (j : appended S K s.2.2 u = v) : addStrip S K c l ts (N, s.2) i = (M ++ v.1, v.2) := by
  cases first; cases k; cases j
  exact congrArg (fun u : Added δ => (u.1 ++ (appended S K s.2.2 u).1, (appended S K s.2.2 u).2)) e
theorem group_steps {x y h m₀ m ts s₀ s b n} (eh : Expect.Batch.halves S K c = h) (e₀ : begun S K = m₀) (kb : (c.all + Batch.side K - 1) / Batch.side K = b) (em : Folds (makeTables S K c) m₀ b m) (et : Expect.Batch.halved S c m.2.2.2 = ts)
    (f₀ : summed S K m.2.2.1 = s₀) (kn : 8 * K.size / strip K = n) (es : Folds (addStrip S K c (stowed S K c h.2) ts) (s₀.1, s₀.2) n s) : Expect.Batch.group S K c x y = ended S K c x y h m s := by
  cases eh; cases e₀; cases kb; cases em; cases et; cases f₀; cases kn; cases es; rfl
theorem bt_steps {A K c sp x y t late} (e : Expect.Batch.group (stageSig A sp) K c x y = t) (h : BT.of A.look t = late) : (stageTrees K c sp x y).bt A false = late := by
  cases e; exact h

end NistP.Small.Extra
