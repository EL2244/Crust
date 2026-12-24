import Mathlib

namespace Rime.Lemmas.Sampler

def theta (m : ℕ) : ℕ :=
  match m with
  | 4 => 26000000 | 5 => 750000 | 6 => 75000 | 7 => 15500 | 8 => 5200 | 9 => 1950
  | 10 => 920 | 11 => 600 | 12 => 360 | 13 => 260 | _ => 0

def tanList : List ℕ :=
  [1, 2, 16, 272, 7936, 353792, 22368256, 1903757312, 209865342976, 29088885112832]

def tanN (r : ℕ) : ℕ := tanList.getD (r - 1) 0

def ladderJ (num den : ℕ) : ℕ :=
  ((List.range 64).find? fun j => decide (num ≤ 496 * 4 ^ j * den)).getD 64

def levelBits (num den l : ℕ) : ℕ :=
  ((List.range' 4 11).find? fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)).getD 14

def ladder (num den : ℕ) : List ℕ :=
  match (List.range (ladderJ num den)).map (levelBits num den) with
  | [] => []
  | m0 :: rest => (m0 + m0 % 2) :: rest

def one : ℤ := 2 ^ 256

def mulF (a b : ℤ) : ℤ := Int.fdiv (a * b) (2 ^ 256)

def Asum (m : List ℕ) (r : ℕ) : ℤ :=
  ((List.range m.length).map fun l => (m.getD l 0 : ℤ) * 4 ^ (r * l)).sum

def wInv (num den : ℕ) (m : List ℕ) : ℤ :=
  Int.fdiv (one * den * 4 ^ (m.length + 1)) (4 * num - den * Asum m 1)

def cCoef (m : List ℕ) (r : ℕ) : ℤ :=
  Int.fdiv (one * tanN r * Asum m r) (((2 * r).factorial : ℤ) * 4 ^ (r * (m.length + 1)))

def dList (m : List ℕ) : List ℤ :=
  (List.range' 2 9).foldl (fun (d : List ℤ) (n : ℕ) =>
    d ++ [Int.fdiv (((List.range' 2 (n - 1)).map fun (r : ℕ) =>
      (r : ℤ) * mulF (cCoef m r) (d.getD (n - r) 0)).sum) (n : ℤ)]) [one, 0]

def qExp (w : ℤ) : ℤ :=
  ((List.range' 1 80).foldl (fun (qt : ℤ × ℤ) (i : ℕ) =>
    let t := Int.fdiv (-(mulF qt.2 w)) (2 * (i : ℤ))
    (qt.1 + t, t)) (one, one)).1

def sHerm (w : ℤ) (d : List ℤ) (g : ℕ) : ℤ :=
  ((List.range' 1 19).foldl (fun (st : ℤ × ℤ × ℤ) (n : ℕ) =>
    let h2 := mulF ((g : ℤ) * st.2.1 - (n : ℤ) * st.1) w
    (st.2.1, h2, if n % 2 = 1 then st.2.2 + (-1) ^ ((n + 1) / 2) * mulF (d.getD ((n + 1) / 2) 0) h2
      else st.2.2)) (one, (g : ℤ) * w, one)).2.2

def inCut (num den j g : ℕ) : Bool := decide (g ^ 2 * 4 ^ j * den ≤ 144 * num)

def pList (num den : ℕ) (m : List ℕ) : List ℤ :=
  let j := m.length
  let w := wInv num den m
  let d := dList m
  let q := qExp w
  let b := mulF q q
  ((List.range 256).foldl (fun (st : ℤ × ℤ × Bool × List ℤ) g =>
    if st.2.2.1 || !inCut num den j g then (st.1, st.2.1, true, 0 :: st.2.2.2)
    else (mulF st.1 st.2.1, mulF st.2.1 b, false,
      (mulF st.1 (sHerm w d g) * (if g = 0 then 1 else 2)) :: st.2.2.2)) (one, q, false, [])).2.2.2.reverse

def weightsOf (num den : ℕ) (m : List ℕ) : List ℤ :=
  let p := pList num den m
  let tl := (p.drop 1).map fun x => Int.fdiv (x * 2 ^ 104) p.sum
  (2 ^ 104 - tl.sum) :: tl

def weights (num den : ℕ) : List ℤ := weightsOf num den (ladder num den)

def C96 : ℤ := 2 ^ 96

structure TState where
  n : List ℤ
  thr : List ℤ
  al : List ℕ
  small : List ℕ
  large : List ℕ

/-- Each pass settles one place, so the two lists together get shorter. -/
def tableLoop : TState → Option TState
  | ⟨n, thr, al, [], large⟩ => some ⟨n, thr, al, [], large⟩
  | ⟨_, _, _, _ :: _, []⟩ => none
  | ⟨n, thr, al, s :: small, k :: large⟩ =>
    let ns := n.getD s 0
    let nk := n.getD k 0 - (C96 - ns)
    if nk < C96 then
      tableLoop ⟨n.set k nk, thr.set s ns, al.set s k, k :: small, large⟩
    else
      tableLoop ⟨n.set k nk, thr.set s ns, al.set s k, small, k :: large⟩
termination_by st => st.small.length + st.large.length
decreasing_by all_goals simp only [List.length_cons]; omega

def initState (n : List ℤ) : TState :=
  ⟨n, List.replicate 256 0, List.range 256,
    ((List.range 256).filter fun i => decide (n.getD i 0 < C96)).reverse,
    ((List.range 256).filter fun i => !decide (n.getD i 0 < C96)).reverse⟩

def tableOf (n : List ℤ) : Option (List ℤ × List ℕ) :=
  (tableLoop (initState n)).map fun st => (st.thr, st.al)

structure Blk where
  m : List ℕ
  thr : List ℤ
  al : List ℕ

def blk (num den : ℕ) : Blk :=
  let t := (tableOf (weights num den)).getD (List.replicate 256 0, List.range 256)
  ⟨ladder num den, t.1, t.2⟩

def bitsNat (X : ℕ → Bool) (pos : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range k).map fun t => if X (pos t) then 2 ^ t else 0).sum

def half (m : List ℕ) : ℤ :=
  Int.fdiv (((List.range m.length).map fun l => (m.getD l 0 : ℤ) * 2 ^ l).sum) 2

def ladSum (m : List ℕ) (bit : ℕ → Bool) : ℤ :=
  ((List.range m.length).map fun l =>
    (2 : ℤ) ^ l * ((List.range (m.getD l 0)).map fun i =>
      if bit ((m.take l).sum + i) then (1 : ℤ) else 0).sum).sum

def idxOf (X : ℕ → Bool) (g : ℕ) : ℕ := bitsNat X (fun t => 44 * t + g) 8
def hiOf (X : ℕ → Bool) (g : ℕ) : ℕ := bitsNat X (fun t => 396 + 44 * t + g) 36
def loOf (X : ℕ → Bool) (g : ℕ) : ℕ :=
  ((List.range 60).map fun t =>
    if xor (xor (X (1980 + t)) (X (2040 + g + t))) (X (2143 + 2 * g + t)) then 2 ^ t else 0).sum

def ladBit (X : ℕ → Bool) (M1 g : ℕ) (r : ℕ) : Bool :=
  if g < 20 then X (2289 + 20 * r + g) else X (2289 + 20 * M1 + 24 * r + g - 20)

def magOf (B : Blk) (idx hi lo : ℕ) : ℕ :=
  if ((hi * 2 ^ 60 + lo : ℕ) : ℤ) < B.thr.getD idx 0 then idx else B.al.getD idx 0

def value (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) : ℤ × Bool :=
  let B := if g < 20 then b1 else b2
  let idx := idxOf X g
  let hi := hiOf X g
  (2 ^ B.m.length * (magOf B idx hi (loOf X g) : ℤ) * (1 - 2 * (if X (352 + g) then 1 else 0))
      + ladSum B.m (ladBit X b1.m.sum g) - half B.m,
   decide ((hi : ℤ) = Int.fdiv (B.thr.getD idx 0) (2 ^ 60)))

def ties (X : ℕ → Bool) (b1 b2 : Blk) : ℕ :=
  ((List.range 44).filter fun g => (value X b1 b2 g).2).length

def sampleVec (X : ℕ → ℕ → Bool) (b1 b2 : Blk) : List ℤ × Bool :=
  ((List.range 2816).map fun k => (value (X (k % 256 % 64)) b1 b2 (4 * (k / 256) + k % 256 / 64)).1,
   (List.range 64).any fun i => decide (4 ≤ ties (X i) b1 b2))

def bound (num den : ℕ) : ℤ :=
  let m := ladder num den
  2 ^ m.length * ((min 255 (Nat.sqrt (144 * num / (4 ^ m.length * den))) : ℕ) : ℤ) + half m

end Rime.Lemmas.Sampler
