import Moulin.Proof.Renyi.HTabMDefs

namespace Moulin.Proof.Nonce.Htab
open Moulin.Proof.Renyi.H.Htab (cdiv mulU pwU)
open Moulin.Proof.Renyi.Tab (low)

def T : ℕ := 33843

def V4t : ℕ := 167767695

def rowsAbs : List (List ℕ) :=
  [[3619, 315, 3996, 16632, 12137, 2316, 488, 2319, 309, 406, 1354, 8323, 446, 3430],
   [3721, 430, 4095, 13506, 9648, 1439, 81, 2561, 437, 1124, 503, 6326, 281, 1990],
   [3823, 1175, 4194, 10380, 7159, 562, 650, 2803, 1183, 1842, 348, 4329, 1008, 550],
   [3925, 1920, 4293, 7254, 4670, 315, 1219, 3045, 1929, 2560, 1199, 2332, 1735, 890],
   [4027, 2665, 4392, 4128, 2181, 1192, 1788, 3287, 2675, 3278, 2050, 335, 2462, 2330],
   [4129, 3410, 4491, 1002, 308, 2069, 2357, 3529, 3421, 3996, 2901, 1662, 3189, 3770],
   [4231, 4155, 4590, 2124, 2797, 2946, 2926, 3771, 4167, 4714, 3752, 3659, 3916, 5210],
   [4333, 4900, 4689, 5250, 5286, 3823, 3495, 4013, 4913, 5432, 4603, 5656, 4643, 6650]]

def wts : List ℕ := [1, 7, 21, 35, 35, 21, 7, 1]

def rowGen (w : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: rs => let x := rowGen w rs; x + (x <<< (w * r))

def pmfP (w : ℕ) : ℕ :=
  ((List.range 8).map fun c =>
    (wts.getD c 0 * rowGen w (rowsAbs.getD c [])) <<< (w * (T - (rowsAbs.getD c []).sum / 2))).sum

def rep (w x : ℕ) : ℕ → ℕ
  | 0 => x
  | k + 1 => let y := rep w x k; y + (y <<< (w * 2 ^ k))

def msk (W K j : ℕ) : ℕ :=
  rep (W * 2 ^ (j + 1)) (((1 <<< (W * 2 ^ j)) - 1) <<< (W * 2 ^ j)) (K - j - 1)

def vmul (P lo c x : ℕ) : ℕ := let y := x * c + lo; (y - (y &&& lo)) >>> P

def cmul (P lo m c x : ℕ) : ℕ := let z := x &&& m; (x - z) + vmul P lo c z

def geo (W P K lo : ℕ) (g : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | j + 1 => cmul P lo (msk W K j) (g j) (geo W P K lo g x j)

def dbl (W P K : ℕ) (g : ℕ → ℕ) (c k m x : ℕ) : ℕ :=
  let lo := rep W (2 ^ P - 1) m
  x + (vmul P lo c (geo W P K lo (fun j => g (k + 1 + j)) (low x (W * 2 ^ m)) m) <<< (W * 2 ^ k))

def qv (W P K : ℕ) (g kc : ℕ → ℕ) (x0 : ℕ) : ℕ → ℕ
  | 0 => x0
  | i + 1 => dbl W P K g (kc i) i i (qv W P K g kc x0 i)

def bmul (P c b : ℕ) : ℕ := b + (cdiv P (b * c) - b)

def geoB (P : ℕ) (g : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => b
  | j + 1 => bmul P (g j) (geoB P g b j)

def dblB (P : ℕ) (g : ℕ → ℕ) (c k m b : ℕ) : ℕ := max b (bmul P c (geoB P (fun j => g (k + 1 + j)) b m))

def qB (P : ℕ) (g kc : ℕ → ℕ) (x0 : ℕ) : ℕ → ℕ
  | 0 => x0
  | i + 1 => dblB P g (kc i) i i (qB P g kc x0 i)

def sqs (Q b : ℕ) : ℕ → ℕ
  | 0 => b
  | n + 1 => let h := sqs Q b n; mulU Q h h

def pmul (W ones n e : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => pmul W ones n e b + ((e &&& (((n >>> b) &&& ones) * (2 ^ W - 1))) <<< b)

def gE (Q P r0 n : ℕ) : ℕ := cdiv (Q - P) (sqs Q r0 n)

def kE (Q P r1 i : ℕ) : ℕ := cdiv (Q - P) (pwU Q 40 r1 (2 ^ i * (2 * T - 2 ^ i)))

def eE0 (Q P r0 : ℕ) : ℕ := cdiv (Q - P) (pwU Q 40 r0 (T * T))

def vecE (W P Q r0 r1 : ℕ) : ℕ :=
  dbl W P 15 (gE Q P r0) (kE Q P r1 16) 16 12 (qv W P 15 (gE Q P r0) (kE Q P r1) (eE0 Q P r0) 16)

def bndE (P Q r0 r1 : ℕ) : ℕ :=
  dblB P (gE Q P r0) (kE Q P r1 16) 16 12 (qB P (gE Q P r0) (kE Q P r1) (eE0 Q P r0) 16)

def gG (Q P s0 n : ℕ) : ℕ := cdiv (Q - P) (sqs Q s0 n)

def kG (Q P s0 i : ℕ) : ℕ := gG Q P s0 (2 * i)

def vecG (W P Q k m s0 : ℕ) : ℕ :=
  dbl W P 15 (gG Q P s0) (kG Q P s0 k) k m (qv W P 15 (gG Q P s0) (kG Q P s0) (2 ^ P) k)

def bndG (P Q k m s0 : ℕ) : ℕ :=
  dblB P (gG Q P s0) (kG Q P s0 k) k m (qB P (gG Q P s0) (kG Q P s0) (2 ^ P) k)

def vecA (W P Q r0 r1 : ℕ) : ℕ := pmul W (rep W 1 17) (pmfP W) (vecE W P Q r0 r1) 22

def gD (Q P k m s0 : ℕ) : ℕ := cdiv (Q - P) (pwU Q 40 s0 ((2 ^ k + 2 ^ m) * (2 ^ k + 2 ^ m)))

def chkV (W P Q k m r0 r1 s0 cnum cexp mm e : ℕ) : Bool :=
  let A := vecA W P Q r0 r1
  let SA := A % (2 ^ W - 1)
  let S := ((A * A * (vecG W P Q k m s0 - 2 ^ (P - 1))) >>> (W * (2 * T))) % 2 ^ W
  Nat.blt (bndE P Q r0 r1) (2 ^ (W - P)) && Nat.blt (bndG P Q k m s0) (2 ^ (W - P)) &&
    Nat.blt (SA * SA * bndG P Q k m s0) (2 ^ W) &&
    Nat.ble (cnum * (S + gD Q P k m s0 * (SA * SA)) * 2 ^ e) ((2 ^ e + mm) * 2 ^ (cexp + 41 + 3 * P))

end Moulin.Proof.Nonce.Htab
