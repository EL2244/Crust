import Moulin.Proof.Renyi.HTabDefs

namespace Moulin.Proof.Renyi.H.Htab
open Moulin.Proof.Renyi.Tab (low mapD packT)

def T : ℕ := 10757

def absSum (r : List ℤ) : ℕ := (r.map Int.natAbs).sum

def rowGen (w : ℕ) (r : List ℤ) : ℕ := (r.map fun a => 1 + 2 ^ (w * (2 * a.natAbs))).prod

def mwL : List ℕ := [4, 2, 1, 1]

def pmfP (w : ℕ) : ℕ :=
  ((List.range 4).map fun i =>
    mwL.getD i 0 * rowGen w (rows.getD i []) * 2 ^ (w * (T - absSum (rows.getD i [])))).sum

def unpackD (w : ℕ) : ℕ → ℕ → List ℕ
  | 0, x => [x % 2 ^ w]
  | d + 1, x => unpackD w d (low x (w * 2 ^ d)) ++ unpackD w d (x >>> (w * 2 ^ d))

def cdiv (P a : ℕ) : ℕ := (a + 2 ^ P - 1) >>> P

def mulU (P x y : ℕ) : ℕ := (x * y + 2 ^ P - 1) >>> P

def pwU (P : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 2 ^ P
  | f + 1, b, n => if n = 0 then 2 ^ P else
      let h := pwU P f b (n / 2)
      let hh := mulU P h h
      if n % 2 = 1 then mulU P hh b else hh

def sqd (i c : ℕ) : ℕ := (i - c) ^ 2 + (c - i) ^ 2

def expStep (P q : ℕ) (s : List ℕ × ℕ × ℕ) : List ℕ × ℕ × ℕ :=
  (s.2.1 :: s.1, cdiv P (s.2.1 * s.2.2), cdiv P (s.2.2 * q))

def expRev (P q n e0 r0 : ℕ) : List ℕ :=
  (Nat.rec (motive := fun _ => List ℕ × ℕ × ℕ) ([], e0, r0) (fun _ s => expStep P q s) n).1

def pairUp (k : ℕ) : List ℕ → List ℕ
  | a :: b :: rest => (a + (b <<< k)) :: pairUp k rest
  | [a] => [a]
  | [] => []

def packUp (w : ℕ) : ℕ → ℕ → List ℕ → List ℕ
  | _, 0, l => l
  | k, n + 1, l => packUp w (k + 1) n (pairUp (w * 2 ^ k) l)

def packR (w d : ℕ) (l : List ℕ) : ℕ := (packUp w 0 d l).headD 0

def Elist (P q r0 : ℕ) : List ℕ := let E := expRev P q (T + 1) (2 ^ P) r0; E ++ E.reverse.tail

def Alist (N : List ℕ) (P q r0 : ℕ) : List ℕ := List.zipWith (· * ·) N (Elist P q r0)

def Glist (P qg s0 D : ℕ) : List ℕ := let G := expRev P qg (D + 1) (2 ^ P) s0; G ++ G.reverse.tail

def central (W D dG : ℕ) (A G : List ℕ) : ℕ :=
  ((packR W 15 A * packR W dG G * packR W 15 A) >>> (W * (2 * T + D))) % 2 ^ W

def chkM (N : List ℕ) (P W D dG : ℕ) (r0 q s0 qg cnum cexp m e : ℕ) : Bool :=
  let A := Alist N P q r0
  let G := Glist P qg s0 D
  let S := central W D dG A G
  let tail := G.headD 0 * A.sum ^ 2
  Nat.blt (A.sum ^ 2 * G.sum) (2 ^ W) &&
  Nat.ble (cnum * (S + tail) * 2 ^ e) ((2 ^ e + m) * 2 ^ (cexp + 34 + 3 * P))

end Moulin.Proof.Renyi.H.Htab
