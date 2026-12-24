import Rime.Proof.Lemmas.Sampler.SDefs

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

def chiAux (W k : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _ => 0
  | s :: S, n, f, p => cdiv (s * f * 2 ^ k) p + chiAux W k S (n + 1) (f * (n + 1)) (p * W)

def dbAux (X s2 k : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, _, _, _ => 0
  | x :: Mx, y0, y1, n, p => cdiv (x * y0 * 2 ^ k) p + dbAux X s2 k Mx y1 (X * y1 + (n + 1) * s2 * y0) (n + 1) (p * s2)

def isq (n : ℕ) : ℕ :=
  (List.range 21).reverse.foldl (fun s k => if (s + 2 ^ k) ^ 2 ≤ n then s + 2 ^ k else s) 0

def epsNum (a : ℕ) : ℕ :=
  if a = 1024 then 32732392372 else if a = 2048 then 56205801485 else 408062731903

def parOK (m : List ℕ) : Bool :=
  decide (1 ≤ m.length) && decide (m.length ≤ 12) &&
  (List.range m.length).all (fun l => decide (1 ≤ m.getD l 0)) &&
  m.all (fun x => decide (x ≤ 14)) && decide (m.getD 0 0 % 2 = 0) &&
  decide (Asum m 1 ≤ ((2 ^ (m.length + 1) : ℕ) : ℤ) ^ 2) &&
  decide (3 * 2 ^ (m.length + 1) ≤ mu m 0 m.length) && decide (10 * mu m 0 m.length ≤ 51 * 2 ^ (m.length + 1)) &&
  decide ((dQ m).length ≤ 11) &&
  (List.range 11).all (fun r => decide (0 ≤ (dQ m).getD r 0) &&
    decide ((dQ m).getD r 0 ≤ dMax r * ((2 ^ (m.length + 1) : ℕ) : ℚ) ^ (2 * r)))

def chiU (S : List ℕ) (Va : ℕ) : ℕ := chiAux (4 * Va) 200 S 0 1 1

def dbU (m : List ℕ) (Mx : List ℕ) (Va : ℕ) : ℕ :=
  dbAux (12 * isq (4 * Va) + mu m 0 m.length) (isq (4 * Va) ^ 2) 100 Mx 1 (12 * isq (4 * Va) + mu m 0 m.length) 0 1

def rowOK (m : List ℕ) (S Mx : List ℕ) (Va Vb : ℕ) : Bool :=
  let T := 2 ^ (m.length + 1)
  let U := chiU S Va
  decide (0 < Va) && decide (124 * T ^ 2 ≤ 4 * Va) && decide (4 * Vb ≤ 496 * T ^ 2) && decide (Va ≤ Vb) &&
  decide (0 < isq (4 * Va)) && decide (isq (4 * Va) ^ 2 ≤ 4 * Va) &&
  decide (1001 * U + 1000 * 2 ^ 146 ≤ 1000 * 2 ^ 164) &&
  decide (dbU m Mx Va + 2 ^ 99 + 2 ^ 134 ≤ 2 ^ 141) &&
  ([1024, 2048, 16384] : List ℕ).all fun a =>
    decide (a * 1007 * (1001 * U + 1000 * 2 ^ 146) + 2000000 * a * 2 ^ 150 +
      2002000 * linOf m.length Vb * 2 ^ 160 ≤ 2000000 * epsNum a * 2 ^ 133)

def light (m : List ℕ) (S Mx : List ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  parOK m && rows.all fun p => rowOK m S Mx p.1 p.2

end Rime.Lemmas.Sampler.S.Cert
