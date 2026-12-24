import MoulinHelped.Proof.Game.Run.CopyFit
namespace MoulinHelped
open Finset Polynomial
variable {K : Type}

def solveStepC [CommRing K] [DecidableEq K] (inv : K → K) (N k : ℕ) (st : List (Array K) × List (ℕ × Array K)) :
    List (Array K) × List (ℕ × Array K) :=
  match st.1.find? (fun row => rd row k ≠ 0) with
  | none => st
  | some row0 => let u := inv (rd row0 k); let row := tab (N + 1) fun c => u * rd row0 c
    let less (x : Array K) := let a := rd x k; tab (N + 1) fun c => rd x c - a * rd row c
    (st.1.map less, st.2.map (fun d => (d.1, less d.2)) ++ [(k, row)])
def solveC [CommRing K] [DecidableEq K] (inv : K → K) (N : ℕ) (rows : List (Array K)) : Option (Array K) :=
  let st := (List.range N).foldl (fun st k => solveStepC inv N k st) (rows, [])
  if st.1.all fun row => (List.range (N + 1)).all fun c => rd row c = 0 then
    some (tab N fun k => ((st.2.find? fun d => d.1 = k).map fun d => rd d.2 N).getD 0) else none
def bwRowC [CommRing K] (f e : ℕ) (x y : K) : Array K := tab (f + 2 * e + 1 + 1) fun c =>
  if c < f + e + 1 then x ^ c else if c < f + 2 * e + 1 then -y * x ^ (c - (f + e + 1)) else y * x ^ e
def coefK [CommRing K] [DecidableEq K] (inv : K → K) (n : ℕ) (pts : List (K × K)) : Array K := let xs := pts.map (·.1)
  let B := pts.map fun p => (p.2, basisC n inv id (xs.filter (· ≠ p.1)) p.1)
  tab n fun k => B.foldl (fun s y => s + y.1 * rd y.2 k) 0
def candidateC [CommRing K] [DecidableEq K] (inv : K → K) (pts : List (K × K)) (f : ℕ) : Option (Array K) :=
  let e := (pts.length - f - 1) / 2; let rs := List.range e
  (solveC inv (f + 2 * e + 1) (pts.map fun p => bwRowC f e p.1 p.2)).map fun z => coefK inv (f + 1)
    ((pts.filter fun p => p.1 ^ e + rs.foldl (fun s r => s + rd z (f + e + 1 + r) * p.1 ^ r) 0 ≠ 0).take (f + 1))

end MoulinHelped
