import Flurry.Statement.Vectors
import ShortLived.Commit
import Common.Basic
import Common.Oracle
import Common.Prog
import Common.MLDSA
import Common.Dist
import Common.Tools.Mean

/-! # Facts on the ring, rounding and the encodings, as the proof reads them -/

noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open ShortLived (enc dec)
open scoped ENNReal

variable {α β : Type} {n m : ℕ}


abbrev Seen := Bytes → Option Out
/-- Every call on every path passes the test. -/
def _root_.Common.Prog.Only {Q : Type} {R : Q → Type} (ok : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, (k b).Only ok
  | .ask x k => ok x ∧ ∀ r, (k r).Only ok

/-! ## Facts on the ring, rounding and the encodings -/

def RingFacts : Prop :=
  (∀ (A : Mat) c v, A.app (scale c v) = scale c (A.app v)) ∧
  (∀ (n : ℕ) c (v : Vec n ℤ), modq (scale c v) = scale c (modq v)) ∧
  (∀ (n : ℕ) (S : Type) [CommRing S] c c' (v : Vec n S), scale c (scale c' v) = scale c' (scale c v)) ∧
  (∀ (n : ℕ) (S : Type) [CommRing S] c (v v' : Vec n S), scale c (v + v') = scale c v + scale c v') ∧
  (∀ (n : ℕ) (S : Type) [CommRing S] g (v : Vec n S), rot g (rot (-g) v) = v ∧ rot (-g) (rot g v) = v) ∧
  (∀ g : ZMod 512, ∀ n : ℕ, ∃ (e : Equiv.Perm (Fin (n * 256))) (sg : Fin (n * 256) → Bool),
    (∀ i, (e i).divNat = i.divNat) ∧
    ∀ (S : Type) [CommRing S] (v : Vec n S) i, rot g v i = if sg i then -v (e i) else v (e i))
def ShortFacts : Prop :=
  (∀ o k, sampleInBall o k = -1 ∨ sampleInBall o k = 0 ∨ sampleInBall o k = 1) ∧
  (∀ o, #{k | sampleInBall o k ≠ 0} ≤ 49) ∧
  (∀ (n : ℕ) o (s : Vec n Fq) η, size (centred s) ≤ η → size (centred (scale (sampleInBall o) s)) ≤ 49 * η) ∧
  (∀ (n : ℕ) (u v : Vec n Fq), size (centred (u + v)) ≤ size (centred u) + size (centred v) ∧
    size (centred (-u)) = size (centred u)) ∧
  (∀ (n w : ℕ) v, 2 * w < q → v ∈ (box n w).support → size (centred v) ≤ w)
def Encodings : Prop := (∀ w1, (w1Encode w1).length = 768) ∧ Injective w1Encode ∧
  (∀ k : PK, k.encode.length = 1952) ∧ (∀ k k' : PK, k.encode = k'.encode → k.rho = k'.rho ∧ k.t1 = k'.t1) ∧
  (∀ m o, m ≤ 256 → (take m o).length = m) ∧ ∀ t, dec (enc 23 t) = t
/-- The w1 that Verify recomputes under the high part of tk lies near A z - c tk. -/
def Solves : Prop := ∀ (A : Mat) (tk : Vec 6 Fq) (z : Vec 5 Fq) (h : Vec 6 Bool) (o : Out),
  let c := sampleInBall o
  let w1 := fun i => useHint (h i) ((A.app z - scale c fun i => ((high tk i).val * 2 ^ 13 : Fq)) i)
  size (centred ((fun k => (523776 * (w1 k).val : Fq)) - (A.app z - scale c tk))) ≤ 724481
def RotLaw : Prop := ∀ (s1 s2 : ℝ) (g : ZMod 512),
  (gauss₂ s1 s2).map (fun x => (rot g x.1, rot g x.2)) = gauss₂ s1 s2
end Flurry
