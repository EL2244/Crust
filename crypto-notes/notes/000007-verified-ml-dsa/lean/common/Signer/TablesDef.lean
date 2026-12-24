import Signer.OnceDef
import Signer.TableLevel
import Quant.PolyDef
/-! The tables of ExpandA and SampleInBall as random polynomials. -/
namespace MlDsa.Signer.Once
open Skel Skel.Q Classical Quant
open Problems (Y Rho Mat Sb unifT bytesOf rhoBytes matOf)

/-- A finite field with its elements as numbers. -/
structure Base : Type 1 where
  L : Level
  num : L.T → Nat
  ofNum : Nat → L.T
noncomputable def octet : Base := ⟨tower 3, num 3, ofNum 3⟩
def residue : Base := ⟨⟨Fin 8380417⟩, Fin.val, Fin.ofNat _⟩
variable (K : Base)
/-- The extension of degree 2^n, its coordinates, and the element with given coordinates. -/
noncomputable def rise : Nat → Level
  | 0 => K.L
  | n + 1 => ⟨Ext (missed (rise n).T)⟩
def coords : ∀ n, (rise K n).T → List Nat
  | 0, a => [K.num a]
  | n + 1, a => coords n (Prod.fst a) ++ coords n (Prod.snd a)
def pack : ∀ n, List Nat → (rise K n).T
  | 0, l => K.ofNum (l.getD 0 0)
  | n + 1, l => ((pack n l, pack n (l.drop (2 ^ n))) : _ × _)
/-- A polynomial with k uniform coefficients. The entry at j is read off the coordinates of its value at the name of j. -/
noncomputable def family {J V : Type} (n k : Nat) (name : J → Bytes) (φ : List Nat → V) : Dist (J → V) :=
  (iid (unifT (rise K n).T) k).map fun cs j => φ (coords K n (FinSum.peval cs (pack K n (name j))))
/-- n pieces of length m. -/
def pieces (m : Nat) : Nat → List Nat → List Bytes
  | 0, _ => []
  | n + 1, l => l.take m :: pieces m n (l.drop m)
/-- The law of the tables. A table of SampleInBall that is given is kept. -/
noncomputable def polys (k : Nat) (d : Dist Sb) : Dist Tables :=
  (if d = unifT Sb then family octet 9 k bytesOf fun l i => Fin.ofNat 256 (l.getD i.val 0) else d).bind fun sb =>
    (family residue 14 k rhoBytes fun l => matOf ((l.take (entries * 256)).getD · 0)).bind fun xa =>
      (family octet 16 k rhoBytes (pieces 1024 entries)).map fun pad =>
        Sum.elim (fun r => (xa r, pad r, fun _ => 0)) fun c => (fun _ _ => 0, [], sb c)
/-- With c as in the bounds, the solvers B' take tables and their own oracle from polynomials with 2 c coefficients. They ask at most c
queries and have the advantages of B. The oracle has a polynomial for each level of the tower below l, and a point is answered in the
least field that holds its number. -/
def Sampled {X : Type} (B : ∀ G : Reg XQ Y, QP G (Cmd × X) Ans Forgery → Nat → QRed) (W : Nat → Setting → List Modular.Fq → Wrapper (Cmd × X)) :
    Prop := ∀ G A g q k n, Plain A → A.Budget (·.1.isXof) 1 q → A.Budget (·.1.isMake) 0 k → A.Budget (·.1.isSign) 0 n →
  let c := all q k n
  let B' := redOn (polys (2 * c)) (W g) A
  (∀ M, (B'.short M).Budget (fun _ => 1) 1 c ∧ ∀ t, (B'.dist M t).Budget (fun _ => 1) 1 c ∧ ∀ sb, (B'.solve sb M t).Budget (fun _ => 1) 1 c) ∧
    (∃ zs, Reach B' zs) ∧ ∀ zs l, Reach B' zs → (∀ p ∈ zs, grade (number p) < l) → ∀ strong,
      (B'.sampled (graded number (2 * c) l)).adv strong = (B G A g).den.adv strong
end MlDsa.Signer.Once
