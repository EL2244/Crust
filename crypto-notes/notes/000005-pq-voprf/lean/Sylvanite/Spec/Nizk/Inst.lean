import Sylvanite.Spec.Nizk.TailA
import Sylvanite.Spec.Nizk.TailB
import Sylvanite.Spec.Lemmas.Math.Sampler.UniformMore
/-!
Challenges as SPEC sections 3.3 and 6-8 read them from streams, and the projection round.
-/
namespace Sylvanite.Nizk
open Sampler

/-- A raw challenge: the first `B` blocks of the streams with `sid` 0 and 1. For the query
stream only index 0 is read. -/
abbrev Raw (B : ℕ) := Fin 2 → Fin B → Block

variable {B : ℕ}

/-- The words of one stream. -/
def Raw.stream (x : Raw B) (sid : Fin 2) : ℕ → Word := Hash.flat (extend (x sid))

/-- `Unif(st, n)` on stream 0. -/
def Raw.unif (q bits n : ℕ) (x : Raw B) : Option (Fin n → ZMod q) :=
  ((vec q bits n).run (x.stream 0)).1

/-- A row-major matrix whose columns are numbered by `ix`. -/
def Raw.mat (q bits r : ℕ) {ι : Type} {n : ℕ} (ix : ι ≃ Fin n) (x : Raw B) :
    Option (Fin r → ι → ZMod q) :=
  (x.unif q bits (r * n)).map fun v j i => v (finProdFinEquiv (j, ix i))

def Raw.grind (g : ℕ) (x : Raw B) : Bool := decide (low g (x.stream 0 0) = 0)

def Raw.pos (g logN l : ℕ) (x : Raw B) : Option (List ℕ) :=
  ((queries g logN l).run (x.stream 0)).1

/-- Entry `(i, j)` of the `Bin_1` matrix with `c` columns on stream `sid`. -/
def Raw.bin (q c : ℕ) (x : Raw B) (sid : Fin 2) (i j : ℕ) : ZMod q :=
  (bin1Entry (x.stream sid) c i j : ℤ)

/-- One masked projection: `J` rows applied to the vector `s = lin W + off` of length `c`, the
positions of the mask in the table, and the test on `z`. -/
structure Proj (q : ℕ) (St : Type) (m k J c : ℕ) where
  lin : St → (Fin m → Fin k → ZMod q) →ₗ[ZMod q] (Fin c → ZMod q)
  off : St → Fin c → ZMod q
  mask : Fin J → Fin m × Fin k
  T2 : ℕ
  zb : ℕ

namespace Proj
variable {q : ℕ} {St : Type} {m k J c : ℕ} (p : Proj q St m k J c)

/-- The projected vector. -/
def s (st : St) (W : Fin m → Fin k → ZMod q) : Fin c → ZMod q := p.lin st W + p.off st

def A (sid : Fin 2) (st : St) (x : Raw B) (r : Fin J) (i : Fin m) (c' : Fin k) : ZMod q :=
  ∑ j : Fin c, x.bin q c sid r j * p.lin st (Pi.single i (Pi.single c' 1)) j
    + if p.mask r = (i, c') then 1 else 0

def b (sid : Fin 2) (st : St) (x : Raw B) (r : Fin J) : ZMod q :=
  ∑ j : Fin c, x.bin q c sid r j * p.off st j

/-- The centred entries fit in `zb` bits and the squared norm is at most `T2`. -/
def zok (z : Fin J → ZMod q) : Bool :=
  decide ((∀ i, -2 ^ (p.zb - 1) ≤ (z i).valMinAbs ∧ (z i).valMinAbs < 2 ^ (p.zb - 1)) ∧
    ∑ i, (z i).valMinAbs ^ 2 ≤ (p.T2 : ℤ))

end Proj

/-- Two projections, on streams 0 and 1. The key proof takes `J₁ = c₁ = 0`. -/
def Front.ofProj {q : ℕ} {St : Type} {m k J₀ c₀ J₁ c₁ : ℕ} (p₀ : Proj q St m k J₀ c₀)
    (p₁ : Proj q St m k J₁ c₁) : Front (ZMod q) St (Raw B) m k (J₀ + J₁) where
  A st x := Fin.addCases (p₀.A 0 st x) (p₁.A 1 st x)
  b st x := Fin.addCases (p₀.b 0 st x) (p₁.b 1 st x)
  zok _ z := p₀.zok (fun i => z (Fin.castAdd _ i)) && p₁.zok fun i => z (Fin.natAdd _ i)

/-- Leaf order of the rows of tail A: `W`, `U₁`, `U₀`. -/
def TailA.rowIx (m e : ℕ) : TailA.Row m e ≃ Fin (m + e + e) :=
  (finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Leaf order of the rows of tail B: `W`, `B`, `A`. -/
def TailB.rowIx (m ρ nb : ℕ) : TailB.Row m ρ nb ≃ Fin (m + ρ * nb + ρ) :=
  ((((Equiv.refl _).sumCongr finProdFinEquiv).trans finSumFinEquiv).sumCongr (Equiv.refl _)).trans
    finSumFinEquiv

variable {q : ℕ} [Fact q.Prime] {St : Type}

/-- Tail A with the challenges of SPEC 7.2. -/
noncomputable def TailA.ofStreams {K : Type} [Field K] [Algebra (ZMod q) K] {m k e nz : ℕ}
    (B bits logN μ l η g : ℕ) (basis : Module.Basis (Fin e) (ZMod q) K) (pt : ℕ → ZMod q)
    (front : Front (ZMod q) St (Raw B) m k nz) : TailA (ZMod q) K St (Raw B) m k l η e nz where
  logN := logN
  μ := μ
  maxNonce := 2 ^ 32
  basis := basis
  pt := pt
  front := front
  decΓ := Raw.mat q bits η (TailA.rowIx m e)
  decγ x := (x.mat q bits e (Equiv.refl (Fin nz))).map fun v i => basis.equivFun.symm (v · i)
  decr x := (x.unif q bits e).map basis.equivFun.symm
  grind := Raw.grind g
  pos := Raw.pos g logN l

/-- Tail B with the challenges and shifts of SPEC 8.3. -/
noncomputable def TailB.ofStreams {Grp : Type} {m k nz nc : ℕ} (B bits logN l η ρ nb dq g : ℕ)
    (pt : ℕ → ZMod q) (ω : Fin k → ZMod q) (front : Front (ZMod q) St (Raw B) m k nz)
    (quad : Quad (ZMod q) St (Fin nc) Grp m k) :
    TailB (ZMod q) St (Raw B) (Fin nc) Grp m k l η nz ρ nb dq where
  logN := logN
  maxNonce := 2 ^ 32
  pt := pt
  ω := ω
  shift u := min ((u + 1) * k) (dq - (k + l))
  front := front
  quad := quad
  decΓ := Raw.mat q bits η (TailB.rowIx m ρ nb)
  decβ := Raw.mat q bits ρ finSumFinEquiv
  grind := Raw.grind g
  pos := Raw.pos g logN l

end Sylvanite.Nizk
