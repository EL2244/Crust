import RecursiveGate.Interface
/-! The honest log, definitions: what an honest prover's two trees give (narrow shapes). -/
open Finset Polynomial
namespace RecursiveGate
open TowerProofs TowerField RecursiveVerifier RecursiveVerifier.WholeMessageStep SeededPinCounts
open HiddenFolds (ek ptE)
open ChildLayoutSteps (Cell)
/-- words of a run: roots, mask key, row coins (3 words each), l3, seeds, g -/
structure Hw where
  (r0 r1 : Rows.D)
  (e rr l3 sd g : List K)
/-- the words are those of the run G -/
def Hw.Of (h : Hw) (s : Shp) (G : Sg) : Prop := let y := s.zk.toNat; let a := 21 + s.nb + 2 * y; let c := a + s.k0 + y
  h.r0 = w4 (G.getD 1 default).1 0 ∧ h.r1 = w4 (G.getD c default).1 0 ∧ h.e = ((G.getD 1 default).1.drop 4).take (if s.zk then s.R + 2 + s.ns else 0) ∧ Rn s.k0 (dE h.rr) = cns G a s.k0 ∧
  dE h.l3 0 = (if s.zk then cn G (a + s.k0) else 1) ∧ (∀ j < 2 * (s.r + 1), h.sd.getD j 0 = cw (G.getD c default).2 j) ∧ h.g = (G.getD (c + 1) default).1.take (2 ^ s.mm * s.H + s.r + 1)
/-- the value at place X of the row with coefficients t -/
noncomputable def enc (n : ℕ) (t : ℕ → K) (X : ℕ) : FF := (cmb XP n fun i => ek (t i)).eval (ptE X)
/-- t a i: rows of tree 0 (a < R the table with its zone, then the limbs of the mask); the table's words past the zone -/
def tbv (s : Shp) (t : ℕ → ℕ → K) : Asg := fun y => let y := y + 256 * s.zb; let a := y % 256 / 2 ^ (8 - s.k0); let i := y % 2 ^ (8 - s.k0) + 2 ^ (8 - s.k0) * (y / 256)
  if a < s.R ∧ i < 2 ^ s.kk * (2 ^ s.mm * s.H) then t a i else 0
/-- columns: L0, L1 = leaf messages; t1 = rows of tree 1 -/
structure Cols (s : Shp) (h : Hw) (t t1 : ℕ → ℕ → K) (L0 L1 : ℕ → List K) : Prop where
  c0 : ∀ X < s.t0 * 2 ^ s.d0, ∀ a < s.R + 3 * s.zk.toNat, s.un h.e (L0 X) a = enc (2 ^ s.kk * (2 ^ s.mm * s.H)) (t a) X
  c1 : ∀ X < s.t1 * 2 ^ s.d1, ∀ j < 3 * 2 ^ s.kk, ek ((L1 X).getD j 0) = enc (2 ^ s.mm * s.H) (t1 j) X
  f : ∀ ρ < 2 ^ s.kk, ∀ i < 2 ^ s.mm * s.H, let p := ρ + 2 ^ s.kk * i; iF ⟨t1 (3 * ρ) i, t1 (3 * ρ + 1) i, t1 (3 * ρ + 2) i⟩ =
    mle (Rn s.k0 (dE h.rr)) (trunc s.R fun a => ek (t a p)) + if s.zk then dE h.l3 0 * iF ⟨t s.R p, t (s.R + 1) p, t (s.R + 2) p⟩ else 0
  g : s.As ≤ s.t1 * 2 ^ s.d1 ∧ ∀ X < s.As, enc (2 ^ s.mm * s.H + s.r) (h.g.getD · 0) X =
    ∑ i ∈ range (3 * 2 ^ s.kk), (∑ j ∈ range (s.r + 1), ek (h.sd.getD (2 * j) 0) * ek (h.sd.getD (2 * j + 1) 0) ^ i * HiddenFolds.xw (ptE X) j) * ek ((L1 X).getD i 0)
/-- every place of a tree opens in B -/
def Full (B : Log Wi Cell) (t d : ℕ) (L : ℕ → List K) (r : Rows.D) : Prop := ∀ X < t * 2 ^ d, Pa B (route d X) (L X) r
end RecursiveGate
