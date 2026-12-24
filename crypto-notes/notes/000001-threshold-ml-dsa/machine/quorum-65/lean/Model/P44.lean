import Model.Problems
/-! The functionality on the prime 16476570255361: its laws, the public functions of a key, and the constants of the three analytic hypotheses. -/
namespace E2E.P44
open Lean.Grind MM Fields Classical Skel
open Sig.Assemble (Rq coef toq ofInts)
attribute [local instance] Semiring.natCast Ring.intCast

instance : FermatPrime 16476570255361 := ⟨Sig.PrimeMod.three_le, Sig.PrimeMod.fermat⟩
abbrev FP0 := Zp 16476570255361
def rhoOf (sd : List FP0) : Rho := ⟨Sig.Circ.seedRho fun i => (sd.getD i 0).val, Nat.mod_lt _ (by decide)⟩
/-- The dither e of f + 1 honest rounders in sum, and the residues of f of them. -/
abbrev Dt := (Nat → Int) × (Nat → Nat → Nat)
def dtLaw (f : Nat) : Dist Dt :=
  (eLaw f).bind fun e => (draws (draws (unifNat 16476570255361) 0 2816) (fun _ => 0) f).map fun us => (e, us)
/-- The sum of the rounded shares of these rounders, when their additive shares sum to X: the rounding of X under e, and a carry. -/
def lifted (f : Nat) (X : Nat → Int) (d : Dt) (n : Nat) : Int :=
  let res := Sig.Lift.residue (lam n) (X n) (d.1 n)
  let σ := Sig.sumTo f fun i => Sig.cmod (d.2 i n) 16476570255361
  Sig.Lift.Round (lam n) (X n) (d.1 n) + (σ + Sig.cmod (res - σ) 16476570255361 - res) / 16476570255361
/-- An answer of key generation: a vector of integers modulo P and modulo q, sd and t̃. -/
abbrev KA := (Fin 1280 → FP0) × (Fin 1280 → Fq) × (Fin 12 → FP0) × (Fin 1536 → FP0)
/-- The input of Block: x^kn, the trivial attempts, f, and a place that only answers of key generation use. -/
abbrev I0 := (Fin 4 → Fin 2816 → FP0) × (Fin 4 → Bool) × Fin 64 × KA
/-- The degree, read in 1, …, 63. -/
def I0.f (i : I0) : Nat := max 1 i.2.2.1.val
abbrev FB := MB (I0 × (Fin 4 → Option Unit)) Wv FP0 (Option Zv)
/-- Calls of key generation: the first (none), and Convert's weights plus 128. -/
abbrev KQ := Option (Fin 21 → Fin 1280 → Fin 256)
structure FKey where
  s : Nat → Int
  κ : Nat → Nat
  sd : Nat → Nat
  tr : Y
noncomputable def fkey : Dist FKey :=
  keyLaw.bind fun s => (draws (unifNat (2 ^ 20)) 0 1536).bind fun κ => (draws (unifNat 16476570255361) 0 12).bind fun sd =>
    (unifT Y).map fun tr => ⟨s, κ, sd, tr⟩

namespace FKey
variable (E : Env) (k : FKey)
def rho : Rho := rhoOf (tab 12 fun n => (k.sd n : FP0))
/-- The integer 6σ²θ + E of attempt j. -/
def tested (x : (Nat → Int) × (Nat → Nat)) (j : Fin 4) (y : Y) : Int :=
  Sig.sixSigmaTheta (Sig.part 5 20) (E.chal y) (polys fun m => x.1 (2816 * j + m)) (polys k.s) + x.2 j
/-- Steps 3 to 6 of the functionality. A challenge is named by the value of H that gives it. -/
noncomputable def lit : Lit I0 ((Nat → Int) × (Nat → Nat)) Unit Dt (Fin 4) (Nat → Int) Wv Y FP0 Nat (Option Zv) where
  DX _ := blockLaw.bind fun x => (draws noiseLaw 0 4).map fun e => (x, e)
  void i j := i.2.1 j
  De i _ := dtLaw (I0.f i)
  DR := unifNat 16476570255361
  resid _ _ _ _ := ()
  lift i x j d := lifted (I0.f i) (fun m => x.1 (2816 * j + m) - (ofFin (i.1 j) 0 m).val) d
  wOf y n := (abar (E.xa k.rho) (polysQ y) (n / 256)).coeff (n % 256)
  vOf x j y r := ((k.tested E x j y + r : Int) : FP0)
  relE x j yb y r := if Sig.Accept.acceptBit Sig.small ((k.tested E x j y + r) % 16476570255361) r = 1 then
    some fun n => (yb n : Fq) + (toq (E.chal y) * polysQ k.s (n / 256)).coeff (n % 256) else none
  rOf x j y v := ((v.val - k.tested E x j y) % 16476570255361).toNat
  DV := unifT FP0
end FKey

/-- w̃ from w^kn and the shown part of w. -/
def wtOf (a b : Wv) (i j : Nat) : Int := Sig.Pack.rd (ofFin a 0 (256 * i + j) + ofFin b 0 (256 * i + j)).val
/-- The public functions for the key k with tr = H(pk). -/
noncomputable def pubs (E : Env) (k : Key) (tr : Y) : Pubs Bytes Bytes Y (Nat → Nat → Int) Wv FB (Bytes × Bytes) where
  uY := univ Y
  pass := E.pass
  tr := tr
  tbl0 := [(k.pk, tr)]
  muPt m := bytesOf tr ++ m
  chPt μ w := bytesOf μ ++ Sig.Encode.w1Encode w
  opened := MB.isW
  cands inp b := match b with
    | .w w => (Sig.Assemble.candidates (E.xa k.ρ) (wtOf inp w)).map (Sig.Assemble.w1Of (E.xa k.ρ) (wtOf inp w))
    | _ => []
  unit := .no
  msg := Prod.fst
  w1 o := (sigW1 E k o.2).getD fun _ _ => 0
  ok o y := (sigW1 E k o.2).isSome && decide (Sig.Encode.sigC o.2 = (bytesOf y).take 48)

/-- The constants and simulators of the three analytic hypotheses, at order b + 1. -/
structure Ana where
  b : Nat
  δr : Rat
  Rr : Rat
  sim : Nat → (Nat → Sig.NP Int) → Dist (Nat → Nat × Option (Nat → Int))
  δA : Rat
  F₀ : Rat
  bad : Mat → Bool
  δ₁ : Rat
  δ₂ : Rat
  R₁ : Rat
  R₂ : Rat
  simW : Dist (Nat → Int)
  simB : Dist (Nat → Int)
structure Ana.Holds (H : Ana) : Prop where
  blk : BlockLemma H.b H.δr H.Rr H.sim
  smooth : Smoothing H.δA H.F₀ H.bad
  conv : ConvertLemma H.b H.δ₁ H.δ₂ H.R₁ H.R₂ H.simW H.simB
  pos : 1 ≤ H.b ∧ 0 ≤ H.δr ∧ 1 ≤ H.Rr ∧ 0 ≤ H.δA ∧ 1 ≤ H.F₀ ∧ 0 ≤ H.δ₁ ∧ 0 ≤ H.δ₂ ∧ 1 ≤ H.R₁ ∧ 1 ≤ H.R₂
end E2E.P44
