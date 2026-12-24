import Oracle.OctetsDef
import Oracle.RouteDef
import Fips.Use
/-! The streams of ExpandA and SampleInBall, made from matrices and uniform strings. -/
namespace Threshold.Orc
open Skel Classical
open E2E (Y Env Rho Mat bytesOf rhoBytes tab)

/-- The accepted triples of bytes are replaced, in order, by the values vs. -/
def plant : Bytes → List Nat → Bytes
  | b₀ :: b₁ :: b₂ :: s, v :: vs =>
    if 65536 * (b₂ % 128) + 256 * b₁ + b₀ < 8380417 then v % 256 :: v / 256 % 256 :: (v / 65536 + 128 * (b₂ / 128)) :: plant s vs
    else b₀ :: b₁ :: b₂ :: plant s (v :: vs)
  | s, _ => s
/-- The transform of entry (n / 7, n % 7). -/
def hats (A : Mat) (n : Nat) : List Nat := tab 256 (Pm.hat (A (n / 7) (n % 7)))
/-- Strings for each ρ. padLaw draws 56 strings of 1,024 bytes, and goodPads keeps the pads on which none runs out in its first 1,008 bytes. -/
abbrev Pad := Rho → List Bytes
noncomputable def padLaw : Dist Pad := prodF (fun _ => iid (octets 1024) 56) (fun _ => []) (MM.univ Rho)
def Pad.Good (pad : Pad) : Prop := ∀ ρ n, n < 56 → 256 ≤ (Fips.coeffs (((pad ρ).getD n []).take 1008)).length
noncomputable def goodPads : Dist Pad := padLaw.restrict fun pad => decide pad.Good
/-- The points that E and pad answer. -/
def known (E : Env) (pad : Pad) : XQ → Option Y
  | (.shake128, x, i) =>
    let ρ : Rho := Fin.ofNat _ ((x.take 32).foldr (fun b a => b + 256 * a) 0)
    let n := x.getD 32 0 + 7 * x.getD 33 0
    if x = rhoBytes ρ ++ [n % 7, n / 7] ∧ n < 56 ∧ i < 16 then some (chunk (plant ((pad ρ).getD n []) (hats (E.xa ρ) n)) i) else none
  | (.shake256, x, i) =>
    let c : Fin 64 → Fin 256 := fun j => Fin.ofNat 256 (x.getD j 0)
    if x = bytesOf c ∧ i < 6 then some (chunk (bytesOf (E.sb c)) i) else none
  | _ => none
/-- All other points get the name e p. -/
def answer {X : Type} (e : XQ → X) (E : Env) (pad : Pad) (p : XQ) : Y ⊕ X := ((known E pad p).map .inl).getD (.inr (e p))
end Threshold.Orc
