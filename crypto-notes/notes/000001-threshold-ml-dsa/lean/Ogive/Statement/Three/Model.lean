import Ogive.Statement.Front
import Ogive.Statement.Three.Game
/-! # Three signers: the core

The core holds the hidden groups of each set: one if the set holds u (case I), and all three if not (case II). Its verdict reads the known counts, the hidden
counts and a number E of its own. -/
noncomputable section
namespace Ogive.Three
open Classical Finset Function Common
open Rime (Challenge)
variable {Γ : Setting}

abbrev Kind (Γ : Setting) := {S : Seats Γ // Seated .three S}
/-- The coins of a nonce and the noise, for each group. Only those of known groups are read. -/
abbrev Known (Γ : Setting) := Fin 3 → Γ.D.Coins × Option Γ.D.Noise
section
variable (A : Mat) (r : Γ.Party → Pair) (S : Seats Γ) (x : Known Γ) (c : Challenge)
def hiddenSet : Finset (Fin 3) := univ.filter (Hidden S)
/-- No draw of a known group fails. -/
def Sound : Prop := ∀ g, ¬ Hidden S g → (Γ.D.nonce A (x g).1).isSome ∧ (x g).2.isSome
/-- The sum n' of the known counts. -/
def knownCount : ℤ := ∑ g with ¬ Hidden S g,
  (x g).2.elim 0 fun ξ => Γ.D.count ξ ((Γ.D.nonce A (x g).1).getD 0) c (triple (update r Γ.u 0) S g)
/-- The known part of the sum of the hidden shares, times 3. -/
def spare : Pair := ∑ g with Hidden S g, triple (update r Γ.u 0) S g
end
variable (Γ) in
def model : Core.Model Γ.ρ where
  f := .three
  Rest := Γ.Party → Pair
  Kind := Kind Γ
  Known := Known Γ
  cap := Γ.Qa
  trials := 2 ^ 20
  rest r := ∑ v, update r Γ.u 0 v
  check r s := Checked (update r Γ.u s)
  known := each 3 fun _ => do pure (← Γ.D.coins, ← Γ.D.noise)
  hidden S := hiddenSet S.1
  lead S := last S.1
  shift := Γ.D.shift
  mix A S x v := let a (g : Fin 3) := if Hidden S.1 g then v g else Γ.ρ.value (image A ((Γ.D.nonce A (x g).1).getD 0))
    Form.three.add fun p => if S.1 p = Γ.u then 0 else Γ.ρ.part .three a p
  rate A r S x c := if Sound A S.1 x then Γ.ρ.rate #(hiddenSet S.1) (knownCount A r S.1 x c) else 0
  centre r S c := (fun e => -(scale c (spare r S.1).1 e : ℤ) / 3, fun e => -(scale c (spare r S.1).2 e : ℤ) / 3)
/-- The laws of the core, from the laws of a piece, a nonce and a count. The verdict is the bit of a kit at the total count. -/
def laws (piece : PMF (Option Pair)) (nonce : Mat → PMF Pair) (count : Pair → Challenge → Pair → PMF ℤ) : Core.Laws (model Γ) where
  piece := piece
  nonce := nonce
  verdict A r s S x c y := if Sound A S.1 x then do
      let n ← each 3 fun g => if Hidden S.1 g then count (y g) c (triple (update r Γ.u s) S.1 g) else pure 0
      let E ← Γ.D.kit
      pure (Γ.ρ.verdict E 0 ((knownCount A r S.1 x c + ∑ g, n g : ℤ) + Γ.ρ.lo) = 1)
    else pure false
variable (Γ) in
/-- With the samplers, and with exact draws. -/
def sampled : Core.Laws (model Γ) := laws Γ.D.piece Γ.D.nonceLaw Γ.D.countLaw
variable (Γ) in
def exact : Core.Laws (model Γ) := laws (some <$> Γ.ρ.dist.exact) Γ.ρ.exactNonce Γ.ρ.exactCount

end Ogive.Three
