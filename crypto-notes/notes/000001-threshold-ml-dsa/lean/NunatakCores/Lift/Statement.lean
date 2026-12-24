import NunatakCores.Statement.Attempt
import MoulinCores.Statement.Lift
/-! # Nunatak on cores: the engine's rule for the lift, on values

`Profile.Ok` asks that the lifts of a nonce and of a block lie in their ranges, and leaves rules and coins open. This file gives the rules and coins of the
batch on seeds for the coarse form, from `MoulinCores.Statement.Lift`. A nonce reads three top digits, which are the lower three of the four that the model adds.
Its 1,280 places are the first places of an engine of its own, and the other places are drawn and not read. All maps are on true values. -/
noncomputable section
namespace NunatakCores.Lift
open Common Function Classical
open MoulinCores (Engine Word)
variable (e : Engine)

/-- `κ⁻` of Lemma 3 on cores for a nonce, or zero where the value is negative. -/
def least (l : Fin e.lines) : ℕ := ⌈(e.plus l + e.minus l * 2 ^ (23 - e.b) - e.lost l * q / 2 ^ e.b : ℚ)⌉.toNat
/-- `g - U`: the three digits above the lowest `b`. -/
def arc (B : Fin e.dealers → Word) (l : Fin e.lines) : ZMod 8 := (e.total B l / 2 ^ e.b : ℕ)
/-- The lift of `x` that has this arc. -/
def liftOf (B : Fin e.dealers → Word) (l : Fin e.lines) (x : Fq) : ℤ := x.val + q * (-arc e B l - x.val).valMinAbs
def place (i : Fin (5 * 256)) : Fin (6 * 256) := i.castLE (by norm_num)
/-- The profile of an engine `e` for nonces and an engine `e'` for blocks. A pair of residue and coins that no batch gives takes the plain lift. -/
def onto (e' : Engine) (r r₂ slots : ℕ) (slot : Vec 6 (Fin slots)) : Profile where
  r := r
  r₂ := r₂
  slots := slots
  Named := e.Dealt × e'.Dealt
  Coins := e.Words × e'.Words
  coined := ⟨0⟩
  slot := slot
  below i := least e (e.seat (place i)).2
  above i := e.above (e.seat (place i)).2
  below' i := e'.below (e'.seat i).2
  above' i := e'.above (e'.seat i).2
  coins v ξ := do let fill ← unif (Vec 6 Fq); pure (← e.coins v.1 (extend place ξ fill), 0)
  coins' v ξ' := do pure (0, ← e'.coins v.2 ξ')
  lift _ ξ ω i := if ξ i = e.residues ω.1 (place i) then liftOf e (ω.1 (e.seat (place i)).1) (e.seat (place i)).2 (ξ i) else (ξ i).val
  lift' _ _ J ξ' ω i := let x := ξ' i + 16 * ((q - 1) / 2 ^ r * J i : ℕ)
    if ξ' i = e'.residues ω.2 i then e'.liftOf r r₂ (ω.2 (e'.seat i).1) (e'.seat i).2 (J i) x else x.val

/-- **Lemma 3 on cores, for nonces.** -/
def InRange : Prop := ∀ (e : Engine) (B : Fin e.dealers → Word) (l : Fin e.lines), e.Ok 4 4 → let n := liftOf e B l (e.residue B l)
  (n : Fq) = e.residue B l ∧ (n : ZMod 8) = -arc e B l ∧ -(least e l : ℤ) ≤ n ∧ n < q + e.above l
/-- **The engines fit the ideal steps.** The profile is in bounds, on each pair that a batch gives the rules are the engines', and a batch draws
residues and coins of a nonce and of a block as the ideal steps do. -/
def Fits : Prop := ∀ (e e' : Engine) (r r₂ slots : ℕ) (slot : Vec 6 (Fin slots)), e.Ok 4 4 → e'.Ok r r₂ → let p := onto e e' r r₂ slots slot
  ((∀ l, least e l + e.above l ≤ 8000) → (∀ l, e'.below l + e'.above l + 64 < q) → p.Ok) ∧
  (∀ v ξ i, ∀ ω ∈ (p.coins v ξ).support, p.lift v ξ ω i = liftOf e (ω.1 (e.seat (place i)).1) (e.seat (place i)).2 (ξ i)) ∧
  (∀ v v' J ξ' i, ∀ ω ∈ (p.coins' v ξ').support,
    p.lift' v v' J ξ' ω i = e'.liftOf r r₂ (ω.2 (e'.seat i).1) (e'.seat i).2 (J i) (ξ' i + 16 * p.moved J i)) ∧
  ∀ v : p.Named, (e.block v.1).map (fun x => (x.1 ∘ place, x.2, 0)) = (do let ξ ← unif (Vec 5 Fq); pure (ξ, ← p.coins v ξ)) ∧
    (e'.block v.2).map (fun x => (x.1, 0, x.2)) = do let ξ' ← unif (Vec 6 Fq); pure (ξ', ← p.coins' v ξ')
end NunatakCores.Lift
