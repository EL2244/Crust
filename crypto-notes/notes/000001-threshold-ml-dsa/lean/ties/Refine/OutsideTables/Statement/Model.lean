import Refine.OutsideTables.Statement.Hand
import OutsideTables.Statement.Wire.Game
import MoulinTables.Statement.Sampled
/-! # Single functions of the model

The model OutsideTables has rings, points and labels of its own. A reading maps them to those of the code. No game is claimed. -/
noncomputable section
namespace Refine.OutsideTables.Model
open Aeneas Aeneas.Std Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open Refine.SeedEngine.Large (P Fp pointP)
open Refine.Frazil (deg slotK firstCell)
open _root_.OutsideTables.Wire (Rings Held Mine Parts Label Slot Kind slotOf term cellOf)
open _root_.MoulinTables (Item Row ChainsFit)

variable {π : OutsideTables.Profile} (R : Rings π)
/-- Elements of K, and the coordinates of elements of L and of tokens. -/
structure Reading where
  k : R.K →+* K
  l : R.L →ₗ[Fp] ℕ → Fp
  t : R.Tok →ₗ[Fp] ℕ → Fp
variable {R} (ρ : Reading R)
/-- The eight coordinates of a pair of factors. -/
def Reading.pair (f : R.L × R.L) (i : ℕ) : Fp := if i < 4 then ρ.l f.1 i else ρ.l f.2 (i - 4)
/-- The profile and the rings of the model have the sizes, points and slots of the row p, and ∘ reads as circ. -/
structure Reads (p : Profile) : Prop where
  sizes : π.M = p.m.val ∧ π.h = p.h.val ∧ π.N = p.n.val ∧ π.T = p.t.val ∧ π.seeds + 1 = π.M.choose π.h ∧ R.κ = slots p
  points : ∀ a, R.gridP.pts.x a = pointP a ∧ ρ.k (R.gridK.pts.x a) = pointE (deg p.inner) a
  slots : ∀ s, R.gridP.slots.x s = -(s.val : Fp) ∧ ρ.k (R.gridK.slots.x s) = slotK p.inner s
  circ : ∀ f y, ∀ c < 6, ρ.t (R.circ f y) c = circ (ρ.pair f) (ρ.l y) c

/-! ## Vectors of the model, in the order of specs/outside-tables.md -/
def place (t : ℕ) : π.Place := .ofNat _ t
/-- The model hands g₀Γ on 256 places, where specs/frazil.md has 128. -/
def folded {V : Type} [AddCommGroup V] [Module Fp V] (g : Fin 256 → V) (i : ℕ) : V :=
  if i = 0 then g 0 else (2 : Fp)⁻¹ • (g (.ofNat _ i) - g (-Fin.ofNat _ i))
section
variable (σ : Held R) (s : Slot R)
def keyOf : Keyed := ⟨fun i => if h : i < 5 * 256 then σ .key 0 ⟨i, h⟩ else 0,
  (fun i => if i < 128 then folded (σ .keyP 0).1 i else ρ.l (σ .keyP 0).2 (i - 128), fun _ => ρ.k (σ .key2 0)),
  (fun i => ρ.l (folded (σ .keyProd 0) (i / 4)) (i % 4), 0)⟩
def secondOf (i : ℕ) : Fp := σ .second (slotOf i) (.ofNat _ (i / R.κ))
def lockedOf (i : ℕ) : Fp := ρ.l (σ .secondProd (slotOf (i / 4)) (.ofNat _ (i / 4 / R.κ))) (i % 4)
def wiresOf : Vals := let x := σ .wiresP s; let y := σ .wires2 s
  (fun i => if i = 0 then x.1 else if i < 5 then ρ.l x.2.1 (i - 1) else ρ.pair (x.2.2 (place ((i - 5) / 8))) ((i - 5) % 8),
    fun i => if i = 0 then ρ.k y.1 else ρ.k (y.2 (place ((i - 1) / 2)) (i % 2 = 0)))
def productsOf : Vals := let x := σ .prodP s; let y := σ .prod2 s; let n := π.h + 1
  (fun i => if i < 4 then ρ.l x.1 i else ρ.t (x.2 (place ((i - 4) / 6))) ((i - 4) % 6),
    fun i => if i < 2 * n then ρ.k (y.2 (place (i / 2)) (i % 2 = 1)) else ρ.k (y.1 (.ofNat _ (i - 2 * n))))
end

/-- **Weights.** The first sum of a row and the weighing of rows are those of the model. -/
def Weighs : Prop := ∀ p π (R : Rings π) (ρ : Reading R), Row p → Reads ρ p → ∀ (a : π.Helper) (s : Slot R),
  (∀ (v : Slot R → Fp) (w : Slot R → R.K), R.gridP.pack .univ a v = ∑ t, (indicator p t.val a.val).1 0 * v t ∧
    ρ.k (R.gridK.pack .univ a w) = ∑ t, (indicator p t.val a.val).2 0 * ρ.k (w t)) ∧
  ∀ (O : List π.Helper) (v : π.Helper → Fp) (w : π.Helper → R.K), O.Nodup → let O' := O.map (·.val)
    R.gridP.weigh O.toFinset ∅ v s = (O.map fun a => v a * (weightAt p O' a.val s.val).1 0).sum ∧
    ρ.k (R.gridK.weigh O.toFinset ∅ w s) = (O.map fun a => ρ.k (w a) * (weightAt p O' a.val s.val).2 0).sum

/-- **Terms and products.** The terms under Mask, Open, Answer and Respond are the forms plus the streams with the keepers, and the
products of a kit are those of a helper in the model. On g₀Γ itself the map to 128 places drops the upper half. -/
def Terms : Prop := (∀ key : Common.Pair, ∀ i < 128, folded (fun j => (MoulinTables.gram key j : Fp)) i = MoulinTables.gram key (.ofNat _ i)) ∧
  ∀ p π (R : Rings π) (ρ : Reading R), Row p → Reads ρ p →
  (∀ σ (x : π.Place → Parts R) e l i c v y, let s : Slot R := slotOf (l.at i).kit.unpair.2
    let key := keyOf ρ σ; let w := wiresOf ρ σ s; let z := productsOf ρ σ s
    term σ x e (.mask l i c) = maskForm c.chal key (secondOf σ) w ∧
    (let a := term σ x e (.open l i c v); let b := openForm p c.chal key v.val (lockedOf ρ σ) w z
      (∀ k < 4, ρ.l a.1 k = b.1 k) ∧ ρ.k a.2 = b.2 0) ∧
    (let a := term σ x e (.answer l i c v y); let b := answerForm (ρ.l y.1, fun _ => ρ.k y.2) w z
      ∀ t : π.Place, (∀ k < 6, ρ.t (a t).1 k = b.1 (6 * t + k) + ρ.t (x t).2.2.1 k) ∧
        ∀ u : Bool, ρ.k ((a t).2 u) = b.2 (2 * t + u.toNat) + ρ.k ((x t).2.2.2 u + ∑ t', (x t').2.1 t u)) ∧
    ∀ k, term σ x e (.respond l i c v) k = scaledBy c.chal key.s₁ k + ∑ t, (x t).1 k) ∧
  ∀ (m : Mine R) kits b t (s : Slot R), let σ := m.vectors kits (.kits b t); let n := keepers p
    R.κ * t + s.val < kits → upTo (productLens p) (productsOf ρ σ s) = upTo (productLens p)
      (kitProducts n (ρ.l (m.lock s).1, fun _ => ρ.k (m.lock s).2) (wiresOf ρ σ s)
        fun j => ρ.k (m.bit (OutsideTables.nameOf b (R.κ * t + s.val)) (.ofNat _ j)))

/-- The number of senders of a vector. -/
def sendersFor (p : Profile) (k : Kind) : ℕ := k.degree * p.h.val + if k.group = 0 then 1 else slots p
/-- **Each row is a profile of the model** for batches of up to 512 items of each kind, with makers, keepers and senders on arcs from any starts, the chains
of the code at the least widths, slot 0 modulo q at -1, and rings in bounds at 2^-256 and P^-4 whose readings lose nothing. -/
def Rowed : Prop := ∀ p, Row p → let r := Row.three
  (ChainsFit ⟨chainOf p 0, chainOf p 1⟩ ∧
    MoulinCores.Picked (2 ^ r.n * √((r.smooth₁ + 32 * 1183 ^ 2) / (makers p 0 - p.h.val : ℕ))) (chainOf p 0) ∧
    MoulinCores.Picked (2 ^ (r.n - 1) * √((r.smooth₂ + 1200 ^ 2) / (makers p 1 - p.h.val : ℕ))) (chainOf p 1)) ∧
  ∀ start : ℕ → ℕ, ∃ π : OutsideTables.Profile, π.Ok ∧
    π.dev = MoulinTables.devs 17 ⟨chainOf p 0, chainOf p 1⟩ ∧ π.rank = Moulin.ranked ∧ π.most = 512 ∧
    (∀ a j, (j ∈ π.wide a ↔ j.val ∈ arc p (start a) (makers p 0)) ∧ (j ∈ π.narrow a ↔ j.val ∈ arc p (start a) (makers p 1))) ∧
    (∀ y t, (π.keeper y t).val = (arc p (start (OutsideTables.named y)) (keepers p))[t.val]!) ∧
    ∀ first : OutsideTables.Wire.Home π → Kind → ℕ, ∃ (R : Rings π) (ρ : Reading R), Reads ρ p ∧ R.Ok (1 / 2 ^ 256) (1 / P ^ 4) ∧
      (∀ z k j, j ∈ R.senders z k ↔ j.val ∈ arc p (first z k) (sendersFor p k)) ∧ ((∀ a, R.gridQ.pts.x a = pointQ a) ∧ R.gridQ.slots.x 0 = -1) ∧
      Function.Bijective ρ.k ∧ (∀ a, inFour (ρ.l a) = 0 → a = 0) ∧ (∀ a b, inFour (ρ.l (a * b)) = inFour (ρ.l a) * inFour (ρ.l b)) ∧
      ∀ x, (∀ c < 6, ρ.t x c = 0) → x = 0

end Refine.OutsideTables.Model
