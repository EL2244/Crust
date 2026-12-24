import Refine.Frazil.Statement.Honest
import Refine.Frazil.Statement.Keygen
import Refine.SeedEngine.Statement.Honest
/-! # An honest key generation shares a key that passes its test

Section 3 of specs/frazil.md, on the specification alone. A run in the clear holds the shared values in place of points. -/
noncomputable section
namespace Refine.Frazil.Honest
open Aeneas Aeneas.Std Rust frazil Classical Keygen
open Refine.SeedEngine hiding Fp pointP
open frazil.profile (Profile)
open seed_engine.run (Run)
open seed_engine.program (Wire)
open Common (Bytes Pair size)
open Refine.SeedEngine.Large (P Fp pointP)
open _root_.MoulinTables (gram KeyTest)
open _root_.MoulinCores (sideSquares trit fromTrits)

/-- **Set-ups deal.** The keys of a dealer and of an honest set-up agree (Refine.SeedEngine.Batch.Agrees), and keys that agree are dealt. -/
def Deals : Prop := ∀ t setup seed k, Valid t → SeedEngine.Batch.Agree t setup seed k → ∃ all, Dealt all k ∧ all.terms = t

/-! ## Lists of points -/
/-- The lists y j of the members of S are the rows of some columns, and each column meets ρ with its value in v. -/
def Each {α : Type} (ρ : (ℕ → α) → α → Prop) (S : ℕ) (y : ℕ → List α) (v : List α) : Prop :=
  ∃ c : List (ℕ → α), List.Forall₂ ρ c v ∧ ∀ j ∈ members S, y j = c.map (· j)
section
variable (p : Profile)
/-- All holders share a value, or a list, at 0 modulo P or modulo q, and a node of a comparison. -/
def AtP : (ℕ → Fp) → Fp → Prop := Shares pointP 0 p.f.val (everyone p)
def OverP : (ℕ → List Fp) → List Fp → Prop := Each (AtP p) (everyone p)
def OverQ : (ℕ → List Fq) → List Fq → Prop := Each (Shares pointQ 0 p.f.val (everyone p)) (everyone p)
def AtNode (y : ℕ → Node) (v : Node) : Prop := AtP p (y · |>.1) v.1 ∧ AtP p (y · |>.2) v.2
/-- The points of a wire modulo q. -/
def smalls (r : Run) (w : Wire) : List Fq := (residuesIn r.store.points.val[w.val]?).map (·.val)
/-- The runs r j have one view, and their points share the values of the run c in the clear. -/
structure Clear (r : ℕ → Run) (c : Run) : Prop where
  view : ∀ j < p.n.val, (r j).store.publics = c.store.publics ∧ (r j).done = c.done ∧
    (r j).store.points.val.length = c.store.points.val.length
  large : ∀ w, OverP p (fun j => points (r j) w) (points c w)
  small : ∀ w, OverQ p (fun j => smalls (r j) w) (smalls c w)
/-- What the holders keep shares H. -/
structure Keeping (h : ℕ → Held) (H : Held) : Prop where
  view : ∀ j < p.n.val, (h j).opened = H.opened ∧ (h j).level.width = H.level.width
  bits : OverP p (h · |>.bits) H.bits
  rows : Each (Each (AtNode p) (everyone p)) (everyone p) (h · |>.level.rows) H.level.rows
end
/-- The number m - 1 has the point 0 modulo m, so that there the forms on all seeds are the shared values. -/
def atZero (σ : Source) (m : ℕ) : Source := { σ with keys := { σ.keys with me := Script.word (m - 1) } }

/-- **The holders mirror the run in the clear.** Between two rounds all refuse where it refuses, and else they keep and give sharings of
its values, for the sum r of all pieces as the mask. -/
def Mirrors : Prop := Words64 → ∀ aes all k p rid, Dealt all k → Listed p → Serves all.terms p → let τ := ofMove aes all rid
  (∀ i, let r := ∑ a ∈ τ.giving 0, τ.moving i a; (atZero τ P).overM P 0 (τ.moving i) = r ∧ (atZero τ q).overQ 0 (τ.moving i) = r) ∧
  ∀ l r c h H, Clear p r c → Keeping p h H → let σ j := ofMove aes (k j) rid
    match between (atZero τ (if c.done.val = 14 then q else P)) p l c H with
    | .error e => ∀ j < p.n.val, between (σ j) p l (r j) (h j) = .error e
    | .ok (H', c') => ∃ h' r', (∀ j < p.n.val, between (σ j) p l (r j) (h j) = .ok (h' j, r' j)) ∧ Keeping p h' H' ∧ Clear p r' c'

/-! ## The values in the clear -/
/-- Coefficient i of a key, and all 2,816 modulo P. -/
def coefficient (s : Pair) (i : ℕ) : ℤ := (List.ofFn s.1 ++ List.ofFn s.2)[i]!
def flat (s : Pair) : List Fp := (List.range 2816).map (coefficient s ·)
/-- Lane i of the star of x on s. -/
def star (x s : List Fp) (i : ℕ) : Fp := starAt (s.length / 256) (x[·]!) (s[·]!) 0 i
/-- b_i for the number Y under the mask R, from the true results of both comparisons. -/
def tested (i : ℕ) (Y R : Fp) : Fp :=
  verdictBit (if R.val < (Y + R).val + 1 then 1 else 0) (if R.val < (Y + R - cap i).val then 1 else 0) (Y + R).val (cap i)

/-- **The values are those of the model.** On true squares and cubes the coefficients are the key of the trits. The kept stars are Γ and the
sum of the squares of its coefficients 1 to 127, the product of both bits is 1 just if the key passes its test, and t is A s₁ + s₂. -/
def KeyValues : Prop :=
  (∀ a : List Fp, a.length = 5632 → (∀ x ∈ a, x ≠ 0) → let y := tritPoints a (a.map (· ^ 2)) (a.map (· ^ 3))
    ∃ e, coefficients y = flat (fromTrits e) ∧ size (fromTrits e).1 ≤ 4 ∧ size (fromTrits e).2 ≤ 4 ∧ ∀ x : Fin 2,
      (∀ i, (trit (e (.inl i, x)) : Fp) = y[2816 * (1 - x.val) + i.val]!) ∧ ∀ i, (trit (e (.inr i, x)) : Fp) = y[2816 * (1 - x.val) + 1280 + i.val]!) ∧
  ∀ s : Pair, let Γ := (List.range 128).map (star (weighted (flat s)) (flat s)); let rest := 0 :: Γ.tail ++ List.replicate 128 0
    (∀ i : Fin 256, i.val < 128 → Γ[i.val]! = gram s i) ∧ star rest rest 0 = sideSquares (gram s) ∧
    (size s.1 ≤ 4 → size s.2 ≤ 4 → ∀ R₁ R₂, tested 0 Γ[0]! R₁ * tested 1 (star rest rest 0) R₂ = 1 ↔ KeyTest s) ∧
    ∀ A, Keygen.image A (coefficient s ·) = List.ofFn (Common.image (Fips204.toMat A) s)

/-- a b + c, lane by lane. -/
def valueOf (c : Run) (a : Factors) : List Fp := (points c a.val[0]).mapIdx fun i x => x * (points c a.val[1])[i]! + (points c a.val[2])[i]!
/-- The run c in the clear holds the values of all wires, and each kept or opened value is the value of its form. -/
structure True (l : keygen.Layout) (c : Run) : Prop where
  trits : (l.trits.val.flatMap (points c ·.1)).length = 5632 ∧
    ∀ x ∈ l.trits.val, points c x.2.1 = (points c x.1).map (· ^ 2) ∧ shown c x.2.2 = (points c x.1).map (· ^ 3)
  bits : (points c l.bits.1).length = 134 ∧ shown c l.bits.2 = (points c l.bits.1).map (· ^ 2)
  gamma : let g i := points c l.gamma.1.val[i]!; points c l.gamma.2 = (List.range 128).map fun i => star (g 0) (g 1) i + (g 2)[i]!
  spread : let g i := points c l.spread.1.val[i]!; points c l.spread.2 = [star (g 0) (g 0) 0 + (g 1)[0]!]
  levels : (∀ x ∈ l.picks.val ++ l.tests.val, points c x.2 = valueOf c x.1) ∧ shown c l.picked.2 = valueOf c l.picked.1
  verdict : let g i := (points c l.verdict.1.val[i]!)[0]!; shown c l.verdict.2 = [g 0 * g 1]
  opened : (∀ x ∈ l.masked :: l.moved.val, shown c x.2 = points c x.1) ∧
    ∀ x ∈ l.t.val, (residuesIn c.store.publics.val[x.2.val]?).map (·.val : U32 → Fq) = smalls c x.1
/-- After round d no test fails, H moves to H' as in between, and c holds all that is given. -/
def Steady (τ : Source) (p : Profile) (l : keygen.Layout) (c : Run) (d : ℕ) (H H' : Held) : Prop := ∃ x, values τ p l c H d = .ok x ∧
  H' = { x.1 with level := (keptAt l d).elim x.1.level fun w => x.1.level.take (points c w) } ∧
  (∀ g ∈ x.2, c.store.points.val[g.1.val]? = some g.2) ∧ ∀ a ∈ factorsAt l d,
    points c a.val[0] = H'.level.forms.map (·.1) ∧ points c a.val[1] = H'.level.forms.map (·.2.1) ∧ points c a.val[2] = H'.level.forms.map (·.2.2)

/-- **A run that passes has a short key that passes its test.** Its coefficients have opened under the mask, Γ is kept, and t is A s₁ + s₂. -/
def Passes : Prop := Words64 → ∀ aes all k p rid l c (H : ℕ → Held), Dealt all k → Listed p → Serves all.terms p → Keygen.Sized p l → True l c →
  let τ := ofMove aes all rid
  H 0 = ⟨0, [], ⟨9, []⟩⟩ → (∀ d ≤ 14, Steady (atZero τ (if d = 14 then q else P)) p l c d (H d) (H (d + 1))) →
  ∃ s : Pair, size s.1 ≤ 4 ∧ size s.2 ≤ 4 ∧ KeyTest s ∧ (∀ i : Fin 256, i.val < 128 → (points c l.gamma.2)[i.val]! = gram s i) ∧
    (∀ i < 2816, (H 15).opened i = MoulinTables.unwrapped (coefficient s i + (∑ a ∈ τ.giving 0, τ.moving i a : ℕ))) ∧
    ∃ A ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (rhoIn c.store.publics.val l),
      (tIn c.store.publics.val l).map (· : ℕ → Fq) = List.ofFn (Common.image (Fips204.toMat A) s)

/-- **The shares hold the key.** Let each coefficient of a short key s have opened under the mask, and let the points γ j share Γ. Then the
stored points share s₁ in each lane, s in each slot, and g₀ Γ. -/
def KeyHeld : Prop := ∀ aes all k p rid (s : Pair) (h : ℕ → Held) γ Γ (fresh : ℕ → Bytes) (sh : ℕ → key.Share),
  Dealt all k → Listed p → Serves all.terms p → size s.1 ≤ 4 → size s.2 ≤ 4 → OverP p γ Γ → let τ := ofMove aes all rid
  (∀ j < p.n.val, (sh j).group.profile = p ∧ IsShare (ofMove aes (k j) rid) (h j) (γ j) (k j) (fresh j) (sh j) ∧
    ∀ i < 2816, (h j).opened i = MoulinTables.unwrapped (coefficient s i + (∑ a ∈ τ.giving 0, τ.moving i a : ℕ))) →
  (∀ l < lanes p, ∀ i, Shares pointQ (-(l + 1 : ℕ)) p.f.val (everyone p) (fun j => lanePoints (sh j) l i) (s.1 i)) ∧
  (∀ l < p.slots.val, ∀ i < 2816, let m := deg p; let w := heldBits p
    Shares (pointG m w) (inG m w (slotAt p l)) p.f.val (everyone p) (fun j => laneG m w 2816 ((sh j).ring.val[l]!).val i) (coefficient s i)) ∧
  ∀ i < 128, SharesN pointP 0 p.f.val (everyone p) (fun j => (nats (sh j).gamma.val)[i]!) (Γ[i]! * (rowOf p).gain)

end Refine.Frazil.Honest
