import Refine.OutsideTables.Statement.Values
import Rust.OutsideTables.Funs.View
/-! # The linear forms of the steps, and the digests of a list

Section 5 of specs/outside-tables.md. A signer reads the forms on its shares, and the coordinator on its sums of rows. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both Enrolled)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Chosen IsPick firstCell challengeBytes)
open _root_.MoulinCores (Chal)
open _root_.MoulinTables.Two (weigh)

/-- The values of an enrolment: s₁, the wires g₀Γ, λ and λ', and the products λ g₀Γ by coefficient of Γ. -/
structure Keyed where
  s₁ : ℕ → Fq
  (wires products : Vals)
def HasKey (x : Enrolled) (v : Keyed) : Prop := Holds 1280 x.s1.val v.s₁ ∧ Has (132, 1) x.wires v.wires ∧ Has (512, 0) x.products v.products

section
variable (p : Profile) (c : Chal) (key : Keyed)
/-- T(c) on coordinate i of values with w coordinates. -/
def tested (u g : ℕ → Fp) (w i : ℕ) : Fp := weigh c (fun k => u (w * k + i)) fun k => g (w * k + i)
/-- T(c) + r̂. -/
def maskForm (u : ℕ → Fp) (wires : Vals) : Fp := tested c u key.wires.1 1 0 + wires.1 0
/-- λ (T(c) + r̂ - D) - a^P and λ' (1 + b_j₀) + a². -/
def openForm (D : ℕ) (lu : ℕ → Fp) (wires products : Vals) : Vals :=
  (fun i => tested c lu key.products.1 4 i + products.1 i - D * key.wires.1 (128 + i) - wires.1 (1 + i),
    fun _ => key.wires.2 0 + products.2 (2 * keepers p + firstCell p.inner D) + wires.2 0)
/-- f^P ∘ (e^P + a^P) for each place, and then f^b e² plus product 2k + b. -/
def answerForm (e wires products : Vals) : Vals :=
  (fun i => circ (fun k => wires.1 (5 + 8 * (i / 6) + k)) e.1 (i % 6) + products.1 (4 + i), fun i => wires.2 (1 + i) * e.2 0 + products.2 i)
/-- c s₁. -/
def scaledBy (s₁ : ℕ → Fq) (i : ℕ) : Fq := if h : i < 5 * 256 then Common.scale c (fun k : Fin (5 * 256) => s₁ k) ⟨i, h⟩ else 0
end

/-! ## Digests -/
def attemptDigest (x : Item) (w : Bytes) : Bytes := digest "frazil-outside/attempt" (x.title ++ w)
/-- d₁, from the commitments of the coin, and from d_α and the kit of each position. -/
def listDigest (rec : Bytes) (S : ℕ) (μ : Bytes) (coin : Item) (sealed : Bytes) (l : List (Bytes × Item)) : Bytes :=
  digest "frazil-outside/list" (rec ++ le 8 S ++ μ ++ coin.title ++ sealed ++ le 1 l.length ++ l.flatMap fun x => x.1 ++ x.2.title)
def maskDigest (d₁ : Bytes) (i : ℕ) (x : Chosen) : Bytes := digest "frazil-outside/mask" (d₁ ++ le 1 i ++ challengeBytes x.pick)
def toldDigest (kind : ℕ) (d value : Bytes) : Bytes := digest "frazil-outside/told" (le 1 kind ++ d ++ value)

/-- Pick at position i on the commitment w, with the shift from κ and d₁. -/
def pickAt (g : frazil.key.Group) (μ κ d₁ : Bytes) (i : ℕ) (w : Moulin.Digits) : Option (Option Chosen) :=
  (Frazil.shiftOf κ d₁ i).map (Frazil.chosen (Frazil.matrix g) μ w)
/-- μ for a context and a message. -/
def muOf (g : frazil.key.Group) (ctx M : Bytes) : Bytes :=
  Fips204.real.h (bytes g.tr.val ++ (le 1 0 ++ le 1 ctx.length ++ ctx ++ M)) 64

/-! ## Claims -/
/-- A pick with an admitted challenge of 49 signs or fewer. -/
def Picked (r : moulin_core.pick.Pick) (x : Chosen) : Prop := IsPick r x ∧ MoulinTables.Fit x.pick.c
/-- The array holds the wires and the products of a kit. -/
def HasKit (p : Profile) (a : Array Both 2#usize) (v : Vals × Vals) : Prop :=
  ∃ x y, a.val = [x, y] ∧ Has (wireLens p) x v.1 ∧ Has (productLens p) y v.2

/-- **The forms.** -/
def Forms : Prop := Words64 → ∀ p, Row p →
  (∀ e v kit y, Has (4, 1) e v → HasKit p kit y → forms.answer p e kit ⦃ (Has (6 * keepers p, 2 * keepers p) · (answerForm v y.1 y.2)) ⦄) ∧
  ∀ r x, Picked r x → let c := x.pick.c
  (∀ key v (u : Slice U64) û, HasKey key v →
    (∀ w y, Holds 256 u.val û → Has (wireLens p) w y → forms.mask r u key w ⦃ z => z.val = (maskForm c v û y).val ⦄) ∧
    ∀ (D : U64) kit y, D.val < P → Holds 1024 u.val û → HasKit p kit y →
      forms.open p r D u key kit ⦃ (Has (4, 1) · (openForm p c v D.val û y.1 y.2)) ⦄) ∧
  ∀ (s z : Slice U32) s₁ v, Holds 1280 s.val s₁ → Holds 1280 z.val v → forms.respond r s z ⦃ (Holds 1280 ·.val (v + scaledBy c s₁)) ⦄

/-- **Digests,** for lists under 2^32 positions and strings under 2^32 bytes. -/
def Digests : Prop := Words64 →
  (∀ x (w : Slice U8), view.attempt x w ⦃ r => bytes r.val = attemptDigest (item x) (bytes w.val) ⦄) ∧
  (∀ g (S : U64) (μ : Digest) coin (b : Slice U8) (l : Slice (Digest × view.Name)), l.val.length < 2 ^ 32 → view.list g (S, μ) (coin, b) l ⦃ r =>
    bytes r.val = listDigest (bytes g.«name».val) S.val (bytes μ.val) (item coin) (bytes b.val) (l.val.map fun x => (bytes x.1.val, item x.2)) ⦄) ∧
  (∀ g x (b : Slice U8), b.val.length < 2 ^ 32 → view.coin g x b ⦃ r => bytes r.val = bytes g.kid.val ++ (item x).title ++ bytes b.val ⦄) ∧
  ∀ d : Digest, (∀ (i : Usize) r x, IsPick r x → view.masked d i r ⦃ y => bytes y.val = maskDigest (bytes d.val) i.val x ⦄) ∧
    ∀ (kind : U8) (b : Slice U8), view.told kind d b ⦃ y => bytes y.val = toldDigest kind.val (bytes d.val) (bytes b.val) ⦄

end Refine.OutsideTables
