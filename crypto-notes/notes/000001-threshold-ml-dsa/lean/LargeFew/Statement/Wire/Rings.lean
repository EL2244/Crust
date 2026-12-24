import LargeFew.Statement.Signers
import LargeFew.Statement.Guesses
import OutsideTables.Statement.Wire.Rings

/-! # Frazil for large groups with few signers, on messages: rings, wires and rows

After a pass each helper holds points of the outputs of a batch and of the key. The values in the slots and the points of the f holders C⁺ fix all points of a
wire, and the adversary names those of C⁺. This file defines the rings, the wires, the rows that are handed over and the terms that signers form.

* The adversary also names all digits of U_k and Γ̂_k that no place reads. The wide wires of proofs/tables-large-alone.md have uniform digits plus a known
  shift, which the adversary can draw itself.
* Γ has 256 values, as in LargeTables. There are rows for 256 wires U_k and Γ̂_k, and only the first
  ⌈256/w⌉ are read.
* Factors are indexed by their signer l ∈ S. Rows for β⁰ are sent also for lists of one position.
* The values W, e and e' are the first two parts of Parts, and the sums for ξ_l, σ⁰_l and σ¹_l the last two. The streams r_aj are Table.streams, and d_a is Handed.terms.
* The points of verdict bits lie in K, which covers the case in which the named ones lie in a smaller field. -/
noncomputable section
namespace LargeFew.Wire
open Common Common.Negacyclic SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinTables (Name Position Short product gram)
open LargeTables (Long Kit Split gain index)
open OutsideTables.Wire (Grid)

/-- The point of a on the polynomial of degree under #U + #B with the values m at the slots in U and the points y on B. -/
def through {H σ F V : Type} [CommRing F] [AddCommGroup V] [Module F V] (G : Grid H σ F) (U : Finset σ) (B : Finset H) (m : σ → V) (y : H → V) (a : H) : V :=
  let x := Sum.elim G.slots.x G.pts.x; let T := U.disjSum B
  ∑ u ∈ T, (∏ u' ∈ T.erase u, (G.pts.x a - x u') * Ring.inverse (x u - x u')) • Sum.elim m y u

/-- A row belongs to a wire or to a product of two wires. The indexes g and o are those of a group and of a wire of kits. The messages for y count as rows. -/
inductive Line (p : Profile) (κ : ℕ)
  | u (g : Fin p.most) (k : Fin 256) | keyU (g o : Fin p.most) (k : Fin 256) | gram (k : Fin 256) | keyGram (o : Fin p.most) (k : Fin 256)
  | rho (o : Fin p.most) | key (o : Fin p.most) | screen (o : Fin p.most) | keyRho (o : Fin p.most)
  | factor (o : Fin p.most) (l : p.Signer) | factorScreen (o : Fin p.most) (l : p.Signer)
  | screen₂ (o : Fin p.most) | keyBit (o : Fin p.most) (j : Fin 128)
  | factor₂ (o : Fin p.most) (l : p.Signer) (b : Bool) | factorScreen₂ (o : Fin p.most) (l : p.Signer) (b : Bool)
  | s₁ (i : Fin (5 * 256)) | noise (g : Fin p.most) (s : Fin κ)
instance (p : Profile) (κ : ℕ) : Fintype (Line p κ) := Fintype.ofEquiv _ (proxy_equiv% (Line p κ))

/-- The rings of a profile. P is R = GR(2^(64 + s), w), with the basis θ and its dual under the trace. V is GR(2^(17 + s), w) as a module over P, with the map up for
y ↦ 2^47 y, its coordinates out modulo 2^17 and the elements inn of its dual basis. The number κ is the largest number of slots. -/
structure Rings (p : Profile) where
  (w s g κ : ℕ) [digit : NeZero w] (wide : Wide w s) (θ dual : Fin w → wide.P)
  V : Type
  [groupV : AddCommGroup V] [finV : Fintype V] [modV : Module wide.P V]
  (up : V →ₗ[wide.P] wide.P) (out : V →+ Fin w → Short) (inn : Fin w → V)
  K : Type
  [fieldK : Field K] [finK : Fintype K] [two : CharP K 2]
  (gridP : Grid p.Helper (Fin κ) wide.P) (gridK : Grid p.Helper (Fin κ) K) (gridQ : Grid p.Helper Unit Fq)
  /-- The senders of a row, by a rule on the request. -/
  senders : p.Req → Line p κ → Finset p.Helper
  /-- What a request for steps 2 to 4 tells, by position: W*, and e* with e'*. -/
  form : p.Said ≃ (Fin 16 → wide.P) × (Fin 16 → wide.P × K)
attribute [instance] Rings.digit Rings.groupV Rings.finV Rings.modV Rings.fieldK Rings.finK Rings.two

variable {p : Profile} (R : Rings p)
abbrev Rings.P := R.wide.P
abbrev Slot := Fin R.κ
abbrev Row := Line p R.κ
variable {R} in
abbrev Line.Val : Row R → Type
  | u .. | keyU .. => R.V | screen₂ _ | keyBit .. | factor₂ .. | factorScreen₂ .. => R.K | s₁ _ => Fq | noise .. => Vec 5 Fq | _ => R.P
instance (z : Row R) : AddCommGroup z.Val := match z with
  | .u .. | .keyU .. | .gram _ | .keyGram .. | .rho _ | .key _ | .screen _ | .keyRho _ | .factor .. | .factorScreen .. | .screen₂ _ | .keyBit ..
  | .factor₂ .. | .factorScreen₂ .. | .s₁ _ | .noise .. => inferInstance
instance (z : Row R) : Fintype z.Val := match z with
  | .u .. | .keyU .. | .gram _ | .keyGram .. | .rho _ | .key _ | .screen _ | .keyRho _ | .factor .. | .factorScreen .. | .screen₂ _ | .keyBit ..
  | .factor₂ .. | .factorScreen₂ .. | .s₁ _ | .noise .. => inferInstance
/-- One value for each row. -/
abbrev Rows := (z : Row R) → z.Val
variable {R}
namespace Line
/-- The request asks for this row. -/
def Used (x : p.Req) : Row R → Prop
  | u g _ => g ∈ x.groups | keyU g o _ => (g, o) ∈ x.pairs | gram _ | s₁ _ => True | noise g s => g ∈ x.groups ∧ s.val < x.slots
  | keyGram o _ | rho o | key o | screen o | keyRho o | screen₂ o | keyBit o _ => o ∈ x.wires
  | factor o l | factorScreen o l | factor₂ o l _ | factorScreen₂ o l _ => o ∈ x.wires ∧ l ∈ x.signers
/-- The number of senders: f' + 1 for a wire, 2f' + 1 for a product and f + 1 for a stored wire, with f' = f + κ - 1. -/
def need (κ : ℕ) : Row R → ℕ
  | keyU .. | keyGram .. | keyRho _ | factorScreen .. | keyBit .. | factorScreen₂ .. => 2 * p.f + 2 * κ - 1 | s₁ _ => p.f + 1 | noise .. => 0 | _ => p.f + κ
/-- The senders. Those of a message for y are the makers in R₁. -/
def senders (x : p.Req) : Row R → Finset p.Helper
  | noise g s => ({t | t.val < p.T₁} : Finset (Fin p.T₂)).image (p.maker x (nameOf x.attempts g s))
  | z => R.senders x z
/-- L_(a,s) y, with weights over the senders O. -/
def weight (O : Finset p.Helper) (a : p.Helper) (s : Slot R) : (z : Row R) → z.Val → z.Val
  | u .., y | keyU .., y => R.gridP.pts.weight (R.gridP.slots.x s) O a • y
  | gram _, y | keyGram .., y | rho _, y | key _, y | screen _, y | keyRho _, y | factor .., y | factorScreen .., y =>
    R.gridP.pts.weight (R.gridP.slots.x s) O a * y
  | screen₂ _, y | keyBit .., y | factor₂ .., y | factorScreen₂ .., y => R.gridK.pts.weight (R.gridK.slots.x s) O a * y
  | s₁ _, y => R.gridQ.pts.weight (R.gridQ.slots.x ()) O a * y
  | noise .., y => y
end Line
/-- The rows that a sends under the request x. All others are zero. -/
def sentBy (x : p.Req) (a : p.Helper) (r : Rows R) : Rows R := fun z => if z.Used x ∧ a ∈ z.senders x then r z else 0
/-- The weighed sums at the slot s, over the senders outside E. -/
def weigh (x : p.Req) (E : Finset p.Helper) (r : p.Helper → Rows R) (s : Slot R) : Rows R := fun z =>
  if z.Used x then ∑ a ∈ z.senders x \ E, z.weight (z.senders x) a s (r a z) else 0

variable (R) in
/-- The premises on the profile and the rings. -/
structure Rings.Ok : Prop where
  slots : ∀ M κ, p.admits M κ → 1 ≤ κ ∧ κ ≤ R.κ
  /-- Senders and makers are members of L, in the numbers of Line.need or more. -/
  senders : ∀ x, Sized x → ∀ z : Row R, z.need x.slots ≤ #(z.senders x) ∧ z.senders x ⊆ x.helpers
  makers : ∀ x, Sized x → ∀ a t, p.maker x a t ∈ x.helpers
  apart : R.gridP.Apart ∧ R.gridK.Apart ∧ R.gridQ.Apart
  dual : R.θ 0 = 1 ∧ ∀ b b', R.wide.tr (R.θ b * R.dual b') = if b = b' then 1 else 0
  up : (∀ b, R.out (R.inn b) = Pi.single b 1) ∧ ∀ y b, R.wide.number (R.θ b * R.up y) = 2 ^ 47 * (R.out y b).val
  /-- Keys have 256 bits or more. Section 1 of proofs/tables-large-alone.md takes w (s + 1) ≥ 325. -/
  large : 2 ^ 256 ≤ Fintype.card R.K ∧ 256 ≤ R.w * (R.s + 1)
  cut : p.T < 2 ^ R.g ∧ R.g ≤ 63
  /-- The panels exceed f'. The proof does not read this, since centres are ideal. -/
  panels : ∀ M κ, p.admits M κ → p.f + κ ≤ p.T₁

/-! ## Wires -/
variable (R) in
/-- What a batch draws for a kit beside ρ and the verdict bits: an element that fills ρ̂, then λ, a and the factors, and λ', a' and the factors in K. -/
abbrev Guards := (R.P × R.P × R.P × (p.Signer → R.P)) × R.K × R.K × (p.Signer → Bool → R.K)
variable (R) in
/-- The points that one helper holds, or the values in one slot. In kit, ρ̂ stands first. -/
structure Wires where
  (u : Fin p.most → Fin 256 → R.V := 0) (gram : Fin 256 → R.P := 0) (kit : Fin p.most → Guards R := 0) (bit : Fin p.most → Fin 128 → R.K := 0)
  s₁ : Vec 5 Fq := 0
variable (R) in
/-- What the adversary names for a request: the points of C⁺, the digits of U_k and Γ̂_k that no place reads, and the shares of the makers. -/
structure Named where (points : p.Helper → Wires R) (above : Slot R → Wires R) (split : Name → Split p.makers)
/-- The element y, with its number put right. It is uniform among the elements with the number D if y is uniform. -/
def withNumber (y : R.P) (D : Long) : R.P := y + (D - R.wide.number y).val • R.dual 0
/-- The values of wire k: number w k + b lies in coordinate b. -/
def inWire {A : Type} [AddCommMonoid A] (k : Fin 256) (put : Fin 256 → Fin R.w → A) : A := ∑ i : Fin 256 with i.val / R.w = k.val, put i (.ofNat R.w i)
/-- The values in the slot s, for the key, the nonces X, the kits Y and the guards G. -/
def truth (x : p.Req) (ν : Named R) (key : Pair) (X : Name → Pair) (Y : Name → Kit) (G : Fin p.most → Slot R → Guards R) (s : Slot R) : Wires R where
  u g k := let y := (ν.above s).u g k; y + inWire k fun i b => ((product (X (nameOf x.attempts g s)) key i : Short) - R.out y b).val • R.inn b
  gram k := let y := (ν.above s).gram k; y + inWire k fun i b => ((gram key i : Long) - R.wide.number (R.θ b * y)).val • R.dual b
  kit o := let y := G o s; ((withNumber y.1.1 (Y (nameOf x.kits o s)).mask, y.1.2), y.2)
  bit o j := if (Y (nameOf x.kits o s)).Passes j.val then 1 else 0
  s₁ := modq key.1
namespace Wires
/-- The points of a, from the values m in κ slots and the points y of C⁺. The key s₁ lies on single wires. -/
def fill (C' : Finset p.Helper) (κ : ℕ) (m : Slot R → Wires R) (s₁ : Vec 5 Fq) (y : p.Helper → Wires R) (a : p.Helper) : Wires R :=
  let U : Finset (Slot R) := {s | s.val < κ}
  { u := through R.gridP U C' (m · |>.u) (y · |>.u) a, gram := through R.gridP U C' (m · |>.gram) (y · |>.gram) a
    kit o := (through R.gridP U C' (fun s => ((m s).kit o).1) (fun l => ((y l).kit o).1) a, through R.gridK U C' (fun s => ((m s).kit o).2) (fun l => ((y l).kit o).2) a)
    bit := through R.gridK U C' (m · |>.bit) (y · |>.bit) a, s₁ := through R.gridQ univ C' (fun _ => s₁) (y · |>.s₁) a }
/-- The value of each row before its streams, with the noise y. Products are formed here. -/
def rows (m : Wires R) (y : Fin p.most → Slot R → Vec 5 Fq) : Rows R
  | .u g k => m.u g k | .keyU g o k => (m.kit o).1.2.1 • m.u g k | .gram k => m.gram k | .keyGram o k => (m.kit o).1.2.1 * m.gram k
  | .rho o => (m.kit o).1.1 | .key o => (m.kit o).1.2.1 | .screen o => (m.kit o).1.2.2.1 | .keyRho o => (m.kit o).1.2.1 * (m.kit o).1.1
  | .factor o l => (m.kit o).1.2.2.2 l | .factorScreen o l => (m.kit o).1.2.2.2 l * (m.kit o).1.2.2.1
  | .screen₂ o => (m.kit o).2.2.1 | .keyBit o j => (m.kit o).2.1 * m.bit o j | .factor₂ o l b => (m.kit o).2.2.2 l b
  | .factorScreen₂ o l b => (m.kit o).2.2.2 l b * ((m.kit o).2.2.1 + if b then (m.kit o).2.1 else 0)
  | .s₁ i => m.s₁ i | .noise g s => y g s
end Wires

/-! ## Terms -/
/-- The view after the first t requests. -/
def upTo (v : View p) (t : ℕ) : View p := { v with steps := v.steps.take t }
/-- The view before the last request. -/
def before (v : View p) : View p := { v with steps := v.steps.dropLast }
/-- The positions that the last message masks, opens and answers. -/
def Masks (v : View p) (i : ℕ) : Prop := v.told.length ≤ i ∧ i < v.picks.length
def Opens (v : View p) (i : ℕ) : Prop := v.answered ≤ i ∧ i < v.told.length
def Answers (v : View p) (i : ℕ) : Prop := (before v).answered ≤ i ∧ i < v.answered
/-- The view on which the body of position i was sent. -/
def home (v : View p) (i : ℕ) : View p := upTo v #{t ∈ range (v.steps.length + 1) | (upTo v t).answered ≤ i}
def chal (v : View p) (i : ℕ) : Chal := (v.picks[i]?.map (·.chal)).getD 0
variable (R) in
/-- What the last request told. -/
def said (v : View p) : (Fin 16 → R.P) × (Fin 16 → R.P × R.K) := (v.steps.getLast?.map fun t => R.form t.said).getD 0
/-- f on the shares in the slot of position i, with its group, wire and slot. -/
def atPlace {A : Type} [Zero A] (σ : Slot R → Rows R) (l : Listing p) (i : ℕ) (f : Rows R → Fin p.most → Fin p.most → Slot R → A) : A :=
  let a := (l.at i).attempt.unpair.2.unpair; let o := (l.at i).kit.unpair.2.unpair.1
  if h : a.1 < p.most ∧ o < p.most ∧ a.2 < R.κ then f (σ ⟨_, h.2.2⟩) ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩ else 0
/-- ∑ η_k y_k, for the weights c of the values. -/
def along {A : Type} [AddCommGroup A] [Module R.P A] (c : Chal) (y : Fin 256 → A) : A :=
  ∑ i : Fin 256, (c i * R.θ (.ofNat R.w i)) • y ⟨i.val / R.w, (Nat.div_le_self ..).trans_lt i.2⟩
/-- 2^47 ∑ η_k U_k + g' ∑ η'_k Γ̂_k + ρ̂. -/
def masked (c : Chal) (u : Fin 256 → R.V) (Γ : Fin 256 → R.P) (ρ : R.P) : R.P := R.up (along (R := R) c u) + gain * along (R := R) (mul c (conj c)) Γ + ρ
variable (R) in
/-- The values of one message, by position or owner: W, then e and e', then the sum for ξ_l in A, then those for σ⁰_l and σ¹_l. -/
abbrev Parts (A : Type) := (Fin 16 → R.P) × (Fin 16 → R.P × R.K) × (p.Signer → A) × (Fin 16 → p.Signer → Bool → R.K)
variable (R) in
/-- The digits from 63 - g on. -/
abbrev Cut := Fin R.w → ZMod (2 ^ (R.s + 1 + R.g))
def cut (y : R.P) : Cut R := fun b => ((R.wide.digits.repr y b).val / 2 ^ (63 - R.g) : ℕ)
/-- The entries that the last message on v holds. All others are zero. -/
def only {A : Type} [Zero A] (v : View p) (m : Parts R A) : Parts R A :=
  (fun i => if Masks v i then m.1 i else 0, fun i => if Opens v i then m.2.1 i else 0,
    fun l => if l ∈ v.list.signers ∧ ∃ i, Answers v i then m.2.2.1 l else 0,
    fun i l b => if Answers v i ∧ l ∈ v.list.signers ∧ (b ∨ p.chain) then m.2.2.2 i l b else 0)
/-- The terms of steps 2 to 4 on the shares σ, before keys, the cut and pads. They are additive in σ. -/
def terms (σ : Slot R → Rows R) (v : View p) : Parts R R.P := let y := said R v; let at' {A : Type} [Zero A] := atPlace (A := A) σ v.list
  only v (fun i => at' i fun r g o _ => masked (chal v i) (r <| .u g ·) (r <| .gram ·) (r (.rho o)),
    fun i => at' i fun r g o _ => (masked (chal v i) (r <| .keyU g o ·) (r <| .keyGram o ·) (r (.keyRho o)) - y.1 i * r (.key o) - r (.screen o),
      r (.keyBit o (.ofNat 128 (index (R.wide.number (y.1 i)) % 128).toNat)) + r (.screen₂ o)),
    fun l => ∑ i : Fin 16, if Answers v i then at' i fun r _ o _ => r (.factor o l) * (y.2 i).1 + r (.factorScreen o l) else 0,
    fun i l b => at' i fun r _ o _ => r (.factor₂ o l b) * (y.2 i).2 + r (.factorScreen₂ o l b))
/-- The term of step 5: c s₁ + ∑ r_aj. -/
def response (σ : Slot R → Rows R) (v : View p) (i : ℕ) : Vec 5 Fq := atPlace σ v.list i fun r g _ s =>
  let s₁ : Vec 5 Fq := (r <| .s₁ ·); let z : Vec 5 Fq := scale (chal v i) s₁; z + r (.noise g s)

end LargeFew.Wire
