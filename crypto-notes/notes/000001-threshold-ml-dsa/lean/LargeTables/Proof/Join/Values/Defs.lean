import LargeTables.Proof.Join.Plan
import LargeTables.Proof.Rings.Fill

/-! # What the four programs compute: starts, bits, and the values that they give -/
noncomputable section
namespace LargeTables
open Common Finset Function Classical SeedEngine

namespace Setting.Program
variable {G : Setting} (P : G.Program)
/-- The rules apart from the layout of the check. -/
structure Sane : Prop where
  depth : 2 ≤ P.depth
  wires : ∀ ρ (x : G.Wire ρ), P.WireOk x
  values : ∀ ρ v u, P.value ρ v = some u → P.ValueOk v u
  covers : ∀ ρ t r φ, P.cover ρ t = some (r, φ) → ρ ∈ P.rings ∧ 2 ≤ r ∧ r ≤ P.depth ∧ ∀ a ∈ φ, P.Reads r ∅ a
  lifts : ∀ ρ l u, P.lift ρ l = some u → ρ ∈ P.rings ∧ G.bit ∈ P.rings ∧ 1 ≤ u.m ∧ u.m ≤ (G.down ρ l).n ∧ 2 ≤ u.round ∧ u.round ≤ P.depth ∧
    ∀ φ ∈ u.form, ∀ a ∈ φ, P.Reads u.round univ a
/-- Sources and masks lie in their domains, and public wires hold their values. -/
def Begins (w : G.Vals) : Prop :=
  (∀ ρ x, P.slice (.prog x) ≠ 0 → w.1 ρ x ∈ (P.shape ρ x).domain) ∧ ∀ ρ x y, P.role ρ x = .known y → w.1 ρ x = y
/-- The values at the end. -/
abbrev last (w : G.Vals) : G.Vals := P.run w P.depth
end Setting.Program

namespace Run.Over
open Setting Frame
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p} (w : F.setting.Vals)
/-- A slot and a lane of bits. -/
abbrev Spot (F : Frame p) := F.σ × F.bits.Lane
/-- The bit of a wire, and of a lifted source, in a slot and a lane. -/
def bitAt (x : F.BitWire) (a : Spot F) : Bit := (F.bits.out (w.1 .bit x a.1) a.2).val
def liftAt (ρ : Rg) (l : F.Lifts ρ) (a : Spot F) : Bit := (w.2 ρ l a.1 a.2).val
def wideBits (i : F.Set') (e : Fin (5 * 256)) (a : Spot F) : Option (Fin F.wide.drawn) → Bit
  | none => liftAt w .short (.sign i (.inl e)) a | some b => bitAt w (.wideIn i e b) a
def narrowBits (i : F.Set') (e : Fin (6 * 256)) (a : Spot F) : Option (Fin F.narrow.drawn) → Bit
  | none => liftAt w .short (.sign i (.inr e)) a | some b => bitAt w (.narrowIn i e b) a
/-- The nonce in a slot and lane of a set. -/
def nonceAt (i : F.Set') (a : Spot F) : Pair := (fun e => F.wide.value (wideBits w i e a), fun e => F.narrow.value (narrowBits w i e a))
/-- x₁ and 2 x₂. -/
def doubled (x : Pair) : Entry → ℤ := Sum.elim x.1 fun k => 2 * x.2 k
theorem number_lt {n : ℕ} (b : Fin n → Bit) : number b < 2 ^ n := by
  induction n with
  | zero => simp [MoulinCores.Circuits.number]
  | succ n ih =>
    have h := ih fun i => b i.castSucc
    have : (b (Fin.last n)).val ≤ 1 := Nat.lt_succ_iff.1 (ZMod.val_lt _)
    simp only [MoulinCores.Circuits.number, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last] at h ⊢
    nlinarith [pow_succ 2 n, Nat.mul_le_mul_left (2 ^ n) this]
/-- The kit in a slot and lane of a set. -/
def kitAt (i : F.Set') (a : Spot F) : Kit :=
  ⟨(number fun b => liftAt w .long (.o i b) a : ℕ), ⟨number fun b => liftAt w .long (.dither i b) a, number_lt _⟩, F.kit.coin fun b => bitAt w (.coinIn i b) a⟩
/-- s + 4 in a slot and lane of a packed wire, the secret, and R in a slot and lane. -/
def drawnAt (t : F.Keys) (a : Spot F) : ℕ := F.key.value fun b => bitAt w (.keyIn t b) a
def secretOf : Pair := (fun i => (drawnAt w (F.keyAt (.inl i)).1 (F.keyAt (.inl i)).2 : ℤ) - 4, fun i => (drawnAt w (F.keyAt (.inr i)).1 (F.keyAt (.inr i)).2 : ℤ) - 4)
def maskOf (a : Spot F) : ℕ := number fun b => liftAt w .long (.mask b) a
/-- The copy s' modulo q. -/
def copyOf (o : F.Opened) (e : Entry) : Fq :=
  (o.value (F.keyAt e).1 (F.keyAt e).2.1 (F.keyAt e).2.2 : Fq) - 4 - F.toQ (w.1 .res (.r (F.keyAt e).1 (F.keyAt e).2.2) (F.keyAt e).2.1)
/-- The two comparisons of R with the public numbers of D_i. -/
def compared (o : F.Opened) (i : Bool) (R : ℕ) : Bit := (if R < o.bound i false % 2 ^ 64 then 1 else 0) + if R < o.bound i true then 1 else 0
end Run.Over
end LargeTables
