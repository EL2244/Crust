import Ml87.Glaze.Groups.Statement.Engine
-- A copy of `Ml87.Glaze.Joined.Proof.Engine.Defs` for keys on small groups.
/-! # The pool in a session of the engine: the parts of lemma A5 -/
noncomputable section
namespace Glaze.Game.Joined.OnEngine
open Common hiding Vec
open Function Classical Sign Fresh
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Cell Results Setup Var Heard)

/-- The value of a formula on the values `σ` of all cells. -/
def ev (σ : Var → Fp) : Form →ₗ[Fp] Fp where
  toFun f := f.on σ + f.2
  map_add' f g := by
    show ∑ v, (f.1 v + g.1 v) * σ v + (f.2 + g.2) = ∑ v, f.1 v * σ v + f.2 + (∑ v, g.1 v * σ v + g.2)
    simp only [add_mul, sum_add_distrib]; ring
  map_smul' c f := by
    show ∑ v, (c * f.1 v) * σ v + c * f.2 = c * (∑ v, f.1 v * σ v + f.2)
    simp only [mul_add, mul_sum, mul_assoc]
theorem ev_apply (σ : Var → Fp) (f : Form) : ev σ f = f.on σ + f.2 := rfl
theorem ev_const (σ : Var → Fp) : ev σ 1 = 1 := by
  show ∑ v, (0 : Fp) * σ v + 1 = 1
  simp
theorem ev_one (σ : Var → Fp) (v : Var) : ev σ (Moulin.Engine.one v) = σ v := by
  show ∑ v', (Pi.single v (1 : Fp) : Var → Fp) v' * σ v' + 0 = σ v
  simp [Pi.single_apply]

/-- The field of the engine is the field of scores. -/
def toScore : Fp ≃+* Score := ZMod.ringEquivCongr (by norm_num)
theorem down_eq (x : Fp) : down x = toScore x := by
  rw [down, ← ZMod.ringEquivCongr_val (show Moulin.P = prime by norm_num) x, ZMod.natCast_zmod_val]; rfl
theorem up_eq (x : Score) : up x = toScore.symm x := by
  obtain ⟨y, rfl⟩ := toScore.surjective x
  rw [up, RingEquiv.symm_apply_apply, toScore, ZMod.ringEquivCongr_val, ZMod.natCast_zmod_val]
theorem down_up (x : Score) : down (up x) = x := by rw [down_eq, up_eq, RingEquiv.apply_symm_apply]
theorem up_down (x : Fp) : up (down x) = x := by rw [down_eq, up_eq, RingEquiv.symm_apply_apply]

/-- The values that a coin holds. -/
def Fresh.Used (n : ℕ) (w : Bool) : Fresh → Prop
  | source s => s ∈ signs n w
  | twin (bit i) j => i + 2 < n ∧ j = 0
  | twin (index i) j => (i = 2 ∨ i = 3) ∧ j = 0 ∨ (i = 4 ∨ i = 5) ∧ j ≤ 2 + 2 * w.toNat ∨ i = 6 ∧ w.toNat = 1 ∧ j < 4
  | mask => True
/-- Two values of one unit whose ciphertexts are a pair of their group. -/
def Paired (n : ℕ) (w : Bool) (x y : Fresh) : Prop := x.Used n w ∧ y.Used n w ∧ (x.unit n).1 = (y.unit n).1 ∧ (x.unit n).2.1 = (y.unit n).2.1 ∧
  ((x.unit n).2.2, (y.unit n).2.2) ∈ (x.unit n).1.pairs w
/-- The value masks an opening of round `s`. -/
def Masks (n : ℕ) (w : Bool) (s : ℕ) (m : Fresh) : Prop := s < max (n - 2) (4 + w.toNat) ∧ m ∈ opens n w s
/-- The value masks no opening from round `s` on, and no link. -/
def Prior (n : ℕ) (w : Bool) (s : ℕ) (y : Fresh) : Prop := y.Used n w ∧ y ≠ mask ∧ ∀ s', Masks n w s' y → s' < s
/-- The formula that opens under the twin `y.1` of coin `y.2`, and the list of a round. -/
def Request.opened (r : Request) (cells : Fin 192 → Cell → Fp) (t : Fresh × ℕ → Fp) (y : Fresh × ℕ) : Form :=
  (r.wires cells t y.2).carried r.n r.far r.w y.1 - (r.wires cells t y.2).x y.1
def Request.round (r : Request) (s : ℕ) : List (Fresh × ℕ) := opens r.n r.w s ×ˢ List.range r.A
/-- The bits of a coin: those of the chain and those of the index of the comb. -/
abbrev Free (n : ℕ) (w : Bool) := (Fin n → Bool) × (Fin (6 + w.toNat) → Bool)
/-- The coin from its bits. -/
def coinOf (n : ℕ) (far : ℤ) (w : Bool) (z : Free n w) : Score :=
  let K := ((List.ofFn z.1).takeWhile id).length; let J := ∑ i, if z.2 i then 2 ^ i.val else 0
  ((if K < n then (K : ℤ) * (3 * 2 ^ 37) else far) + ((if w then combIntegers else shortComb).getD J 0 : ℕ) : ℤ)

end Glaze.Game.Joined.OnEngine
