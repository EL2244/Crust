import Ml87.Glaze.Centred.Game.Statement.Engine
-- A copy of `Glaze.Centred.Game.Proof.Engine.Defs` at the constants of ML-DSA-87.
/-! # The pool on the engine: the parts of the proof -/
noncomputable section
namespace Glaze.Game.OnEngine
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

/-- The values that an attempt holds. -/
def Fresh.Used (n : ℕ) : Fresh → Prop
  | source s => s ∈ signs n
  | twin (bit i) j => i + 2 < n ∧ j = 0
  | twin (index i) j => (i = 2 ∨ i = 3) ∧ j = 0 ∨ 4 ≤ i ∧ i < 7 ∧ j < 5
  | key _ l => l < 3
  | mask v => v < 5
/-- Two values of one unit whose ciphertexts are a pair of their group. -/
def Paired (n : ℕ) (x y : Fresh) : Prop := x.Used n ∧ y.Used n ∧ (x.unit n).1 = (y.unit n).1 ∧ (x.unit n).2.1 = (y.unit n).2.1 ∧
  ((x.unit n).2.2, (y.unit n).2.2) ∈ (x.unit n).1.pairs
/-- The value masks an opening of round `s`. -/
def Masks (n s : ℕ) (m : Fresh) : Prop := s < max (n - 1) 6 ∧ m ∈ opens n s
/-- The value masks no opening from round `s` on. -/
def Early (n s : ℕ) (y : Fresh) : Prop := y.Used n ∧ ∀ s', Masks n s' y → s' < s

/-- **Places** (L2, L4). Values lie apart and within the ciphertexts, and the cell of a product holds the product. -/
def Placing : Prop := ∀ (r : Request) (G : Setup), r.Accepted →
  (∀ k < r.A, ∀ k' < r.A, ∀ x y, x.Used r.n → y.Used r.n → r.spot k x = r.spot k' y → k = k' ∧ x = y) ∧
  (∀ k < r.A, ∀ x, x.Used r.n → (r.spot k x).1.val < r.span Kind.all) ∧
  ∀ k < r.A, ∀ x y, Paired r.n x y → (r.product k x y).1.val < r.pairs.length ∧
    ∀ val, (r.layout True G).exact val (.inr (r.product k x y)) = val (r.spot k x) * val (r.spot k y)
/-- **Masks** (lemma U, items 1 and 2). A mask serves one opening, and is no source, first key or part of `μ`. -/
def Masking : Prop := ∀ n, 3 ≤ n → (∀ s, (opens n s).Nodup) ∧ (∀ s s' m, Masks n s m → Masks n s' m → s = s') ∧
  (∀ s m, Masks n s m → m.Used n ∧ (∀ a, m ≠ source a) ∧ (∀ l, m ≠ key false l) ∧ ∀ v, m = mask v → v = 0) ∧
  (∀ a ∈ signs n, Paired n (source a) (source a)) ∧ ∑ s ∈ range (max (n - 1) 6), (opens n s).length = n + 18
/-- **Reads** (lemma U, item 2). An opened value reads no mask of its own round or a later one, no square, and opened values of earlier rounds
alone. -/
def Reading : Prop := ∀ n far (w : Wires) s m, 3 ≤ n → Masks n s m →
  (∀ V : Submodule Fp Form, 1 ∈ V → (∀ y, Early n s y → w.x y ∈ V) →
    (∀ y y', Paired n y y' → y ≠ y' → Early n s y → Early n s y' → w.xx y y' ∈ V) → w.carried n far m ∈ V) ∧
  ∀ t', (∀ s' < s, ∀ y, Masks n s' y → t' y = w.t y) → ({ w with t := t' } : Wires).carried n far m = w.carried n far m
/-- The coin of an attempt from its bits, masks and key. -/
def coinOf (ρ : Row) (z : ((Fin ρ.chain → Bool) × (Fin 7 → Bool)) × (Fin 4 → Fp) × (Fin 3 → Fp)) : Coin :=
  let K := ((List.ofFn z.1.1).takeWhile id).length; let J := ∑ i : Fin 7, if z.1.2 i then 2 ^ i.val else 0
  let E : Score := ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0 : ℤ)
  let μ : Four := fun j => (z.2.1 j).val; let Δ : Ext := fun l => (z.2.2 l).val
  (E, μ, Δ, E • Δ, fun j => μ j • Δ)
/-- **True values** (lemma U, item 5). -/
def Valued : Prop := ∀ (ρ : Row) (w : Wires) (e : Form →ₗ[Fp] Fp) (z : ((Fin ρ.chain → Bool) × (Fin 7 → Bool)) × (Fin 4 → Fp) × (Fin 3 → Fp)),
  let n := ρ.chain; 3 ≤ n → e 1 = 1 → (∀ y y', Paired n y y' → e (w.xx y y') = e (w.x y) * e (w.x y')) →
  (∀ s m, Masks n s m → w.t m = e (w.carried n ρ.far m - w.x m)) →
  (∀ i, e (w.sign (bit i.val)) = if z.1.1 i then 1 else -1) → (∀ i, e (w.sign (index i.val)) = if z.1.2 i then 1 else -1) →
  (∀ j, e (w.x (mask (1 + j.val))) = z.2.1 j) → (∀ l, e (w.x (key false l.val)) = z.2.2 l) →
  coinAt ((List.range 23).map fun v => e (w.output n ρ.far v)) 0 = coinOf ρ z
/-- **The distribution** of the coin on uniform bits, masks and keys. -/
def Drawn : Prop := ∀ ρ : Row, (Common.unif _).map (coinOf ρ) = ρ.values
/-- **A run** that gives outputs: the squares have roots, and the opened values are true just if each is its value less its mask. -/
def Running : Prop := ∀ (r : Request) (G : Setup) cells (h₀ last : Heard G) seen out, 3 ≤ r.n →
  (r.program cells).Ran h₀ seen (some out) last → (∀ k < r.A, ∀ s ∈ signs r.n, root (uncurry cells (r.square k s)) ≠ 0) ∧
  ∃ t, out = ⟨[], (List.range (23 * r.A)).map fun i => (r.wires cells t (i / 23)).output r.n r.far (i % 23)⟩ ∧
    ∀ e : Form → Fp, (∀ y ∈ seen, y.2 = e y.1) ↔
      ∀ k < r.A, ∀ s m, Masks r.n s m → t (m, k) = e ((r.wires cells t k).carried r.n r.far m - (r.wires cells t k).x m)

end Glaze.Game.OnEngine
