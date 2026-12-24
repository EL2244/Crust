import Moulin.Statement.Mac
import Moulin.Statement.Lift
import Moulin.Statement.Test
import Moulin.Statement.Convert
/-! # What the parties hold after preprocessing, and the claims that their MACs test

Preprocessing leaves each party additive shares of *rows*. A row has a one-time key `Δ ∈ F` and carries some values. A
party holds shares of `Δ`, of the values and of their products with `Δ`. Later the coordinator returns a claimed value of
a public linear form in the carried values, and the MAC check tests the claim (section 5 of specs/moulin-unaided.md). Here
every carried value is an element of `F`; a value of `F_P` is read as the element with that first coordinate.

This file fixes the key vector, the rows of key generation, resharing, loading and an attempt, and the claims that each
step of the protocol tests on them. -/
noncomputable section
namespace MoulinUnaided
open Common Moulin Finset Classical

/-! ## Elements of `F` from values of `F_P` -/
/-- Places `3 g`, `3 g + 1` and `3 g + 2` of a list of values as one element of `F`. Places past the end count as 0. -/
def group {m : ℕ} (x : Fin m → Fp) (g : ℕ) : F :=
  coords.symm fun a => if h : 3 * g + a.val < m then x ⟨3 * g + a, h⟩ else 0
/-- The values of a list of elements, three to an element. -/
def ungroup {n m : ℕ} (v : Fin n → F) (i : Fin m) : Fp :=
  if h : i.val / 3 < n then coords (v ⟨i.val / 3, h⟩) ⟨i.val % 3, Nat.mod_lt _ (by norm_num)⟩ else 0
/-- A value of `F_P` as an element of `F`. -/
abbrev el (x : Fp) : F := algebraMap Fp F x

/-! ## The key vector -/
/-- `ŝ = (s, Γ', 0, 0)`: the 1,280 values of `s₁`, the 1,536 of `s₂` and the 128 of `Γ'`, three to an element. -/
abbrev KeyVec := Fin 982 → F
/-- Shares of `K = (ŝ, χ, χ ŝ)` with the long-term MAC key `χ`, or of masks `M = (m, m', m'')` of that shape. -/
abbrev Auth := KeyVec × F × KeyVec
/-- Coefficient `k < 128` of `Γ' = ∑ s₁ s₁* + 16 ∑ s₂ s₂*`. -/
def gammaOf (s : Pair) (k : Fin 128) : ℤ := paired 1 16 s s ⟨k.val, by omega⟩
/-- The 2,944 values of `ŝ` before the two zeros. -/
def keyValues (s : Pair) (i : Fin 2944) : Fp :=
  if h : i.val < 1280 then s.1 ⟨i, h⟩ else if h' : i.val < 2816 then s.2 ⟨i - 1280, by omega⟩
  else gammaOf s ⟨i - 2816, by omega⟩
def keyVec (s : Pair) : KeyVec := fun g => group (keyValues s) g
/-- `K` for the key `s` and the MAC key `χ`. -/
def authOf (s : Pair) (χ : F) : Auth := (keyVec s, χ, χ • keyVec s)
namespace KeyVec
variable (v : KeyVec)
def values : Fin 2944 → Fp := ungroup v
def s1 : Vec 5 Fp := fun k => v.values ⟨k, by omega⟩
def s2 : Vec 6 Fp := fun k => v.values ⟨1280 + k, by omega⟩
def gamma : Fin 128 → Fp := fun k => v.values ⟨2816 + k, by omega⟩
/-- The part `s`, centred. -/
def pair : Pair := (fun k => (v.s1 k).valMinAbs, fun k => (v.s2 k).valMinAbs)
end KeyVec

/-! ## Rows -/
/-- A party's share of a row that carries values named by `κ`: of the key `Δ`, of each value and of its product with `Δ`. -/
abbrev Held (κ : Type) := F × (κ → F) × (κ → F)
/-- All parties' shares together, for the key `Δ` and the values `m`. -/
def Held.whole {κ : Type} (Δ : F) (m : κ → F) : Held κ := (Δ, m, fun k => Δ * m k)
/-- The share of the opened element `∑ a_k m_k` for the coefficients of a claim. -/
def Held.opening {κ : Type} [Fintype κ] (r : Held κ) (c : Claim κ) : F := ∑ k, c.a k * r.2.1 k
/-- The share of the check value of a claim: over all parties it sums to `Δ` times the error. -/
def Held.check {κ : Type} [Fintype κ] (r : Held κ) (c : Claim κ) : F := c.check (r.1, r.2.2)

/-! ## Claims -/
/-- A row of three bare values that opens them as one element `y`. -/
def bare (y : F) : Claim (Fin 3) := ⟨fun a => basis a, y⟩
/-- Key row `j` of loading carries `m' m_j - m''_j`, `m_j` and `m'`. For returned sums `D = (d, d', d'')` the claim is
`(m' + d')(m_j + d_j) - (m''_j + d''_j) = 0`. -/
def keyRowClaim (D : Auth) (j : Fin 982) : Claim (Fin 3) :=
  ⟨![1, D.2.1, D.1 j], -(D.2.1 * D.1 j - D.2.2 j)⟩
/-- The values that key row `j` carries, for masks `M`. -/
def keyRowValues (M : Auth) (j : Fin 982) : Fin 3 → F := ![M.2.1 * M.1 j - M.2.2 j, M.1 j, M.2.1]
/-- The weights `cw_l ∈ [-128, 128)^1280` of share conversion, as bytes less 128. -/
def cw (g : Weights) (l : Fin 21) (k : Fin (5 * 256)) : ℤ := (g l k).val - 128
/-- Conversion row `ι < 7` carries `s₁` and three bare masks `mb`. It opens `⟨cw_l, s₁⟩ + mb_l` for `l = 3 ι, 3 ι + 1, 3 ι + 2` as
one element, and the claim is that these are the values `X_l`. -/
def convClaim (g : Weights) (X : Fin 21 → Fp) (ι : Fin 7) : Claim (Fin (5 * 256) ⊕ Fin 3) :=
  ⟨Sum.elim (fun k => group (fun l => (cw g l k : Fp)) ι) fun a => basis a, group X ι⟩
/-- The row of the two test bits opens `b₀ + b₁ Y`. -/
def bitsClaim (b : F) : Claim (Fin 2) := ⟨![1, basis 1], b⟩
def bitsOf (b : Bool × Bool) : F := el b.1.toNat + el b.2.toNat * basis 1
/-- Slot `k` of a polynomial is its value at the root `ψ^(2k + 1)` of `X^256 + 1`, for `ψ = 7^((P - 1)/512)`. -/
def slot (a : Fin 256 → Fp) (k : Fin 256) : Fp := ∑ i, ((7 : Fp) ^ ((Moulin.P - 1) / 512)) ^ ((2 * k.val + 1) * i.val) * a i
/-- Slot `k` of polynomial `j` of a vector. -/
def slotOf {n : ℕ} (v : Vec n Fp) (j : Fin n) (k : Fin 256) : Fp := slot (fun i => v (finProdFinEquiv (j, i))) k
/-- Row `(k, h)` for `t~` carries slot `k` of the five polynomials of `s₁`, and of polynomials `3 h` to `3 h + 2` of `s₂ + q κ`. -/
abbrev TildeMask := Fin 5 ⊕ Fin 3
/-- Slot `k` of polynomials `3 h` to `3 h + 2` as one element. -/
def slotsAt (t : Vec 6 Fp) (g : Fin 256 × Fin 2) : F := coords.symm fun a => slotOf t (finProdFinEquiv (g.2, a)) g.1
/-- The row opens these slots of `t~ = Ā s₁ + s₂ + q κ`, with the entries of `A` centred. -/
def tildeClaim (A : Mat) (t' : Vec 6 Fp) (g : Fin 256 × Fin 2) : Claim TildeMask :=
  ⟨Sum.elim (fun c => coords.symm fun a => slot (fun i => ((A (finProdFinEquiv (g.2, a)) c i).valMinAbs : ℤ)) g.1) basis, slotsAt t' g⟩
/-- The parties keep the key if both bits are 1 and each coefficient of `t~` is below `2^20 q`. -/
def Accepted (b : F) (t : Vec 6 Fp) : Prop := b = bitsOf (true, true) ∧ Kept (true, true) t

/-! ## An attempt -/
/-- The values that the test row carries: the nonce `x`, `u_m = ∑ g x s(m)*`, `Γ'(m)` and `E + r`. -/
abbrev TestMask := (Fin (5 * 256) ⊕ Fin (6 * 256)) ⊕ Fin 256 ⊕ Fin 128 ⊕ Unit
/-- The coefficients of `v = 6 σ_x² θ + E + r` on the carried values, once the challenge `c` and the loaded sums `d` of
the key are public: `u = u_m + ∑ g x s(d)*` and `Γ = g₁²(Γ'(m) + Γ'(d))`, with `∑ c_j (x s*)_j = ⟨x, c s⟩`. -/
def vCoef (ρ : Row) (c : Poly) (d : KeyVec) : TestMask → Fp
  | .inl (.inl k) => -12 * ρ.g₁ * scale c d.s1 k
  | .inl (.inr k) => -12 * ρ.g₂ * scale c d.s2 k
  | .inr (.inl k) => -12 * c k
  | .inr (.inr (.inl j)) => -12 * ρ.g₁ ^ 2 * (if j.val = 0 then 1 else 2) * (c.mul c.conj ⟨j.val, by omega⟩ : ℤ)
  | .inr (.inr (.inr ())) => 1
/-- The part of `v` that the public `d` gives alone. -/
def vConst (ρ : Row) (c : Poly) (d : KeyVec) : Fp := ∑ j : Fin 128, vCoef ρ c d (.inr (.inr (.inl j))) * d.gamma j
/-- The rows of an attempt: 256 digit rows of three bare masks `mw`, the test row and the cell row. -/
inductive AttemptRow | digit (g : Fin 256) | test | cell
deriving DecidableEq
def AttemptRow.Mask : AttemptRow → Type | digit _ => Fin 3 | test => TestMask | cell => Fin 120
instance : Fintype AttemptRow := .ofEquiv (Fin 256 ⊕ Unit ⊕ Unit)
  ⟨Sum.elim .digit fun x => x.elim (fun _ => .test) fun _ => .cell,
    fun | .digit g => .inl g | .test => .inr (.inl ()) | .cell => .inr (.inr ()),
    fun x => by rcases x with _ | _ | _ <;> rfl, fun x => by cases x <;> rfl⟩
instance (ρ : AttemptRow) : Fintype ρ.Mask := by cases ρ <;> unfold AttemptRow.Mask <;> infer_instance
instance (ρ : AttemptRow) : DecidableEq ρ.Mask := by cases ρ <;> unfold AttemptRow.Mask <;> infer_instance
/-- The claims of the third online round, for the returned `W'` less the loaded `dw`, the returned `v'` and the
challenge: the digit rows open `W`, the test row opens `v`, and the bits of the admitted cells sum to 1. -/
def attemptClaims (ρ : Row) (d : KeyVec) (c : Poly) (mw' : Fin 768 → Fp) (v' : Fp) : (r : AttemptRow) → Claim r.Mask
  | .digit g => bare (group mw' g)
  | .test => ⟨fun k => el (vCoef ρ c d k), el (v' - vConst ρ c d)⟩
  | .cell => ⟨fun j => if Admitted ρ v' j.val then 1 else 0, 1⟩
end MoulinUnaided
