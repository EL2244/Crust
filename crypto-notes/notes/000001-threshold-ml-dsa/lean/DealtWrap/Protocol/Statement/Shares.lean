import DealtWrap.Statement
/-! # What the dealer shares, and what a party sends

Every secret is a sum: one value for each party of a set, which the party expands from its seed, and for most secrets one public
correction in the store. A *free* value has no correction and is defined as the sum of the parties' values. A *stored* value is
fixed by the dealer, and the correction makes the sum true. All messages are additive in the shares, so the coordinator adds the
same expressions on the corrections.

In a share `σ` of a set, `σ.1` holds `Δ = σ.1.1`, `Δ' = σ.1.2.1`, `r = σ.1.2.2.1`, `κ_S = σ.1.2.2.2.1` and `g = σ.1.2.2.2.2`, and `σ.2` holds `O = σ.2.1`,
the vector modulo `M` at `σ.2.2.1`, its product with `Δ` at `σ.2.2.2.1` and the products `g_j ϱ_j^a` at `σ.2.2.2.2`. In a share `a` of an attempt,
`k_w = a.1.1`, `ξ = a.1.2` and `R = a.2`. -/
noncomputable section
namespace DealtWrap.Protocol
open Common Finset Classical Polynomial

/-! ## Values -/
/-- Eleven values modulo `M`, about 220 bits: the MAC keys, the mask `R` and the release key `κ`. -/
abbrev K := Fin 11 → ZMod M
/-- Nine values modulo `q`, about 207 bits: the key `κ_S` of the check at loading. -/
abbrev Nine := Fin 9 → Fq
/-- Strings of `b` bits for each of `n` places, so that `+` is XOR. -/
abbrev Text (n b : ℕ) := Fin n → Fin b → ZMod 2
/-- 32 bytes. -/
abbrev Bits := Text 32 8
/-- The numbers that a text holds, and the text of numbers below `2^b`. -/
def Text.vals {n b : ℕ} (x : Text n b) : Fin n → ℕ := fun i => (finFunctionFinEquiv (x i) : Fin (2 ^ b))
def Text.of {n : ℕ} (b : ℕ) (v : Fin n → ℕ) : Text n b := fun i => finFunctionFinEquiv.symm (Fin.ofNat (2 ^ b) (v i))
/-- A string of 64 bytes, read as 27 values of 19 bits. -/
def words (d : Dig) (l : Fin 27) : ZMod M := ((∑ i, (d i).val * 256 ^ i.val) / 2 ^ (19 * l.val) % 2 ^ 19 : ℕ)
/-- `⟨m, d⟩` for a string `d` of 64 bytes. -/
def onDig (m : Fin 27 → K) (d : Dig) : K := ∑ l, words d l • m l
/-- `⟨Δ, a⟩`. -/
def onVec (Δ : Vec 5 K) (a : Vec 5 (ZMod M)) : K := ∑ i, a i • Δ i
/-- `Δ ⋆ a`, the value with `⟨Δ, c a⟩ = ⟨c, Δ ⋆ a⟩` for all `c`. -/
def star (Δ : Vec 5 K) (a : Vec 5 (ZMod M)) : Fin 256 → K := fun e => onVec Δ (scale (Pi.single e 1) a)
/-- The 1,792 places of the check at loading: all of the first part, and two polynomials of the second. -/
abbrev Place := Fin (5 * 256) ⊕ Fin (2 * 256)
/-- A vector `a`, and the first two polynomials of `t - A a`. -/
def checked (A : Mat) (t : Vec 6 Fq) (a : Vec 5 Fq) : Place → Fq :=
  Sum.elim a fun k => (t - A.app a) (k.castLE (by norm_num))
/-- `π_a`, coefficient `a` of the product of `e - b - X` over `b` from -4 to 4. -/
def coef (e : Fq) (a : ℕ) : Fq := (∏ b ∈ Icc (-4 : ℤ) 4, (C (e - b) - X)).coeff a

/-! ## Shares -/
/-- The free values of a set: `Δ`, `Δ'`, `r`, `κ_S` and the `g_j`. -/
abbrev SetFree := Vec 5 K × (Fin 27 → K) × Vec 5 Fq × Nine × (Place → Nine)
/-- The stored values of a set: the zero vector `O`, `r` modulo `M`, `Δ ⋆ r` and the products `g_j ϱ_j^a` for `a` from 1 to 9. If the
dealer holds the key, `s₁` stands for `r` in the second and third place. -/
abbrev SetStored := (Fin 27 → K) × Vec 5 (ZMod M) × (Fin 256 → K) × (Place → Fin 9 → Nine)
abbrev SetShare := SetFree × SetStored
/-- For an attempt, `k_w` and `ξ` are free and `R` is stored. -/
abbrev TryShare := (Bits × Vec 5 (ZMod M)) × K
/-- The true stored values of a set. The bit `holds` says that the dealer deals the shares of the key itself. -/
def setValues (holds : Bool) (A : Mat) (s : Pair) (f : SetFree) : SetStored :=
  let (Δ, _, r, _, g) := f
  let x : Vec 5 (ZMod M) := fun i => if holds then ((s.1 i : ℤ) : ZMod M) else (r i).val
  (0, x, star Δ x, fun j a => checked A 0 r j ^ (a.val + 1) • g j)

/-! ## Messages -/
/-- Loading, step 2: the share of `κ_S + ∑ g_j ∏ (E_j - b - ϱ_j)` at the vector `D'`. -/
def check (A : Mat) (t : Vec 6 Fq) (D : Vec 5 Fq) (σ : SetShare) : Nine :=
  let E := checked A t (D - 4)
  σ.1.2.2.2.1 + ∑ j, (coef (E j) 0 • σ.1.2.2.2.2 j + ∑ a : Fin 9, coef (E j) (a.val + 1) • σ.2.2.2.2 j a)
/-- `D' - 4`, read in `[0, q)` and reduced modulo `M`. -/
def lowered (D : Vec 5 Fq) : Vec 5 (ZMod M) := fun i => ((D i).val : ZMod M) - 4
/-- The share of `s₁` modulo `M`, to which the coordinator adds `D - 4` after a load, and the share `U` of `Δ ⋆ s₁`. The vector is `none`
if the dealer holds the key. -/
def keyShare (D : Option (Vec 5 Fq)) (σ : SetShare) : Vec 5 (ZMod M) := D.elim σ.2.2.1 fun _ => -σ.2.2.1
def macShare (D : Option (Vec 5 Fq)) (σ : SetShare) : Fin 256 → K := D.elim σ.2.2.2.1 fun D => star σ.1.1 (lowered D) - σ.2.2.2.1
/-- Signing, step 2: the share of `ψ`. -/
def response (D : Option (Vec 5 Fq)) (c : Fin 256 → ℤ) (σ : SetShare) (a : TryShare) : Vec 5 (ZMod M) :=
  a.1.2 + scale c (keyShare D σ)
/-- Signing, step 3: the lock `R + ⟨c, U⟩ - ⟨Δ, ψ*⟩ - ⟨Δ', dg'⟩ + ⟨O, rq⟩`. -/
def lock (D : Option (Vec 5 Fq)) (rq dg' : Dig) (c : Fin 256 → ℤ) (psi : Vec 5 (ZMod M)) (σ : SetShare) (a : TryShare) : K :=
  a.2 + ∑ e, c e • macShare D σ e - onVec σ.1.1 psi - onDig σ.1.2.1 dg' + onDig σ.2.1 rq
end DealtWrap.Protocol
