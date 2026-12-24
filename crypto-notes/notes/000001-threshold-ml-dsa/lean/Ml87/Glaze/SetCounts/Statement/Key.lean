import Ml87.Glaze.SetCounts.Statement.Counted
import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of `Glaze.SetCounts.Statement.Key` at the constants of ML-DSA-87.
/-! # Glaze with a count for each signer set: the key

Section 1 and the first claims of Lemma 1 of proofs/glaze-set-counts.md, on the key of section 2 of proofs/glaze-group-keys.md. Each set of 1 to `z₀` parties has *copies*, one for each of its windows, and the
members of a window hold its copy. A party rounds its own copy plus a noise to its *part*, and the key is the sum of all parts. The first part of the key lies on a polynomial modulo a prime `r`, which is `q` in
proofs/glaze-group-keys.md. Copies and noises count steps of `2⁻⁵`. The claims hold for each number `n` of polynomials, so for both formats.

The record `Class` holds `T`, `N`, `h`, the `α_z`, the `a_d` and the weights for `j ≥ 2`. It has a list of `α_z` for each part, and proofs/glaze-set-counts.md takes one list for both.
**Limits.** Corruption is static. The key is dealt, and all draws are exact, also those that Lemma 2 of proofs/glaze-group-keys.md leaves free. Seeds, roots,
key generation and the key check are outside. A party also holds its noise. -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts
open Common Finset Classical Real

/-- A class, the number of polynomials in the first part, and the widths `ρ₁, ρ₂`. Single parties have copies. -/
structure Key (n : ℕ) extends Glaze.Game.Joined.Counted.Class where (first : ℕ) (width : ℚ × ℚ) (single : 1 ≤ toClass.top := by decide)
variable {n r : ℕ}
namespace Key
variable (κ : Key n)
abbrev Party := Fin κ.N
/-- The places of the first part. -/
abbrev Front := {k : Fin (n * 256) // k.divNat.val < κ.first}
/-- The width at a place, and the variance of a copy of a set of `z` parties there, in squared steps. -/
def ρ (k : Fin (n * 256)) : ℚ := if k.divNat.val < κ.first then κ.width.1 else κ.width.2
def steps (z : ℕ) (k : Fin (n * 256)) : ℕ := Glaze.Game.Joined.Counted.Class.steps (if k.divNat.val < κ.first then κ.α else κ.α') (κ.ρ k) z
/-- The name of a copy: a set of 1 to `z₀` parties and the number of a window. -/
abbrev Copy := {x : Finset κ.Party × Fin κ.top // x.1.Nonempty ∧ #x.1 ≤ κ.top ∧ x.2.val < κ.windows #x.1}
/-- The count `n_in` of inner copies. -/
def inner : ℕ := ∑ z ∈ Icc 1 κ.top, κ.m.choose z * κ.windows z
/-- The ranges that the claims read. Each variance passes four squared steps. -/
def InRange : Prop := 1 ≤ κ.T ∧ κ.T ≤ κ.N ∧ 2 ≤ κ.h ∧ κ.h ≤ 5 ∧ κ.top ≤ min κ.m 9 ∧ κ.m ≤ 12 ∧ ∀ z ∈ Icc 1 κ.top, ∀ k, 4 < κ.steps z k
/-- **Equation (1) of proofs/glaze-group-keys.md** for sets of `T'` signers and the weights `γ_(z,j)`. -/
def Whole (γ : ℕ → ℕ → ℚ) (T' : ℕ) : Prop := ∀ t ∈ Icc (T' - κ.T + 1) κ.m,
  ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (t - 1).choose (j - 1) * (κ.m - t).choose (z - j) : ℕ) * γ z j = 1 / t
/-- `D p(t)`. -/
def scaled (t : ℕ) : ℤ := ∑ d ∈ range κ.top, κ.a.getD d 0 * (κ.m - t).choose d
variable {κ}
abbrev Copy.set (x : κ.Copy) : Finset κ.Party := x.1.1
/-- Window `w` holds the members at the places `w d, …, w d + h - 1` modulo `z`, for `d = gcd(z, h)`. -/
def Copy.window (x : κ.Copy) : Finset κ.Party := let z := #x.set
  {i ∈ x.set | (#{j ∈ x.set | j < i} + z - x.1.2.val * z.gcd κ.h) % z < κ.h}
/-- The copy of a single party. -/
def Copy.own (i : κ.Party) : κ.Copy := ⟨({i}, ⟨0, κ.single⟩), singleton_nonempty i, κ.single, by simp [Glaze.Game.Joined.Counted.Class.windows]⟩
end Key

variable {κ : Key n}
/-- The first part modulo `r`, and the point `x_i = i + 1`. -/
def front (r : ℕ) (v : Vec n ℤ) : κ.Front → ZMod r := fun k => v k
def xAt (r : ℕ) (i : κ.Party) : ZMod r := i.val + 1
/-- Copies, noises `ψ`, and the values of the polynomial `f` at the points. -/
structure Deal (κ : Key n) (r : ℕ) where (copy : κ.Copy → Vec n ℤ) (noise : κ.Party → Vec n ℤ) (point : κ.Party → κ.Front → ZMod r)
namespace Deal
variable [Fact r.Prime] (d : Deal κ r)
/-- The part of a party, and the key. -/
def part (i : κ.Party) : Vec n ℤ := fun k => (d.copy (.own i) k + d.noise i k + 16 * κ.m) / (32 * κ.m)
def secret : Vec n ℤ := ∑ i, d.part i
/-- What party `i` holds. -/
def heldBy (i : κ.Party) : Deal κ r :=
  ⟨fun x => if i ∈ x.window then d.copy x else 0, fun j => if j = i then d.noise j else 0, fun j => if j = i then d.point j else 0⟩
/-- `D` times the rest of `i` in the set `S`: the weighted sum of the copies that it holds, rounded to a multiple of `1/D`, ties upward. -/
def rest (γ : ℕ → ℕ → ℚ) (S : Finset κ.Party) (i : κ.Party) : Vec n ℤ :=
  fun k => ⌊κ.D * (∑ x with i ∈ x.window, γ #x.set #(x.set ∩ S) * d.copy x k / 32) + 1 / 2⌋
/-- The share times the Lagrange weight at 0 on all points of `S`. -/
def share (S : Finset κ.Party) (i : κ.Party) : κ.Front → ZMod r := (∏ j ∈ S.erase i, xAt r j * (xAt r j - xAt r i)⁻¹) • d.point i
end Deal
variable [Fact r.Prime]
/-- One deal: exact draws, and a polynomial of degree under `T` with uniform coefficients beside `f(0) = s₁`. -/
def deal (κ : Key n) (r : ℕ) [Fact r.Prime] : PMF (Deal κ r) := do
  let c ← indep fun x : κ.Copy => indep fun k => gauss √(κ.steps #x.set k)
  let ψ ← indep fun _ : κ.Party => indep fun _ => gauss √(8192 * κ.m ^ 2)
  let f ← Common.unif (Fin (κ.T - 1) → κ.Front → ZMod r)
  pure ⟨c, ψ, fun i => front r (Deal.mk (r := r) c ψ 0).secret + ∑ e, xAt r i ^ (e.val + 1) • f e⟩

/-! ## What the proof hands out

`U` is the set `U*` of `T - 1` parties. A copy is *inner* if its set misses `U`. -/
variable (U : Finset κ.Party)
abbrev Inner := {x : κ.Copy // Disjoint x.set U}
/-- `s*`, the sum of the parts of the other `m` parties. -/
def Deal.hidden (d : Deal κ r) : Vec n ℤ := ∑ i with i ∉ U, d.part i
/-- **The known values**: the deal less `s*`. It holds the offsets `n - s*` of the inner copies and all other copies. For a party outside `U`, copy plus noise is its residue and its part is zero. The polynomial is
`f - L s*₁`, where `L` is 1 at 0 and zero on `U`, so its values at 0 and on `U` fix it. -/
def known (d : Deal κ r) : Deal κ r where
  copy x := if Disjoint x.set U then d.copy x - 32 • d.hidden U else d.copy x
  noise i := if i ∈ U then d.noise i else d.noise i + 32 • d.hidden U - (32 * κ.m) • d.part i
  point i := d.point i - (∏ u ∈ U, (xAt r u - xAt r i) * (xAt r u)⁻¹) • front r (d.hidden U)
/-- The sum of `1/V_k` over the inner copies at a place, with each `V_k` less `e` squared steps, and the centre of `s*` from the offsets. -/
def precision (e : ℝ) (k : Fin (n * 256)) : ℝ := ∑ x : Inner U, 1024 / (κ.steps #x.1.set k - e)
def middle (o : Deal κ r) (k : Fin (n * 256)) : ℝ := -(precision U 0 k)⁻¹ * ∑ x : Inner U, (32 * o.copy x.1 k / κ.steps #x.1.set k : ℝ)
/-- `ι`, for `ϑ = 2 ∑ exp(-8 π² x²)`. -/
def iota : ℝ := log ((1 + Gauss.delta 2) / (1 - Gauss.delta 2))

/-! ## The claims -/
/-- For all keys in range, primes over `N` and sets `U` of `T - 1` parties. -/
def EachKey (P : ∀ {n : ℕ} (κ : Key n) (r : ℕ) [Fact r.Prime], Finset κ.Party → Prop) : Prop :=
  ∀ (n : ℕ) (κ : Key n) (r : ℕ) [Fact r.Prime] (U : Finset κ.Party), κ.InRange → κ.N < r → #U = κ.T - 1 → P κ r U
/-- **Windows.** A window has `min(z, h)` members of its set, each member lies in `κ_z` windows, and there are `n_in` inner copies. Their precisions sum to the first term of (2′). -/
def Windows : Prop := EachKey fun κ _ _ U => (∀ x : κ.Copy, #x.window = min #x.set κ.h) ∧
  (∀ Z : Finset κ.Party, #Z ≤ κ.top → ∀ i ∈ Z, #{x : κ.Copy | x.set = Z ∧ i ∈ x.window} = κ.fold #Z) ∧ Fintype.card (Inner U) = κ.inner ∧
  ∀ k, precision U 4 k * κ.ρ k ^ 2 = Glaze.Game.Joined.Counted.Class.copies κ.toClass (if k.divNat.val < κ.first then κ.α else κ.α') (κ.ρ k)
/-- **Lemma 1, on rests.** Let `t` members of `S` lie outside `U`. In a set of `T` and under (1′), the rest of each is `p(t) s*` plus a known vector. In a set of `T` or more and under (1) it is `s*/t` plus a known
vector. A large set asks (1) at `z₀` values of `t` at most. -/
def Rests : Prop := EachKey fun κ r _ U => ∀ (S : Finset κ.Party) (d : Deal κ r), let t := #(S \ U); let o := known U d
  (κ.scaled t : ℚ) = κ.D * κ.share t ∧
  (∀ W, κ.Balanced W → #S = κ.T → ∀ i ∈ S \ U, (d.heldBy i).rest (κ.weight W) S i = κ.scaled t • d.hidden U + (o.heldBy i).rest (κ.weight W) S i) ∧
  (∀ γ, κ.T ≤ #S → κ.Whole γ #S → ∀ i ∈ S \ U, t ∣ κ.D ∧ (d.heldBy i).rest γ S i = (κ.D / t) • d.hidden U + (o.heldBy i).rest γ S i) ∧
  (κ.T ≤ #S → κ.N - κ.top < #S → #(Icc (#S - κ.T + 1) κ.m) ≤ κ.top)
/-- **Lemma 1, on shares and the key.** The weighted shares of the honest members sum to `s*₁` plus a known vector, and the key is `s*` plus a known vector. What a party of `U` holds is known. In a deal that
can occur the weighted shares of all of `S` sum to `s₁`. -/
def Shares : Prop := EachKey fun κ r _ U => ∀ (S : Finset κ.Party) (d : Deal κ r), κ.T ≤ #S → let o := known U d
  ∑ i ∈ S \ U, d.share S i = front r (d.hidden U) + ∑ i ∈ S \ U, o.share S i ∧ d.secret = d.hidden U + o.secret ∧ (∀ i ∈ U, o.heldBy i = d.heldBy i) ∧
  (d ∈ (deal κ r).support → ∑ i ∈ S, (d.heldBy i).share S i = front r d.secret)
/-- **Lemma 1, on the hidden part** (Lemma 2 (a) of proofs/glaze-group-keys.md). Given the known values, the coefficients of `s*` are independent, and each lies
within `e^(±(m - 1) ι)` of the discrete Gaussian of variance
`σ*² = 1/∑ V_k⁻¹` around a known centre. -/
def Hides : Prop := EachKey fun {n} κ r _ U => ∃ p : Deal κ r → Fin (n * 256) → PMF ℤ,
  (deal κ r).map (fun d => (known U d, d.hidden U)) = (do let o ← (deal κ r).map (known U); pure (o, ← indep (p o))) ∧ ∀ o k,
    let g := gauss √(precision U 0 k)⁻¹ (middle U o k); let x := ENNReal.ofReal (exp ((κ.m - 1) * iota))
    RatioLe x (p o k) g ∧ RatioLe x g (p o k)

end SetCounts
