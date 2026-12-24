import Common.MLDSA
import Common.Prog
/-! # Dealt pieces, and the line on which all honest shares lie

The parties are numbered 1 to `n`. A dealer's polynomial has its piece at 0 and given streams `u` at its `t - 1` free places,
so that it sends a padded point to the other parties alone. -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
instance : Fact q.Prime := ⟨by norm_num [q]⟩
abbrev Share := Vec 5 Fq
variable {n : ℕ}
/-- The point 0, or a party's number. -/
def node : Option (Fin n) → Fq | none => 0 | some j => (j.val + 1 : ℕ)
/-- The Lagrange weight at `x` of the point `a` among the points `P`. -/
def basis (P : Finset (Option (Fin n))) (a : Option (Fin n)) (x : Fq) : Fq :=
  ∏ b ∈ P.erase a, (x - node b) / (node a - node b)
/-- The Lagrange weight `λ_i` at 0: the product of `j/(j - i)` over the other parties `j` of `S`. -/
def weight (S : Finset (Fin n)) (i : Fin n) : Fq := ∏ j ∈ S.erase i, node (some j) / (node (some j) - node (some i))
/-- The free places of `i`: the `t - 1` parties `i, i + 1, ..`, counted round `1..n`. -/
def free (t : ℕ) (i : Fin n) : Finset (Fin n) := {j | (j.val + n - i.val) % n < t - 1}
/-- `f_i(j)`, for the polynomial with `s` at 0 and `u` at each free place of `i`. -/
def dealt (t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) (j : Fin n) : Share :=
  ∑ a ∈ insertNone (free t i), basis (insertNone (free t i)) a (node (some j)) • a.elim s u
/-- The padded point `e_ij = f_i(j) - u_ij`. It is 0 at a free place. -/
def padded (t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share) : Fin n → Share := fun j => dealt t i s u j - u j
/-- `L(j)`, for the polynomial `L` of degree `|C|` with `L(0) = 1` and `L = 0` on `C`. -/
def line (C : Finset (Fin n)) (j : Fin n) : Fq := basis (insertNone C) none (node (some j))
variable (t : ℕ) (C : Finset (Fin n))
/-- The streams: known values at corrupt parties, and `v` elsewhere. -/
def streams (known v : Fin n → Share) : Fin n → Share := fun j => if j ∈ C then known j else v j
/-- For uniform streams at honest parties, the padded points and streams of a piece `s` are distributed as the padded points of
the piece 0 on uniform streams `u`, beside `u + L s`. So what corrupt parties see does not depend on `s`. -/
def Deals : Prop := ∀ (n t : ℕ) (C : Finset (Fin n)), n < q → #C < t → t ≤ n → ∀ (i : Fin n) (s : Share) known,
  (fun v => (padded t i s (streams C known v), streams C known v)) <$> unif (Fin n → Share) =
    (fun v => (padded t i 0 (streams C known v), fun j => streams C known v j + line C j • s)) <$> unif (Fin n → Share)
/-- Over the honest parties of a set of `t` or more, the weighted points of `L` add up to 1. -/
def Sums : Prop := ∀ (n t : ℕ) (C S : Finset (Fin n)), n < q → #C < t → t ≤ #S →
  ∑ i ∈ S \ C, weight S i * line C i = 1
/-- True shares of a set of `t` or more give the piece, and nothing is sent to a free place. -/
def Rebuilds : Prop := ∀ (n t : ℕ) (i : Fin n) (s : Share) (u : Fin n → Share), n < q → 0 < t → t ≤ n →
  (∀ S : Finset (Fin n), t ≤ #S → ∑ j ∈ S, weight S j • (padded t i s u j + u j) = s) ∧
  #(free t i) = t - 1 ∧ ∀ j ∈ free t i, padded t i s u j = 0
end Flurry
