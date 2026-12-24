import Glaze.Vole.Statement.Relation
import Glaze.Vole.Statement.Batch
/-! # The fields, the codes and the sums of terms

The numbers that the lemmas read, the sums in the proof of Lemma P5, and soundness on the relation at the caps. No claim here prices LPN or MLWE. -/
noncomputable section
namespace Glaze.Vole
open Finset
open Common hiding P
open Glaze.Samples (P K root)

/-- **The field.** `𝕂` has `P⁵` elements, between `2^219.5` and `2^219.6`, and each element is the sum `∑ g_i Δ_i` over the 44 bits of each of its five coordinates. -/
def Field5 : Prop := P.Prime ∧ IsField K ∧ Nat.card K = P ^ 5 ∧ (2 : ℝ) ^ (219.5 : ℝ) < P ^ 5 ∧ (P : ℝ) ^ 5 < 2 ^ (219.6 : ℝ) ∧
  ∀ Δ : K, ∃ bits : Fin 5 × Fin 44 → Bool, ∑ i, (if bits i then 2 ^ i.2.val * root ^ i.1.val else 0) = Δ

/-- **The codes.** Both lengths are primes with `P` as a primitive root, and 34 blocks of 3,613 or 3,614 places fill the first. -/
def Codes : Prop := (Nat.Prime 122849 ∧ orderOf (P : ZMod 122849) = 122848 ∧ 27 * 3613 + 7 * 3614 = 122849) ∧ Nat.Prime 31991 ∧ orderOf (P : ZMod 31991) = 31990

/-- **The terms**: a start, a batch, three columns, a run, the keys of a chain beside the base transfers, and the checks at `Q_p = 2⁴⁰` and `Q_a = 2⁷²`. -/
def Terms : Prop := ((220).choose 2 / P ^ 5 : ℝ) ≤ 2 ^ (-204.9 : ℝ) ∧ (4 * 122849 / P ^ 5 : ℝ) ≤ 2 ^ (-200.6 : ℝ) ∧ ((32).choose 3 * 2⁻¹ ^ 320 : ℝ) < 2⁻¹ ^ 307 ∧
  (2⁻¹ ^ 160 + 2⁻¹ ^ 256 + 2⁻¹ ^ 307 : ℝ) < 2⁻¹ ^ 159 ∧ (2⁻¹ ^ 250 + 5 * 2⁻¹ ^ 256 : ℝ) ≤ 2 ^ (-249.8 : ℝ) ∧ (19 * 2 ^ 40 * 2 ^ 72 / P ^ 5 : ℝ) ≤ 2 ^ (-103.2 : ℝ)

/-- **Soundness on the relation.** If each input names the laws of some statement, then on `2⁴⁰` chains with `2⁷²` checks each, a check passes with `G ≢ 0` or on values that miss a law with chance at most `2^(-103.2) + h 2^(-219.5)`.
By `NoWrap`, values that miss no law of a statement in range stand for integers with the facts of Lemma P1. The values that an input names are free here, and that they were bound before the toss is Lemma P7, so this claim bounds no score. -/
def OnRelation : Prop := ∀ [Fact P.Prime] (K : Type) [Field K] [Algebra (ZMod P) K] [Fintype K] (Γ : Scene (ZMod P) Relation.Place Relation.Law) [Fintype Γ.Chain] [Fintype Γ.Store]
  (adv : Prog (Γ.Call K) (Γ.Reply K) Unit) (h : ℕ), Fintype.card K = P ^ 5 → (∀ x, ∃ y, Γ.f x = Relation.form y) → Fintype.card Γ.Chain ≤ 2 ^ 40 →
  (∀ c, adv.Calls (Scene.checks {c}) (2 ^ 72)) → adv.Calls Scene.hashes h → Scene.fooled adv ≤ 2 ^ (-103.2 : ℝ) + h * 2 ^ (-219.5 : ℝ)

/-- The code of step 3 at the length `n' = n + 1`: four polynomials of 34 blocks, of which the first `k` have `s + 1` places and the others one more (our order, and our split of the shorter code into 940 and 941), trees of `2^d` leaves, and the map
`trunc(e₀ + ∑ h_b e_b mod X^n' - 1)`. -/
def code [Fact P.Prime] (n s k d : ℕ) : Batch.Code (ZMod P) where
  T := Fin 4 × Fin 34
  Λ := Fin (2 ^ d)
  O := Fin n
  H := Fin 3 → ZMod (n + 1) → ZMod P
  used t := {l | l.val ≤ if t.2.val < k then s else s + 1}
  some _ := ⟨⟨0, mem_filter.2 ⟨mem_univ _, Nat.zero_le _⟩⟩⟩
  coef h o t l := let gap : ZMod (n + 1) := (o.val : ZMod (n + 1)) - ((s + 1) * t.2.val + (t.2.val - k) + l.1.val : ℕ)
    Fin.cases (motive := fun _ => ZMod P) (if gap = 0 then 1 else 0) (fun b => h b gap) t.1
/-- **Lemma P3 toward a corrupt verifier**, on the code of length 122,849 and on that of the private stores, of length 31,991. Each has `4 n'` places. -/
def OnCode : Prop := ∀ [Fact P.Prime], ∀ c ∈ [(122848, 3612, 27, 12), (31990, 939, 3, 10)], let C := code c.1 c.2.1 c.2.2.1 c.2.2.2
  ∑ t, #(C.used t) = 4 * (c.1 + 1) ∧ ∀ (K : Type) [Field K] [Algebra (ZMod P) K] [Fintype K] (e : Module.Basis (Fin 5) (ZMod P) K) (A : C.Verifier K), Fintype.card K = P ^ 5 →
    |chance (A.real e) id - chance (A.ideal e) id| ≤ (A.solver e).advantage + 2 ^ (-200.6 : ℝ)

end Glaze.Vole
