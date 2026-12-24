import Common.Laws
import MoulinUnaided.Statement.ProgramsGive
import MoulinUnaided.Whole.Mac
open Common Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal times conj)
open scoped ENNReal

def Inverts : Prop := ∀ (S : Type) [AddCommGroup S] [Module Fp S] (a : Fin 256 → S), intt (ntt a) = a ∧ ntt (intt a) = a
def Pairs : Prop := ∀ (a b : ℤ) (x s : Pair), slots a b (modP x) (modP s) = ntt fun k => (paired a b x s k : Fp)
def Meets : Prop := ∀ (A : Mat) (s : Pair) qm (j : Fin 6) k, ntt (poly (opened A s qm) j) k =
  ∑ e, ntt (entryP A j e) k * ntt (poly (modP s).1 e) k + ntt (poly (rest s qm) j) k
theorem _root_.Moulin.Proof.Class.divides (c : Proof.Class) : ∃ n : ℕ, c.row.sc2 = n * c.row.sc1 := by cases c <;> exact ⟨4, rfl⟩
def Gates : Prop := ∀ (r : Proof.Row) (c : Chal) (x s : Pair) (gn : ℕ) (gr : Fp) (m d : KeyVec Fp), (∃ n : ℕ, r.sc2 = n * r.sc1) →
  m + d = plain r s →
  testAt r c d + ∑ p, testCo r c d p * gateOn r m x gn gr p = (logRatio r x s c : ℤ) + gn + gr
def Cells : Prop := ∀ (r : Proof.Row) (gv gr : Fp),
  ∑ j : Fin 120 with Admitted r gv j.val, hots gr j = if Accepts r gv gr then 1 else 0
def Spreads : Prop := Fintype.card Moulin.F = Moulin.P ^ 3 ∧ ∀ (ι : Type) [Fintype ι] (e : ι → Moulin.F) (F : Moulin.F → ℝ≥0∞), e ≠ 0 →
  avg (unif (ι → Moulin.F)) (fun α => F (∑ i, α i * e i)) = avg (unif Moulin.F) F
def Shifts : Prop := ∀ (v : KeyVec Fp) (x : Auth Fp), let k (tk : Fin 3 → Fp) : Auth Fp := .of v tk (tagged tk v)
  (∀ tk b, (k tk).miss b = 0) ∧ (∀ tk, x ≠ 0 → x.v = 0 → (∀ b, (k tk + x).miss b = 0) → x.ratio = v) ∧
  (x.v ≠ 0 → ∀ tk tk', (∀ b, (k tk + x).miss b = 0) → (∀ b, (k tk' + x).miss b = 0) → tk = tk')
def cov (v : Moulin.F) (α : Fin 429 → Moulin.F) : Vec 5 Fp := lay fun i => ext (coords v) (spot i) • α i
def Covers : Prop := (∀ (c : Fp) (a a' : Fin 3 → Fp) x, ext (c • a + a') x = c * ext a x + ext a' x) ∧
  (∀ (a : Fin 3 → Fp) (l : Fin 3), ext a (spot l) = a l) ∧ (∀ x x', lay (x + x') = lay x + lay x') ∧ (∀ α, cov 0 α = 0) ∧
  ∀ v ≠ 0, ∀ F : Vec 5 Fp → ℝ≥0∞, avg (unif (Fin 429 → Moulin.F)) (fun α => F (cov v α)) = avg (unif (Vec 5 Fp)) F
def CurvesOn (F : Type) [CommRing F] [Inv F] : Prop := ∀ (G : Setup) ρ (V : Type) [AddCommGroup V] [Module F V], G.Ok →
  (∀ (k : V) ψ, ∀ c ∈ G.on ρ ∩ G.C, curve F ρ k ψ c = 0) ∧
  (∀ (k k' : V) ψ ψ' (j : Party G), curve F ρ (k + k') (ψ + ψ') j = curve F ρ k ψ j + curve F ρ k' ψ' j) ∧
  ∀ (k : V) ψ (P : Finset (Party G)), P ⊆ G.on ρ → G.t ρ ≤ #P → ∑ j ∈ P \ G.C, weight F P j • curve F ρ k ψ j = k
def Curves : Prop := CurvesOn Fp ∧ CurvesOn Fq
def Reads : Prop := (∀ (s : Both Fp) gm, (KeyVec.of s gm).s = s ∧ (KeyVec.of s gm).gm = gm) ∧
  (∀ e : Signs, InRange (keyOf e)) ∧ ∀ s : Pair, InRange s → (fun i => ((modP s).1 i).valMinAbs, fun i => ((modP s).2 i).valMinAbs) = s
def Reduces : Prop := ∀ (A : Mat) (s : Pair) qm, InRange s → (∀ c, (opened A s qm c).val < 2 ^ 20 * q) →
  reduced (opened A s qm) = Common.image A s
end MoulinUnaided.Box
