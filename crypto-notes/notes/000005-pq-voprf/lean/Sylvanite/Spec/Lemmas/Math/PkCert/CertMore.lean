import Sylvanite.Spec.Math.PkCert.Cert
/-!
Field constraints `Rel` and integer bounds `Le` for a group; `Test` gives `Le`, and `Rel` when N = 2^n = 2h; with
`ok`, `Le` bounds `2^κ * frobSq` by `up` at each of the first `h` roots.
-/
namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {N h q : ℕ} [NeZero N] {ι : Type} [Fintype ι]

namespace Grp
variable (G : Grp)

/-- Constraints 5 and 6 of SPEC.md 8.2 for the group with elements `E`. -/
def Rel {F : Type} [Field F] {ψ : F} (hψ : IsPrimitiveRoot ψ (2 * N)) (n h κ : ℕ) (T : ℕ → ℤ)
    (E : ι → Neg F N) : Prop :=
  if G.spectral then
    ∃ g : ℕ → F,
      (∀ c < h, pairSum hψ n E c =
        g 0 + ∑ j ∈ Ico 1 h, (nttPoint n ψ c ^ j + (nttPoint n ψ c)⁻¹ ^ j) * g j) ∧
      IsBits G.fb ((G.F2 : F) - g 0) ∧ ∀ i < h, IsBits G.nb ((G.bd i : F) - tabSum N h κ T g i)
  else IsBits G.fb ((G.F2 : F) - (h : F)⁻¹ * ∑ c ∈ range h, pairSum hψ n E c)

/-- Every certificate value is non-negative. -/
def Le (h κ : ℕ) (T : ℕ → ℤ) (E : ι → Neg ℤ N) : Prop :=
  nsqV E ≤ G.F2 ∧ (G.spectral → ∀ i < h, tabSum N h κ T (cf (gram E)) i ≤ G.bd i)

variable {G} {n κ : ℕ} {T : ℕ → ℤ} {B2 : ℤ}

theorem Test.le {E : ι → Neg ℤ N} (H : G.Test h κ T E) : G.Le h κ T E :=
  ⟨by have := H.1.1; rw [cf_gram_zero] at this; omega,
    fun hs i hi => by have := (H.2 hs i hi).1; omega⟩

/-- Completeness: a family that passes the integer test satisfies the constraints. -/
theorem Test.rel {F : Type} [Field F] {ψ : F} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n)
    (hN : N = 2 * h) {E : ι → Neg ℤ N} (H : G.Test h κ T E) :
    G.Rel hψ n h κ T fun a => cast F (E a) := by
  have hN0 := NeZero.ne N
  rw [Rel]
  split_ifs with hs
  · refine ⟨fun j => ((cf (gram E) j : ℤ) : F), fun c hc => pairSum_cast hψ hn hN E (by omega),
      by simpa using isBits_int (A := F) H.1, fun i hi => ?_⟩
    rw [tabSum_cast (g' := cf (gram E)) (by omega) fun _ _ => rfl]
    exact_mod_cast isBits_int (A := F) (H.2 hs i hi)
  · rw [cf_gram_zero_pairSum hψ hn hN, ← map_gram, cf_eq _ (Nat.pos_of_ne_zero hN0), coeff_map,
      ← cf_eq, eq_intCast]
    exact_mod_cast isBits_int (A := F) H.1

/-- Non-negative certificate values bound the group at the first `h` embeddings; the others are their conjugates. -/
theorem Le.frobSq_le (hN : N = 2 * h) (hT : CosTable N κ T) (hok : G.ok h q κ B2 = true)
    {E : ι → Neg ℤ N} (H : G.Le h κ T E) :
    ∀ k < h, 2 ^ κ * frobSq E _ (root_pow k) ≤ G.up h κ k := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at hok
  intro k hk
  rw [up]
  split_ifs with hs
  · obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hok.2.resolve_left (by simp [hs])
    exact_mod_cast frobSq_le_of_tabSum hN E hT H.1 (H.2 hs) a b c d (fun k hk => (e k hk).1) k hk
  · have hFr : (nsqV E : ℝ) ≤ G.F2 := by exact_mod_cast H.1
    push_cast
    exact mul_le_mul_of_nonneg_left ((frobSq_le_half hN E _).trans
      (mul_le_mul_of_nonneg_left hFr (Nat.cast_nonneg _))) (by positivity)

end Grp
end Sylvanite.Math.PkCert
