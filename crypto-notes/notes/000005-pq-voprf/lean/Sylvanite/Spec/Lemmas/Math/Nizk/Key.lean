import Sylvanite.Spec.Lemmas.Math.Nizk.KeyRel
import Sylvanite.Spec.Math.Nizk.Adapter
import Sylvanite.Spec.Math.Nizk.NumCheck
import Sylvanite.Spec.Math.Nizk.TailBSound
import Sylvanite.Spec.Math.Nizk.TailBZk
import Sylvanite.Spec.Lemmas.Math.PkCert.Privacy
import Sylvanite.Spec.Lemmas.Math.Projection.Front
import Sylvanite.Spec.Math.Renyi.Mask
import Sylvanite.Spec.Lemmas.Math.Sample.Prob
/-!
The KeyGen witness relation `Hon`, a test for primitive 2N-th roots of unity mod an odd prime with N a power of two,
and the constraint count `nc_eq`.
-/
open ENNReal Matrix
namespace Sylvanite.Nizk.KeyCfg
open Math.PkCert Sylvanite.Neg KeyLayout
variable {P : Params} (c : KeyCfg P)

/-- The witnesses that KeyGen proves. -/
def Hon (H : Hashes P) (pk : PubKey H) (A : P.MatA) (w : P.PkWit) : Prop :=
  w.Encrypts ⟨pk.mat, A⟩ ∧ c.C.Test w

end Sylvanite.Nizk.KeyCfg

namespace Sylvanite.Nizk
variable {P : Params}

theorem primitive_of_root {q N : ℕ} [Fact q.Prime] (n : ℕ) {ψ : ZMod q} (hq : q ≠ 2)
    (hN : N = 2 ^ n) (h : ψ ^ N = -1) : IsPrimitiveRoot ψ (2 * N) := by
  subst hN
  have ho : orderOf ψ = 2 ^ (n + 1) :=
    orderOf_eq_prime_pow (by rw [h]; exact neg_one_ne_one hq) (by rw [pow_succ, pow_mul, h]; simp)
  rw [← pow_succ', ← ho]; exact IsPrimitiveRoot.orderOf ψ

namespace KeyLayout
variable (L : KeyLayout P) (l : ℕ)
/-- The number of constraints, as SPEC 8.2 counts them (without the projection rows). -/
theorem nc_eq : L.nc = (P.e + 1) * (P.N - P.d) + (P.n + P.m) * ((P.e + 1) * P.m * P.N)
    + ((2 * gl P L.C.g₀ + 1) + (2 * gl P L.C.g₁ + 1) + (2 * gl P L.C.g₂ + 1))
    + (L.nr * L.k - L.bo₀) := by
  have hs := Math.PkCert.s_pos P
  have h1 : ((List.range P.N).filter fun j => ¬ P.s ∣ j).length = P.N - P.d := by
    have a := List.length_eq_length_filter_add (l := List.range P.N) fun j => decide (P.s ∣ j)
    have b : ((List.range P.N).filter fun j => decide (P.s ∣ j)).length = P.d := by
      have e : (Finset.range P.N).filter (P.s ∣ ·) = (Finset.range P.d).image (P.s * ·) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, P.hN]
        exact ⟨fun ⟨h, c, hc⟩ => ⟨c, lt_of_mul_lt_mul_left' (hc ▸ h), hc.symm⟩,
          fun ⟨c, h, hc⟩ => hc ▸ ⟨Nat.mul_lt_mul_of_pos_left h hs, c, rfl⟩⟩
      have := congrArg Finset.card e
      rwa [Finset.card_image_of_injective _ (mul_right_injective₀ hs.ne'), Finset.card_range] at this
    simp only [List.length_range, decide_not] at a ⊢
    omega
  have h2 : ∀ {ι} [Fintype ι] G (idx : ι → Elem P) a b,
      (L.grpCons G idx a b).length = 2 * gl P G + 1 := fun G idx a b => by
    unfold grpCons gl; split <;> simp; omega
  simp only [nc, cons, List.length_append, h2, consSub, consU, consV, consBit, cols,
    List.length_flatMap, List.length_map, List.length_range, List.length_range', h1,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  ring

end KeyLayout
end Sylvanite.Nizk
