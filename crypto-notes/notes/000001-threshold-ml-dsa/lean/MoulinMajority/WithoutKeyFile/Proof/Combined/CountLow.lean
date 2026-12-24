import MoulinMajority.Proof.LinkMachClash
import MoulinMajority.Proof.LinkMachJoin
import MoulinMajority.WithoutKeyFile.Proof.Combined.Count
import MoulinMajority.WithoutKeyFile.Proof.RealNCount
import MoulinMajority.WithoutKeyFile.Proof.RealNKept
open Common Common.Hop MoulinMajority.Linking MoulinMajority.Linking.Join MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.WithoutKeyFile.OnBytes
open Classical Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.ByteMove MoulinMajority.WithoutKeyFile.OnBytes.Count
open Common (Gains)
open Shared.Gauss.Tool

theorem low_of {G : Setup} {k : Kit G} (ok : k.Ok) {B : Linking.Above G Bool} {v : Gains} {N S : ℕ}
    (u : (v.under (2 * ·) (2 ^ 3 * (N + 2))).Bounds Vault.isOra B) (s : Common.Sends Vault.isOra B S) (l : 256 * S ≤ calls N)
    (kept : (mach k lastB fun b σ => Log.verdict b σ.1.2 ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit).chance B = 0) :
    (shut k).chance (((vault false _ Bool).comp (core lastB)).run B) ≤ slack v N := by
  have c1 := clash G k Bool lastB ok _ _ _ (calls N - 2 ^ 3 * (N + 2)) u s (by unfold calls at *; omega)
  have c2 := hit G k Bool lastB ok _ _ s
  have e1 : calls N - 2 ^ 3 * (N + 2) + 1 * (2 ^ 3 * (N + 2)) = calls N := by unfold calls; omega
  simp only [Gains.under, e1, mul_one] at c1
  have c3 : ((256 : ℝ) * S) ^ 2 / 2 ^ 513 ≤ (calls N : ℝ) ^ 2 / 2 ^ 513 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by exact_mod_cast l) 2) (by positivity)
  have t1 := joined G k Bool lastB ok B
  have t2 := mach_split k lastB (f := fun b σ => Log.verdict b σ.1.2)
    (f₁ := fun b σ => Log.verdict b σ.1.2 ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit) (f₂ := fun _ σ => σ.1.2.2.Clash ∨ σ.2.hit)
    (fun b σ h => by tauto) B
  have t4 := mach_split k lastB (f := fun _ σ => σ.1.2.2.Clash ∨ σ.2.hit) (fun b σ h => h) B
  unfold slack
  generalize (2 : ℝ) ^ 513 = p at *
  linarith
theorem probeLow : ProbeLow := fun G k α _ B v M ok hv hM => by
  obtain ⟨u, s, -⟩ := wire_counts k ok probe_light hM hv (N := big M) (by unfold big; omega) lastB
  obtain ⟨u', s', -⟩ := Tie.tied_counts k ok B v M hv hM
  rw [aboveKeyed_eq, composes (L := wireKeyed k α), aboveTied, composes (L := wireTied k α)]
  refine ⟨low_of ok u s ?_ (keptKeyed G k α ok B), low_of ok u' s' (by unfold calls; omega) (keptTied ok B)⟩
  unfold calls big
  generalize M ^ 2 = Q
  omega
end MoulinMajority.WithoutKeyFile.OnBytes
