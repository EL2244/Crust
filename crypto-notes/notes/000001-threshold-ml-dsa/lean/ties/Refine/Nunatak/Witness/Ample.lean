import Refine.Nunatak.Proof.Joins.Keygen
import Refine.Nunatak.Witness.Keygen
import Mathlib.Dynamics.PeriodicPts.Lemmas
/-! # The premises on streams and on ML-KEM can be met

A constant stream of ones meets each clause of AmpleEngine and AmpleKeygen, streams of zeros and of 255 fail one, and some
calls meet KemRuns. If Keccak-f is one to one, one kept digit gives as many as a run needs. -/
noncomputable section
namespace Refine.Nunatak.Witness
open Common Rust Fips204.Keccak Function Engine Keygen

theorem kept_one (n : ℕ) : Rule.modq.kept (fun _ => 1) 0 n = 65793 := by
  unfold Rule.kept
  generalize Rule.modq.place (fun _ => 1) 0 n + _ = j
  exact (by decide : 1 + 256 * 1 + 65536 * (1 % 128) = 65793)
theorem ones : Pointed (fun _ => 1) ∧ WordPoint (fun _ => 1) 0 0 ∧ Enough (fun _ _ => 1) ∧ ResiduePoint (fun _ => 1) 0 0 ∧
    ∀ m, digitRule.Serves (fun _ => 1) 0 m ∧ Rule.modq.Serves (fun _ => 1) 0 m := by
  have b := serves_one maskRule fun _ => (by decide : (1 + 256 * 1) &&& 511 < 342)
  have c := serves_one mask'Rule fun _ => (by decide : (1 + 256 * 1) &&& 31 < 18)
  refine ⟨one_pointed, ?_, ⟨modq_one _ _, ⟨b _ _, c _ _⟩, modq_one _ _, modq_one _ _, modq_one _ _⟩,
    ⟨modq_one _ _, fun h => ?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ => ⟨digit_one _ _, modq_one _ _⟩⟩
  · refine ⟨?_, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    rw [show Mldsa.read (fun _ => 1) (0 + 32 * 0) 32 = List.replicate 32 1 from by simp [Mldsa.read]]
    decide +kernel
  · exact absurd h.2 (by simp [eleven, kept_one])
theorem dry : ¬ Pointed (fun _ => 0) ∧ ¬ digitRule.Finds (fun _ => 255) 0 := by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => absurd h (by decide : ¬ (255 + 256 * 255) &&& 3 < 3)⟩
  obtain ⟨a, m, -, x, -⟩ := h 0
  rw [show Mldsa.read (fun _ => 0) a 32 = List.replicate 32 0 from by simp [Mldsa.read]] at x
  exact absurd x (by decide +kernel)
theorem kemMet (K : nunatak.Ext) : ∃ X pk en de, @KemRuns X pk en de :=
  have R := Keygen.Witness.runs K
  let X := Keygen.Witness.XX K
  ⟨X, _, _, _, @KemRuns.mk X _ _ _ (@Runs.sizes X _ R) (@Runs.publicKey X _ R) (@Runs.encaps X _ R) (@Runs.decaps X _ R)⟩

instance : Finite Lane := Finite.of_injective (fun x : BitVec 64 => x.toFin) (fun _ _ h => BitVec.eq_of_toFin_eq h)
instance : Finite State := Finite.of_injective (fun (v : State) (i : Fin 25) => v[i])
  (fun _ _ h => Vector.ext fun i hi => congrFun h ⟨i, hi⟩)
theorem periodic (inj : Injective keccakF) (d M) : ∃ P, 0 < P ∧ ∀ j, sponge 136 d M (j + P) = sponge 136 d M j := by
  obtain ⟨n, hn, e⟩ := inj.mem_periodicPts (absorb 136 (pad 136 d M))
  refine ⟨136 * n, by omega, fun j => ?_⟩
  (rewrite [Fips204.Keccak.sponge_fun]; beta_reduce)
  rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.add_mul_mod_self_left, iterate_add_apply, e.eq]
theorem many {g : ℕ → ℕ} {P : ℕ} (h : ∀ j, g (j + P) = g j) (j m : ℕ) : g (j + P * m) = g j := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, h, ih]
theorem serves_of_finds (R : Rule) (f : Flow) {P : ℕ} (p : 0 < P) (h : ∀ j, R.value f (j + P) = R.value f j)
    (F : R.Finds f 0) (m : ℕ) : R.Serves f 0 m := by
  obtain ⟨t, ht⟩ := F
  have al (k : ℕ) : ∃ a, R.place f 0 k = R.width * a := by
    induction k with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨a, e⟩ := ih
      refine ⟨a + (R.refused f (R.place f 0 k) + 1), ?_⟩
      rw [Rule.place_succ, Nat.mul_add, ← e]; rfl
  intro k _
  obtain ⟨a, e⟩ := al k
  obtain ⟨P, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  refine ⟨t + P * a, ?_⟩
  rw [e, show R.width * a + R.width * (t + P * a) = 0 + R.width * t + (P + 1) * (R.width * a) by ring, many h]
  exact ht
/-- If Keccak-f is one to one, one kept digit gives all. -/
theorem digits (inj : Injective keccakF) (k s n) (F : (Rule.masked 3 3).Finds (flow "keygen-digit" k s n) 0) (m : ℕ) :
    (Rule.masked 3 3).Serves (flow "keygen-digit" k s n) 0 m := by
  have : ∃ P, 0 < P ∧ ∀ j, flow "keygen-digit" k s n (j + P) = flow "keygen-digit" k s n j := by
    (unfold flow prf; rewrite [Fips204.Keccak.kmacXof256_fun]; beta_reduce; rewrite [Fips204.Keccak.cshake256N_fun]; beta_reduce)
    rw [if_neg (by simp)]
    exact periodic inj _ _
  obtain ⟨P, p, h⟩ := this
  refine serves_of_finds _ _ p (fun j => ?_) F m
  show ((flow "keygen-digit" k s n (j + P)).val + 256 * (flow "keygen-digit" k s n (j + P + 1)).val) &&& 3 = _
  rw [show j + P + 1 = j + 1 + P by omega, h, h]; rfl

end Refine.Nunatak.Witness
