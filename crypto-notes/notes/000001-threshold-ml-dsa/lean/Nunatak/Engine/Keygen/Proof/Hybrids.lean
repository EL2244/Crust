import Nunatak.Engine.Keygen.Proof.Games
import Nunatak.Engine.Keygen.Proof.Hybrids.Kem
import Nunatak.Engine.Keygen.Proof.Hybrids.Pair
/-! # The hybrids over the runs and the keys

The real game passes run by run to the game in which each honest pair takes a uniform shared secret, at the cost of ML-KEM's
failures and the advantage of the solver against IND-CCA for each run. Then the pair keys and the records come from random
functions, at the cost of the two solvers against `F` under many keys. -/
noncomputable section
namespace Nunatak.Engine.Keygen
open Classical Finset Function Common Common.Channels Nunatak.Protocol Hybrids
open scoped ENNReal
variable {G : FieldQ} {κ : Kem} {Yb : Type} [Fintype Yb] [Nonempty Yb] (F : Str32 → Name → Yb × KRec G) (c : Party)
  (expandA : Rho → Mat) (A : Adversary G κ Yb)

namespace Hybrids
/-- The chance of the guess in the game with the given modes and no outer calls. -/
def chance (mode : ℕ → Mode G κ Yb Empty fun e => e.elim) : ℝ :=
  (wins (both (ro Call.law) noCalls) (playWith F c expandA mode A) (fun _ => none, ())).toReal
/-- The modes with a uniform secret in the runs before run `k`, and real runs from it on. -/
def modeH (k j : ℕ) : Mode G κ Yb Empty fun e => e.elim := if j < k then modeU else .real

theorem real_eq : realPr F c expandA A = chance F c expandA A (modeH 0) :=
  wins_plain Call.law _ (fun _ => rfl) _
theorem sim_eq : simPr F c expandA A = chance F c expandA A fun _ => .sim := by
  rw [simPr, simRun, ← via_map]
  exact wins_plain Call.law _ (fun _ => rfl) _
theorem last_eq {n : ℕ} (hn : A.Calls isStart n) : chance F c expandA A (modeH n) = chance F c expandA A fun _ => modeU := by
  unfold chance playWith
  rw [serve_host_congr F c expandA (n := n) (mode₁ := modeH n) (mode₂ := fun _ => modeU) (fun j hj => if_pos hj) A hn (by simp)]
theorem shared_eq : prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfShared F c expandA A) =
    chance F c expandA A (fun _ => modeU) - chance F c expandA A fun _ => modeV := by
  unfold prfMany chance toPrfShared
  rw [pr_underKeys, pr_random, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl,
    shared_real, shared_random]
  rfl
theorem pair_eq : prfMany (O := Empty) (RO := fun _ => Unit) .closed F (toPrfPair F c expandA A) =
    chance F c expandA A (fun _ => modeV) - chance F c expandA A fun _ => .sim := by
  unfold prfMany chance toPrfPair
  rw [pr_underKeys, pr_random, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl, wins_aside _ _ _ (fun _ => rfl) fun _ => rfl,
    pair_real, pair_random]
  rfl

/-- The decapsulation oracle of IND-CCA on the planted values. -/
def decapsHost (z : Plant κ) (y : κ.CT) (t : Unit) : PMF (Option Str32 × Unit) :=
  .pure (if y = z.ct then none else some (κ.decaps (κ.keygen z.1).2 y), t)
/-- The chance of the solver's guess with the challenge on the planted values and the secret `K`. -/
def planted (k : ℕ) (z : Plant κ) (K : Str32) : ℝ≥0∞ :=
  wins (both (ro Call.law) (decapsHost z)) (playWith F c expandA (ccaModes k z.ek z.ct K) A) (fun _ => none, ())
theorem cca_eq (k : ℕ) : κ.drawn.cca .closed (toCca F c expandA A k) =
    (mean (unif (Plant κ)) fun z => planted F c expandA A k z (κ.encaps z.ek z.2.1).2).toReal -
      (mean (unif (Plant κ)) fun z => planted F c expandA A k z z.2.2).toReal := by
  have one (z : Plant κ) (K : Str32) (v : (x : Empty ⊕ κ.CT) → Prog Empty (fun _ => Unit) (Two (fun _ => Unit) (fun _ => Option Str32) x))
      (hv : ∀ y, v (.inr y) = if y = z.ct then pure none else some <$> pure (κ.decaps (κ.keygen z.1).2 y)) :
      mean (lawWith shut ((toCca F c expandA A k (z.ek, z.ct, K)).via v) ()) (fun r => ind r.1) =
        planted F c expandA A k z K := by
    refine (congrArg (fun p => mean p fun r => ind r.1) (lawWith_via v _ ())).trans ?_
    refine (wins_aside Call.law _ _ (fun _ => rfl) (fun _ => rfl) _ _).trans ?_
    unfold planted
    congr 2
    funext y t
    rw [hv, decapsHost]
    split <;> rfl
  simp only [Common.Kem.cca, pr_closed, wins, Kem.drawn, bind_map_left, mean_lawWith_sample_seq, mean_unif_prod]
  refine congrArg₂ (· - ·) (congrArg ENNReal.toReal ?_) (congrArg ENNReal.toReal ?_) <;>
    refine mean_congr _ fun a _ => mean_congr _ fun b _ => mean_congr _ fun u _ => ?_
  · exact one (a, b, u) _ _ fun _ => rfl
  · exact one (a, b, u) _ _ fun _ => rfl
theorem kem_le (k : ℕ) : |chance F c expandA A (modeH k) - chance F c expandA A (modeH (k + 1))| ≤
    κ.fails + |κ.drawn.cca .closed (toCca F c expandA A k)| := by
  have e₁ : modeH (G := G) (κ := κ) (Yb := Yb) k = modeL k .real := funext fun j => by
    unfold modeH modeL; split_ifs <;> rfl
  have e₂ : modeH (G := G) (κ := κ) (Yb := Yb) (k + 1) = modeL k .uniform := funext fun j => by
    unfold modeH modeL; split_ifs <;> first | rfl | omega
  obtain ⟨f, f₁, f₂, f₃⟩ := kem_step c F expandA (ro Call.law) k .real (fun z => (κ.encaps z.ek z.2.1).2) decapsHost A
    fun _ => none
  obtain ⟨g, g₁, -, g₃⟩ := kem_step c F expandA (ro Call.law) k .uniform (fun z => z.2.2) decapsHost A fun _ => none
  have a := abs_mean_sub_le_bad (unif (Plant κ)) (g := fun z => planted F c expandA A k z (κ.encaps z.ek z.2.1).2)
    (ok := fun z => κ.decaps (κ.keygen z.1).2 z.ct = (κ.encaps z.ek z.2.1).2) f₂ (fun _ => wins_le_one _ _)
    fun z hz => f₃ z (.inl ⟨rfl, rfl, hz⟩)
  have b : (mean (unif (Plant κ)) fun z => ind (¬ κ.decaps (κ.keygen z.1).2 z.ct = (κ.encaps z.ek z.2.1).2)).toReal =
      κ.fails := by
    unfold Kem.fails
    simp only [mean_unif_prod, Plant.ct, Plant.ek, mean_const]
  have d : g = fun z => planted F c expandA A k z z.2.2 := funext fun z => g₃ z (.inr ⟨rfl, rfl⟩)
  rw [b] at a
  rw [cca_eq, chance, chance, e₁, e₂, f₁, g₁, d]
  exact (abs_sub_le _ _ _).trans (add_le_add_left a _)
end Hybrids

/-- **The hybrids over the runs and the keys.** -/
theorem hybrids : HybridsClaim := by
  intro G κ Yb _ _ F expandA c A n hn
  have chain (m : ℕ) : |chance F c expandA A (modeH 0) - chance F c expandA A (modeH m)| ≤
      ∑ k ∈ range m, (κ.fails + |κ.drawn.cca .closed (toCca F c expandA A k)|) := by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ]; exact (abs_sub_le _ _ _).trans (add_le_add ih (kem_le F c expandA A m))
  have h := chain n
  rw [last_eq F c expandA A hn] at h
  rw [real_eq, sim_eq, shared_eq, pair_eq]
  refine (abs_sub_le _ (chance F c expandA A fun _ => modeV) _).trans ?_
  have := abs_sub_le (chance F c expandA A (modeH 0)) (chance F c expandA A fun _ => modeU) (chance F c expandA A fun _ => modeV)
  linarith

end Nunatak.Engine.Keygen
