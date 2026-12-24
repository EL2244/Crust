import SeedEngine.Statement.Rows
import SeedEngine.Proof.Sharing
import SeedEngine.Proof.CheckLevel

/-! # From wires to rows, the check on points, and weights by groups -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common Points
open scoped ENNReal

theorem wires : Wires := by
  intro H σ _ f s k y v h
  induction h with
  | source k F p =>
    exact ⟨(shares_point (k.isSlot s) _ _).congr (fun _ _ => rfl) (by simp), k.W.sum_mem fun U _ => k.up_mem _⟩
  | reply k e => exact ⟨Shares.const _ _ _ _ _, k.up_mem e⟩
  | constant k c hc => exact ⟨Shares.const _ _ _ _ _, hc⟩
  | given k y v h hv => exact ⟨h, hv⟩
  | add _ _ a b => exact ⟨a.1.add b.1, add_mem a.2 b.2⟩
  | map h _ a => exact ⟨a.1.map h, h.value _ a.2⟩

theorem rowTrue : RowTrue := by
  intro H σ T U Λ _ _ _ _ k φ c test f P s x y x₀ y₀ s' w w₀ e hx hy hw hP
  have hx := fun t => wires _ _ _ _ _ _ _ (hx t)
  have hy := fun t => wires _ _ _ _ _ _ _ (hy t)
  have hw := fun u => wires _ _ _ _ _ _ _ (hw u)
  rw [oneValue H σ T U k f P s x y x₀ y₀ s' w w₀ (fun t => (hx t).1.of_univ _) (fun t => (hy t).1.of_univ _)
      (fun u => (hw u).1.of_univ _) hP,
    test _ (sub_mem (add_mem (sum_mem fun t _ => mul_mem (hx t).2 (hy t).2) (sum_mem fun u _ => (hw u).2)) (k.up_mem e)),
    map_sub, k.pr_up, sub_eq_zero, eq_comm]

theorem bitWires : BitWires := by
  intro H σ Λ _ k φ two test w hw
  have zero : ∀ v ∈ k.W, φ v = 0 ↔ k.pr v = 0 := fun v hv => by simpa using test v hv
  split_ifs with h
  · exact (zero w hw).2 h
  · have one : k.pr 1 ≠ 0 := fun e => h ((zero w hw).1 (by
      rw [← mul_one w, map_mul, (zero 1 k.W.one_mem).2 e, mul_zero]))
    obtain ⟨b, -, hb⟩ := (Nat.card_eq_two_iff' (0 : k.V)).1 (Nat.card_eq_fintype_card.trans two)
    have := (zero (w - 1) (sub_mem hw k.W.one_mem)).2 (by rw [map_sub, hb _ h, hb _ one, sub_self])
    rwa [map_sub, map_one, sub_eq_zero] at this

namespace Rows
variable {H σ Λ : Type} [CommRing Λ] {π : Points H Λ} {a : σ → Λ} {M : Set H} {f : ℕ}

theorem shares_fold {b : Λ} {X : H → ℕ → Λ} {X₀ : ℕ → Λ} (h : ∀ i, π.Shares b M f (fun j => X j i) (X₀ i)) (ν : ℕ → Λ) (n B : ℕ)
    (z : Λ) (i : ℕ) : π.Shares b M f (fun j => fold ν n B (X j) z i) (fold ν n B X₀ z i) :=
  Shares.sum _ fun _ _ => (h _).const_mul _

variable {c : H → Triple σ Λ} {c₀ : Triple σ Λ}

theorem shared_next (h : Triple.Shared π a M f c c₀) (ν : ℕ → Λ) (b B : ℕ) (s₀ : σ) {g : H → ℕ → Λ} {g₀ : ℕ → Λ}
    (hg : ∀ m, π.Shares (a s₀) M f (fun j => g j m) (g₀ m)) (z : Λ) :
    Triple.Shared π a M f (fun j => (c j).next ν b B s₀ (g j) z) (c₀.next ν b B s₀ g₀ z) := fun s => by
  refine ⟨shares_fold (h s).1 ν b B z, shares_fold (h s).2.1 ν b B z, ((h s).2.2.const_mul _).add ?_⟩
  by_cases e : s = s₀
  · subst e
    simp only [if_true]
    exact (Shares.sum _ fun m _ => (hg m).const_mul _).sub ((Shares.sum _ fun m _ => hg m).const_mul _)
  · simp only [if_neg e]
    exact Shares.zero ..

theorem shared_levels (h : Triple.Shared π a M f c c₀) (ν : ℕ → Λ) (s₀ : σ) (bs : List ℕ) {g : H → ℕ → ℕ → Λ} {g₀ : ℕ → ℕ → Λ}
    (hg : ∀ l m, π.Shares (a s₀) M f (fun j => g j l m) (g₀ l m)) (z : ℕ → Λ) :
    Triple.Shared π a M f (fun j => Triple.levels ν s₀ bs (c j) fun l => (g j l, z l))
      (Triple.levels ν s₀ bs c₀ fun l => (g₀ l, z l)) := by
  induction bs generalizing c c₀ g g₀ z with
  | nil => exact h
  | cons b bs ih => exact ih (shared_next h ν b bs.prod s₀ (hg 0) (z 0)) (fun l => hg (l + 1)) fun l => z (l + 1)

theorem shares_tested (h : Triple.Shared π a M f c c₀) (x : σ → Λ) (i : Option σ) (s : σ) :
    π.Shares (a s) M f (fun j => (c j).tested x i s) (c₀.tested x i s) := by
  cases i with
  | none => exact (((h s).2.1 0).const_mul _).sub (h s).2.2
  | some t => exact Shares.ite _ (((h s).1 0).sub_const _) (Shares.zero ..)
end Rows

theorem levelShares : LevelShares := fun _ _ _ _ _ _ _ _ ν s₀ _ _ h =>
  ⟨fun b B z s => Shares.sum (range B) fun i _ => (Rows.shares_fold (h s).1 ν b B z i).mul_two (Rows.shares_fold (h s).2.1 ν b B z i),
    fun bs _ _ z hg => ⟨Rows.shared_levels h ν s₀ bs hg z, Rows.shares_tested (Rows.shared_levels h ν s₀ bs hg z)⟩⟩

/-- True kept values keep an error of zero through all levels. -/
theorem error_of_kept {σ Λ : Type} [Fintype σ] [CommRing Λ] {ν : ℕ → Λ} (hν : Nodes ν) (s₀ : σ) (bs : List ℕ)
    (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8) (c : Triple σ Λ) (step : ℕ → (ℕ → Λ) × Λ) (h0 : c.error bs.prod = 0)
    (hk : c.Kept ν s₀ bs step) : (Triple.levels ν s₀ bs c step).error 1 = 0 := by
  induction bs generalizing c step with
  | nil => exact h0
  | cons b bs ih =>
    refine ih (fun b h => hb b (by simp [h])) _ _ ?_ hk.2
    rw [Check.error_next_true hν (hb b (by simp)).1 (hb b (by simp)).2 _ c s₀ hk.1, ← List.prod_cons, h0, mul_zero]

theorem truePasses : TruePasses := fun _ _ _ _ _ hν s₀ bs hb c step h0 hk =>
  (Check.tested_eq_zero_iff _ _).2 ⟨error_of_kept hν s₀ bs hb c step h0 hk, fun _ => rfl⟩

theorem groups : Groups := by
  intro Λ A B R _ _ _ _ _ _ group scale row h sep
  let s : A × Option B → Λ := fun q => ∑ p with group p = q, scale p * row p
  let col : (B → Λ) → A → Λ := fun β a => ∑ o : Option B, (o.map β).getD 1 * s (a, o)
  have e (α : A → Λ) (β : B → Λ) : ∑ p, weigh group scale (α, β) p * row p = ∑ a, α a * col β a := by
    simp only [col, s, mul_sum, ← sum_product', univ_product_univ]
    rw [← sum_fiberwise univ group]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p hp => ?_
    obtain rfl : group p = q := (mem_filter.1 hp).2
    rw [weigh]
    ring
  obtain ⟨p₀, hp⟩ := Function.ne_iff.1 h
  have ne : s (group p₀) ≠ 0 := fun z => hp (sep _ z p₀ rfl)
  have split (β : B → Λ) (a : A) : col β a = ∑ b, β b * s (a, some b) + s (a, none) := by
    simp [col, Fintype.sum_option, add_comm]
  have lone (z : ∀ b, s ((group p₀).1, some b) = 0) (β : B → Λ) : col β ≠ 0 := fun k => by
    have := congrFun k (group p₀).1
    simp only [split, z, mul_zero, sum_const_zero, zero_add, Pi.zero_apply] at this
    rcases o : (group p₀).2 with _ | b
    · exact ne (by rw [← this, ← o])
    · exact ne (by rw [← z b, ← o])
  have inner (β : B → Λ) (hβ : col β ≠ 0) :
      mean (unif (A → Λ)) (fun α => ind (∑ p, weigh group scale (α, β) p * row p = 0)) ≤ 1 / residues Λ := by
    simpa only [e] using (blinds Λ A (col β)).2 hβ 0
  have first : mean (unif (B → Λ)) (fun β => ind (col β = 0)) ≤ 1 / residues Λ := by
    by_cases z : ∀ b, s ((group p₀).1, some b) = 0
    · exact mean_le _ fun β _ => (ind_neg (lone z β)).le.trans zero_le
    · refine (mean_ind_mono _ fun β _ hβ => ?_).trans
        ((blinds Λ B fun b => s ((group p₀).1, some b)).2 (fun k => z (congrFun k)) (-s ((group p₀).1, none)))
      exact eq_neg_of_add_eq_zero_left ((split β _).symm.trans (congrFun hβ _))
  intro chance
  simp only [chance]
  rw [mean_unif_prod, mean_comm]
  refine ⟨(mean_le_add_bad _ (g' := fun _ => 1 / residues Λ) (B := fun β => col β = 0)
    (fun _ => mean_ind_le_one ..) fun β _ hβ => inner β hβ).trans ?_, fun none => mean_le _ fun β _ => inner β (lone (fun b => ?_) β)⟩
  · rw [mean_const, show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_div]
    gcongr
  · exact sum_eq_zero fun p hp => by simpa [(mem_filter.1 hp).2] using none p

theorem lanes : Lanes := by
  intro V Λ L A B R _ _ _ _ θ free group lane row apart small a zero p hp
  rcases o : lane p with _ | l
  · rw [sum_eq_single p (fun p' h ne => ?_) fun h => absurd (by simp [hp]) h] at zero
    · simpa [o] using zero
    · obtain ⟨_, _, -, k, -⟩ := apart p' p ne ((mem_filter.1 h).2.trans hp.symm)
      simp [o] at k
  · let G := {p' // group p' = a}
    have all (q : G) : ∃ l', lane q.1 = some l' := by
      by_cases e : q.1 = p
      · exact ⟨l, e ▸ o⟩
      · obtain ⟨l', _, k, -⟩ := apart q.1 p e (q.2.trans hp.symm)
        exact ⟨l', k⟩
    choose ln hl using all
    choose v hv using fun q : G => small q.1 (by simp [hl q])
    have inj : Injective ln := fun q q' e => by
      by_contra ne
      obtain ⟨_, _, k, k', d⟩ := apart q.1 q'.1 (fun z => ne (Subtype.ext z)) (q.2.trans q'.2.symm)
      rw [hl] at k k'
      exact d ((Option.some.inj k).symm.trans (e.trans (Option.some.inj k')))
    rw [sum_subtype (p := fun p' => group p' = a) _ (by simp)] at zero
    have := Fintype.linearIndependent_iff.1 (free.comp ln inj) v
      ((sum_congr rfl fun q _ => by simp [hl q, ← hv q, Algebra.smul_def, mul_comm]).trans zero) ⟨p, hp⟩
    rw [show row p = algebraMap V Λ (v ⟨p, hp⟩) from (hv ⟨p, hp⟩).symm, this, map_zero]

end SeedEngine.Proof
