import Freshet.Proof.Late.Tracked
import Freshet.Proof.Late.Fits
import Common.Ladder.Proof.Verify
/-! # The forged point is unset, or it is the point of one slot that did not answer

A win needs challenges that fit the budget, and these are all kept. A set point is the point of a bound slot. That slot has
the forged digest, so it did not answer, and no other slot has its point. -/
noncomputable section
namespace Freshet.Core.Late
open Common Common.Ladder ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal
variable {S : Signer} {α : Type}

/-- A union bound after a common first part. -/
theorem oddsAt_split (s : Finset ℕ) (q : P α) (T) {f f₀ : α → P Prop} {fs : ℕ → α → P Prop}
    (h : ∀ r ∈ (lawWith (ro fun _ => unif Out) q T).support,
      oddsAt (f r.1) r.2 ≤ oddsAt (f₀ r.1) r.2 + ∑ n ∈ s, oddsAt (fs n r.1) r.2) :
    oddsAt (q >>= f) T ≤ oddsAt (q >>= f₀) T + ∑ n ∈ s, oddsAt (q >>= fs n) T := by
  simp only [oddsAt_seq]
  rw [← mean_sum, ← mean_add]
  exact mean_mono _ h
theorem oddsAt_zero {p : P Prop} (h : Leaves (¬ ·) p) (T) : oddsAt p T = 0 :=
  (mean_ind_eq_zero _ _).2 (lawWith_leaves h T)

theorem test_split (a : Rho × Mat) (cs : ℕ → Fin 256 → ℤ) (out : Bytes × Salt × Sig) {st : Sim} (h : Tracked S st) (T) :
    oddsAt (test S a cs out st) T ≤
      oddsAt (passes a Unset out st) T + ∑ n ∈ range S.cap, oddsAt (passes a (Only n) out st) T := by
  unfold test passes
  rcases st.t with _ | t
  · exact (oddsAt_zero (p := pure False) id T).le.trans zero_le
  simp only [recompute_eq, LawfulMonad.bind_assoc, pure_bind]
  refine oddsAt_split _ _ _ fun ok _ => oddsAt_split _ _ _ fun mu _ => ?_
  rw [← oddsAt_unread (look st.table out.2.2.ct)]
  refine oddsAt_split _ _ _ fun o _ => ?_
  simp only [oddsAt_pure]
  refine (ind_mono fun ⟨pass, _, quiet, alone⟩ => ?_).trans
    ((ind_or_le _ _).trans (add_le_add le_rfl (ind_exists_mem_le _ _)))
  by_cases c : Unset st (mu.1, w1At (PK.of a t.1) out.2.2 o.1)
  · exact .inl ⟨pass, c⟩
  obtain ⟨k, z, mu', w, b, hk, -, e⟩ := h.2 _ c
  obtain ⟨e1, e2⟩ := commitment_inj e
  dsimp only at e1 e2
  rw [← e1, ← e2] at hk
  refine .inr ⟨k, mem_range.2 (h.1 k _ hk), pass, ⟨z, ?_⟩, fun j z' b' hj => alone j k z' z _ b' b hj hk⟩
  cases b
  · exact hk
  · exact absurd rfl (quiet k z _ hk)
theorem test_fits (a : Rho × Mat) {cs : ℕ → Fin 256 → ℤ} (h : ¬ Fits S.B (List.ofFn fun k : Fin S.cap => cs k))
    (out : Bytes × Salt × Sig) (st : Sim) : Leaves (¬ ·) (test S a cs out st) := by
  unfold test
  split
  · exact id
  · exact leaves_seq' _ fun _ => leaves_seq' _ fun _ c => h c.2.1
theorem ahead_out : Leaves (fun x => ∀ k, ¬ k < S.cap → x.2 k = 0) (ahead S) :=
  leaves_seq' _ fun _ => leaves_seq' _ fun _ _ hk => dif_neg hk

theorem split : Split := fun S W 𝒜 a => by
  unfold dummyAt idealAt lateRun
  refine oddsAt_split _ _ _ fun x hx => ?_
  by_cases c : Fits S.B (List.ofFn fun k : Fin S.cap => x.1.2 k)
  · have e : kept S x.1.2 = x.1.2 := funext fun k => by
      by_cases l : k < S.cap
      · exact kept_of_fits c l
      · rw [kept_out l, lawWith_leaves ahead_out _ x hx k l]
    rw [e]
    refine oddsAt_split _ _ _ fun t _ => oddsAt_split _ _ _ fun y _ => oddsAt_split _ _ _ fun r hr => ?_
    exact test_split a _ _ (lawWith_leaves (tracked_run a _ none (𝒜 a)) _ r hr) _
  · exact (oddsAt_zero (leaves_seq' _ fun _ => leaves_seq' _ fun _ => leaves_seq' _ fun _ => test_fits a c _ _) _).le.trans
      zero_le
end Freshet.Core.Late
