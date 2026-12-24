import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.MoreSigCoin
open MoulinMajority MoulinHelped.Witness MoulinHelped.Witness.More
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open MoulinHelped.Witness.More (Plain zeroSign zeroBit progSign_zero coinOf_zero nonce_zero)
variable {G : Setup}

theorem plain_kept_total {T : Table G} (hP : More.Plain T) (t : Task G) (δ : Row → ℕ → Pair) (n : ℕ) :
    Find.totals t (own' t T δ) true n = 0 := by
  simp only [Find.totals, hP.kept]; simp [through]

theorem plain_held {T : Table G} (hP : More.Plain T) (t : Task G) (δ : Row → ℕ → Pair) (j : Party G) {x : Affine}
    (hx : Below (if · then t.plan.kept else 0) x) :
    t.plan.eval t j (own' t T δ j) x = read (Find.totals t (own' t T δ)) x := by
  unfold Plan.eval read
  refine hx _ _ fun b k hk => ?_
  cases b
  · simp at hk
  · simp only [hP.kept, Pi.zero_apply, Prod.fst_zero]; exact (plain_kept_total hP t δ k).symm

theorem plain_late {T : Table G} (hP : More.Plain T) (t : Task G) (δ : Row → ℕ → Pair) (j : Party G) (s : Finset (Party G)) :
    padOver j s (own' t T δ j).streams .online = 0 := by
  have h : ∀ i j, T i j .online = 0 := fun i j => hP i j _ (by simp) (by simp)
  simp [padOver, own', ownOf, h, Witness.nth_zero']

attribute [local irreducible] batchProgram Block.nonce in
theorem zero_outG {r : Row} {y : Vals} {live : ℕ → ℕ} {v : Dealt} (hl : ∀ i, live i < 2 * 4)
    (hy : ∀ n < 62716 * 4, (y n).1 = v false n ^ 2 ∧ v false n = zeroSign n) {out : Outputs Affine}
    (h : ∀ last, (batchProgram r (cell true) (signsOf y) 4 live).Sem v last → ∃ ys P, P ∧ last ys P out) :
    (out.revealed 0).isSome ∧ (∀ g, read v (out.shared (.nonce 0) g) = 0) ∧
    (∀ k, read v (out.shared .macKeys k) = below (4 + 1284 * 4) (spareOf (6130 * 4 + 2816) (4 + 1284 * 4) v) k) ∧
    (∀ k, read v (out.shared .part k) = 0) ∧ ∀ k, read v (out.shared .pad k) = 0 := by
  obtain ⟨h1, -, -, h4⟩ := More.zero_out hl hy h
  obtain ⟨ys, P, hP, hl'⟩ := h _ (Prog.semBatch_of Prog.semCoins' r y 4 live v le_rfl (by norm_num) dvd_rfl hl)
  have hE : ∀ n < 62716 * 4, progSignAt y v n = if zeroBit n then 1 else -1 :=
    fun n hn => progSign_zero (hy n hn).1 (hy n hn).2
  obtain ⟨-, -, -, hval⟩ := hl' fun n hn => by rw [hE n hn]; split <;> simp
  refine ⟨h1, h4, fun k => ?_, fun k => ?_, fun k => ?_⟩
  · rw [hval hP]; rfl
  · rw [hval hP]; rfl
  · rw [hval hP]; rfl

theorem ended_zero {T : Table G} (hP : More.Plain T) (t : Task G) (δ : Row → ℕ → Pair) {out : Outputs Affine} (r₂ : Broadcast G)
    (hB : ∀ x k, Below (if · then t.plan.kept else 0) (out.shared x k))
    (hg : ∀ k, read (Find.totals t (own' t T δ)) (out.shared .macKeys k) = 0)
    (hnx : ∀ g, read (Find.totals t (own' t T δ)) (out.shared (.nonce 0) g) = 0)
    (hpt : ∀ k, read (Find.totals t (own' t T δ)) (out.shared .part k) = 0)
    (hpd : ∀ k, read (Find.totals t (own' t T δ)) (out.shared .pad k) = 0) (j : Party G) :
    (t.plan.ended t out r₂).out j (own' t T δ j) .macKeys = 0 ∧
      (t.plan.ended t out r₂).out j (own' t T δ j) (.nonce 0) = 0 ∧
      (t.plan.ended t out r₂).out j (own' t T δ j) .part = 0 ∧
      (t.plan.ended t out r₂).out j (own' t T δ j) .pad = 0 := by
  refine ⟨funext fun k => Prod.ext ?_ ?_, funext fun k => Prod.ext ?_ ?_, funext fun k => Prod.ext ?_ ?_,
    funext fun k => Prod.ext ?_ ?_⟩
  · show t.plan.eval t j _ (out.shared .macKeys k) = 0
    rw [plain_held hP t δ j (hB _ _)]; exact hg k
  · simp only [Plan.ended]; split_ifs <;> simp [hP.kept]
  · show t.plan.eval t j _ (out.shared (.nonce 0) k) = 0
    rw [plain_held hP t δ j (hB _ _)]; exact hnx k
  · simp only [Plan.ended]; split_ifs <;> simp [hP.kept]
  · show t.plan.eval t j _ (out.shared .part k) = 0
    rw [plain_held hP t δ j (hB _ _)]; exact hpt k
  · rfl
  · show t.plan.eval t j _ (out.shared .pad k) = 0
    rw [plain_held hP t δ j (hB _ _)]; exact hpd k
  · rfl

theorem spare_plain {T : Table G} (hP : More.Plain T) (t : Task G) (δ : Row → ℕ → Pair) (a n k : ℕ) :
    below n (spareOf a n (Find.totals t (own' t T δ))) k = 0 := by
  simp [below, spareOf, plain_kept_total hP]
end MoulinHelped.Fast.Witness
