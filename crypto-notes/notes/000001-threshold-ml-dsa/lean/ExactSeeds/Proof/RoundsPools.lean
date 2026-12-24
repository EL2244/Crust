import ExactSeeds.Statement.RoundsPools
import ExactSeeds.Proof.RoundsViewsSigns
/-! # Output at the pools of the specification

Between two squares the margin of a pool is fixed, and one of a few weights on kept lines bounds the tail there. -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open scoped ENNReal

theorem long_covers {n N : ℕ} (lo : N = 0 ∨ 512 ≤ N) (hi : N ≤ 81920) (h : longLines N ≤ n) :
    Covers [(1162, 14), (1154, 24), (1149, 40), (1146, 66), (1144, 131)] n N := lo.imp_right fun lo => by
  have a := Nat.sqrt_le N
  have b := Nat.lt_succ_sqrt N
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  unfold longLines at h
  generalize N.sqrt = j at *
  have c : 22 ≤ j := by by_contra c; nlinarith
  have d : j ≤ 286 := by by_contra c; nlinarith
  interval_cases j <;> omega
theorem short_covers {n N : ℕ} (hi : N ≤ 7424) (h : shortLines N ≤ n) :
    Covers [(1292, 2), (1149, 4), (1106, 7), (1084, 13), (1073, 27), (1068, 56)] n N := (Nat.eq_zero_or_pos N).imp_right fun lo => by
  have a := Nat.sqrt_le N
  have b := Nat.lt_succ_sqrt N
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
  rw [shortLines, if_neg lo.ne'] at h
  generalize N.sqrt = j at *
  have d : j ≤ 86 := by by_contra c; nlinarith
  interval_cases j <;> omega
theorem Covers.less {pairs : List (ℕ × ℕ)} {n N N' : ℕ} (h : Covers pairs n N) (le : N' ≤ N) : Covers pairs n N' :=
  h.imp (by omega) fun ⟨x, hx, h⟩ => ⟨x, hx, (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _).trans h⟩
theorem pool_nonces {k n N : ℕ} (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20)
    (h : Covers [(1162, 14), (1154, 24), (1149, 40), (1146, 66), (1144, 131)] n N) :
    (mean (unif (Fin n → Fq)) fun v => ind (#{i | window k (v i) ≠ 0} < N)) ≤ 1 / 30 := by
  obtain rfl | ⟨x, hx, h⟩ := h
  · simp
  have f {c s t} := @few_kept Fq _ _ (fun s : Fq => window k s ≠ 0) 1040385 8380417 c s t n N 30 (ZMod.card q)
    (by convert kept_nonces h1 h2)
  rw [Nat.cast_ofNat] at f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · convert f (c := 130) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 117) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 110) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 106) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 103) (by norm_num) (by decide +kernel) (by decide +kernel) h
theorem pool_digits {b n N : ℕ} (h : Covers [(1292, 2), (1149, 4), (1106, 7), (1084, 13), (1073, 27), (1068, 56)] n N) :
    (mean (unif (Fin n → Fp)) fun v => ind (#{i | shown b ((v i).val + 3) ≠ none} < N)) ≤ 1 / 1024 := by
  obtain rfl | ⟨x, hx, h⟩ := h
  · simp
  have f {c s t} := @few_kept Fp _ _ (fun s : Fp => shown b (s.val + 3) ≠ none) 61 1021 c s t n N 1024 (ZMod.card 1021)
    (by convert kept_digits b)
  rw [Nat.cast_ofNat] at f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · convert f (c := 1518) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 470) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 258) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 171) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 131) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 114) (by norm_num) (by decide +kernel) (by decide +kernel) h

variable {N : ℕ} {G : Program N} {b m : ℕ} {r : BatchReq N}
theorem short_pooled (hG : G.Sound) (slots : G.slots = design) (names : Names b r m) (h : Pooled G r) : short G b r m ≤ 1 / 25 := by
  have k : r.kept ≤ 64 := h.1 .kept
  have f : r.fresh ≤ 64 := h.1 .fresh
  have l (P : Part) : (G.lay P).slots ≤ 26 := by
    cases P
    exacts [(congrArg (·.low.slots) slots).le, (congrArg (·.kept.slots) slots).trans_le (by decide : 17 ≤ 26),
      (congrArg (·.fresh.slots) slots).trans_le (by decide : 15 ≤ 26)]
  refine (short_le_of names (pool_nonces hG.1.1 hG.1.2.1 (Covers.less (long_covers (by omega) (by omega) h.2.1) (by omega))) fun u =>
    pool_digits (Covers.less (short_covers ((Nat.mul_le_mul (l _) (h.1 _)).trans (by norm_num)) (h.2.2 u))
      (Nat.mul_le_mul_left _ (min_le_right ..)))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num
theorem statDist_pooled {Γ : Profile} {G : Program Γ.N} {r : BatchReq Γ.N} (hG : G.Sound) (slots : G.slots = design) (names : Names b r m)
    (h : Pooled G r) (full stop : PMF Completes.Outcome) : statDist (unlessShort G b r m full stop) full ≤ 1 / 25 := by
  have := statDist_bind_of_bad (openings G r) (f := fun o => if o.UpTo G b r m then full else stop) (f' := fun _ => full)
    {o | ¬ o.UpTo G b r m} fun o _ c => if_pos (not_not.1 c)
  rw [PMF.bind_const] at this
  refine this.trans ?_
  simpa [short] using ENNReal.toReal_mono (by finiteness) (short_pooled hG slots names h)
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Classical Common ExactSeeds.Batch Batch
theorem outputAtPools : OutputAtPools := fun N G s m hG slots names h => ⟨short_pooled hG slots names h, fun rule picks => by
  have := congrArg (mean · fun y => ind (¬ y.1.UpTo G s.b s.r m)) (batchLaw N G s rule hG picks)
  simp only [mean_bind', mean_pure', mean_const] at this
  rw [← mean_ind]
  simp only [mean_bind', mean_pure']
  exact this.le.trans ((mean_ind ..).le.trans (short_pooled hG slots names h))⟩
theorem signsAtPools_of (loop : Completes.StockLoop) (can : Completes.CanSign) : SignsAtPools :=
    fun H Γ G Δ C cap a s x k m g e h hσ pool hm mk hg hc => by
  have slots := h.suits.2.2.1.trans hσ
  refine ⟨?_, fun mg => ?_⟩
  · have pos := can H Γ _ C cap a s x m g h.fits hσ hm hg (mk.trans hc)
    rw [outcome_sign h hm mk hg hc]
    rw [pos_iff_ne_zero, Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff] at pos ⊢
    obtain ⟨y, hy, c⟩ := pos
    obtain ⟨o, ho, all⟩ : ∃ o ∈ (openings G (x.first k g)).support, o.UpTo G 0 (x.first k g) m := by
      by_contra d
      push Not at d
      have := short_pooled h.suits.2.1 slots (names_first (m := m)) pool
      rw [short, (PMF.toOuterMeasure_apply_eq_one_iff _ {o | ¬ Opened.UpTo G o 0 (x.first k g) m}).2 d,
        ENNReal.le_div_iff_mul_le (by simp) (by simp)] at this
      norm_num at this
    exact ⟨y, (PMF.mem_support_bind_iff _ _ _).2 ⟨o, ho, by rwa [if_pos all]⟩, c⟩
  · rw [outcome_sign h hm mk hg hc, loop H Γ _ C cap a s x m g h.fits hm mg (mk.trans hc)]
    exact statDist_pooled h.suits.2.1 slots names_first pool _ _
theorem carriedAtPools_of (carried : Batch.Carried) : CarriedAtPools := fun H Γ G Δ C cap a s x e e' h ties carry hc hσ pool pool' => by
  have slots := h.suits.2.2.1.trans hσ
  rw [(carried H Γ G Δ C cap a s x e e' h ties carry hc).1]
  exact (statDist_triangle ..).trans ((add_le_add (statDist_pooled h.suits.2.1 slots names_first pool _ _)
    (statDist_pooled h.suits.2.1 slots names_second pool' _ _)).trans_eq (by norm_num))
end ExactSeeds.Proof
