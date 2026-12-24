import RobustTables.Proof.Luck.LeafTable
import RobustTables.Proof.Luck.RarePlan
import RobustTables.Proof.Sound.Paths

/-! # The test on leaves and roots holds with a small chance -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open MoulinCores (bits)
open scoped ENNReal
namespace Leaf
variable {p : Profile} {X : Firm p} {C : Finset p.Party}

theorem twin_of_clash {T : Tabs X} {z z' : X.Early} {y y'} (h : Clash C z y z' y') (e : ¬ Firmly (fore z) → T (fore z) = some y)
    (e' : ¬ Firmly (fore z') → T (fore z') = some y') : Twin C T := by
  cases z <;> cases z' <;> try exact h.elim
  · next a j s m _ _ s' m' =>
    obtain ⟨hj, rfl, rfl, ne, rfl⟩ := h
    exact ⟨fore (.leaf a j s m), fore (.leaf a j s' m'), by simpa using ne, ⟨_, rfl, hj⟩, ⟨_, rfl, hj⟩, y, e id, e' id⟩
  · next b j l _ _ l' =>
    obtain ⟨hj, rfl, rfl, ne, rfl⟩ := h
    exact ⟨fore (.root b j l), fore (.root b j l'), by simpa using ne, ⟨_, rfl, hj⟩, ⟨_, rfl, hj⟩, y, e id, e' id⟩
/-- If the test holds, the table had a twin before it. -/
theorem twin_of_luck {ν : (z : Cell X) → PMF z.Val} {g : X.Fixed} {L : X.Log} {A : X.Asked} {T : Tabs X} (hL : Read C Firmly L T)
    (hA : ∀ z v, ¬ Firmly (fore z) → A z = some v → T (fore z) = some v) {r}
    (hr : r ∈ (lawWith (mixed ν Firmly g) (leafLuck C L A) T).support) (h : r.1) : Twin C T := by
  have m := mem_fixed_laid hr (Grown.refl _)
  have gr := grown_mixed hr
  obtain ⟨l, hl, e⟩ := mem_fixed_map.1 m
  rw [e] at h
  obtain ⟨x, hx, t⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have f := mem_fixed_mapM.1 hl
  have hi' : i < L.length := f.length_eq ▸ hi
  have a := List.forall₂_iff_get.1 f |>.2 i hi' hi
  have mem : L.get ⟨i, hi'⟩ ∈ L := List.get_mem _ _
  generalize L.get ⟨i, hi'⟩ = y at a mem
  have a' : l.get ⟨i, hi⟩ := t
  generalize l.get ⟨i, hi⟩ = b at a a'
  split at a
  · next z =>
    obtain ⟨v, hv, rfl⟩ := mem_fixed_map.1 a
    obtain ⟨z', y', hy', c⟩ := a'
    refine twin_of_clash c (fun n => ?_) fun n => hA z' y' n hy'
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 ((hL.early z mem).resolve_left n)
    have : v = laid Firmly g r.2 (fore z) := mem_fixed_own.1 hv
    rw [hw, this, laid, if_neg n, gr _ _ hw]; rfl
  · exact (mem_fixed_pure.1 a ▸ a').elim
theorem figure (n : ℕ) : (n : ℝ≥0∞) / 2 ^ 512 * n ≤ .ofReal ((n + 1) ^ 2 * bits 511) := by
  have e : bits 511 = 1 / 2 ^ 511 := by rw [bits, Real.rpow_neg (by norm_num), one_div]; norm_cast
  rw [← ENNReal.ofReal_natCast n, show (2 : ℝ≥0∞) ^ 512 = .ofReal (2 ^ 512) by rw [ENNReal.ofReal_pow (by norm_num)]; simp,
    ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity), e]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [show (2 : ℝ) ^ 512 = 2 * 2 ^ 511 from pow_succ' 2 511]
  generalize hw : (2 : ℝ) ^ 511 = w
  have : 0 < w := hw ▸ by positivity
  rw [div_mul_eq_mul_div, mul_one_div, div_le_div_iff₀ (by positivity) this]
  have b : (n : ℝ) * n ≤ (n + 1) ^ 2 * 2 := by nlinarith
  clear hw e
  nlinarith [mul_le_mul_of_nonneg_right b this.le]
end Leaf
open Leaf

theorem rareLeaf_of (hl : Logged) : Sound.RareLeaf := fun p X C C' Z Q ε H ν key next n h h' m _ hc => by
  rw [chance, flat, ← mean_ind_true]
  refine lazy_le_mixed _ Firmly _ _ fun g => ?_
  rw [mean_lawWith_seq]
  refine le_trans (mean_mono _ fun r hr => ?_) ((cost_run C H ν Firmly g h' _).trans (figure h'))
  obtain ⟨a, -, b⟩ := hl p X C C' Z Q key next n h h' m _ Firmly g hc r hr
  rw [cost, if_neg (not_lt.2 (filled_mine C C' Q key hc hr))]
  exact mean_le _ fun y hy => le_trans (ind_mono (twin_of_luck a b hy)) le_self_add

end RobustTables.Luck
