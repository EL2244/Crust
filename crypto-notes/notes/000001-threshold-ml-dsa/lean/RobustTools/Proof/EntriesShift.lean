import RobustTools.Statement.Tallies
import RobustTools.Proof.WordsFoul
import SeedEngine.Proof.SharingTools
/-! Translations of the streams of words and blinds that move some entries and keep all others. -/
noncomputable section
namespace RobustTools.Proof.Entries
open Finset Function Classical Common
open SeedEngine (Points Sets Slots)
open SeedEngine.Proof.Hidden
open scoped ENNReal

/-- A value that passes a test, and that translations move between any two values that pass, is uniform among these. -/
theorem shows_given {W D : Type} [Fintype W] [AddGroup W] [Fintype D] [Nonempty D] {K : W → Prop} {φ : W → D} {test : D → Prop}
    (pass : ∀ w, K w → test (φ w))
    (move : ∀ x y, test x → test y → ∃ e, (∀ w, K (w + e) ↔ K w) ∧ ∀ w, φ (w + e) = y ↔ φ w = x) :
    Shows (unif W) K φ (given (unif D) test) := fun g => by
  by_cases some : ∃ x, test x
  swap
  · have z (w : W) : ind (K w) = 0 := ind_neg fun k => some ⟨_, pass w k⟩
    simp [z]
  obtain ⟨x₀, h₀⟩ := some
  set m := mean (unif W) fun w => ind (φ w = x₀) * ind (K w)
  have fibre (x : D) : mean (unif W) (fun w => ind (φ w = x) * ind (K w)) = m * ind (test x) := by
    by_cases h : test x
    · obtain ⟨e, keeps, moves⟩ := move x₀ x h₀ h
      rw [ind_pos h, mul_one, ← mean_unif_equiv (Equiv.addRight e)]
      simp only [Equiv.coe_addRight, keeps, moves, m]
    · rw [ind_neg h, mul_zero]
      exact nonpos_iff_eq_zero.1 (mean_le _ fun w _ => by
        rw [← ind_and, ind_neg fun (c : φ w = x ∧ K w) => h (c.1 ▸ pass w c.2)])
  have total (g : D → ℝ≥0∞) : mean (unif W) (fun w => ind (K w) * g (φ w)) =
      m * Fintype.card D * mean (unif D) fun x => if test x then g x else 0 := by
    rw [mean_fibres (unif W) φ fun y w => ind (K w) * g y]
    simp only [← mul_assoc, mean_mul_const, fibre]
    rw [mean, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [unif_apply, mul_assoc m, mul_assoc m, ← mul_assoc (Fintype.card D : ℝ≥0∞), ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    by_cases h : test x <;> simp [ind, h]
  have one := total fun _ => 1
  simp only [mul_one] at one
  rw [total, one, ← mul_mean_given, ← mul_mean_given, mean_const, mul_one, mul_assoc (m * _)]

section Pick
variable {V : Type} [AddCommGroup V] (I : AddSubgroup V)
theorem pick_mem (u : V) : pick I u ∈ I := by
  rw [pick, ← QuotientAddGroup.eq_iff_sub_mem, QuotientAddGroup.out_eq']
theorem pick_add {y : V} (hy : y ∈ I) (u : V) : pick I (y + u) = y + pick I u := by
  have : (QuotientAddGroup.mk (y + u) : V ⧸ I) = QuotientAddGroup.mk u := by
    rw [QuotientAddGroup.eq_iff_sub_mem]; simpa using hy
  rw [pick, pick, this, add_sub_assoc]
theorem pick_bot (u : V) : pick ⊥ u = 0 := AddSubgroup.mem_bot.1 (pick_mem ⊥ u)
/-- The member of the class of 0 that `pick` takes away. -/
def origin : V := -pick I 0
theorem pick_origin : pick I (origin I) = 0 := by
  have := pick_add I (I.neg_mem (pick_mem I 0)) 0
  rwa [add_zero, neg_add_cancel] at this
end Pick

variable {H : Type} [Fintype H] {f : ℕ} {G : Tallying H f}

/-- The hidden part of `L_{j,1} w_j`. -/
def hid (c : G.Rg) (P : Finset H) (r : Sets H f → Coeffs H (G.K c)) (j : H) : G.K c :=
  (G.pts c).weight ((G.slots c).a G.base) P j * word (G.slots c) P {G.base} (only G.hidden r) j

theorem hid_add (form : WordForm) (c : G.Rg) (P : Finset H) (r r' : Sets H f → Coeffs H (G.K c)) (j : H) :
    hid c P (r + r') j = hid c P r j + hid c P r' j := by
  have e : only G.hidden (r + r') = only G.hidden r + only G.hidden r' := by
    funext U; by_cases h : U ∈ G.hidden <;> simp [only, h]
  rw [hid, e, (form H _ _ _ (G.slots c) f P {G.base} _ _).1, Pi.add_apply, mul_add]
  rfl

variable (span : WordSpan) (hides : Hides G.corrupt G.hidden)
include span hides

/-- The hidden parts cancel over the honest senders. -/
theorem sum_hid (c : G.Rg) {P : Finset H} (hP : 2 * f + 1 ≤ #P) (r : Sets H f → Coeffs H (G.K c)) :
    ∑ l ∈ P \ G.corrupt, hid c P r l = 0 := by
  have w := (span H _ _ _ (G.slots c) f G.corrupt P {G.base} G.hidden hides (by simpa using hP) _).2 ⟨r, fun _ _ => rfl⟩
  rw [sum_subset sdiff_subset fun l hl no => ?_]
  · exact w.1 _ (mem_singleton_self _)
  · rw [hid, w.2 l (by simpa [hl] using no), mul_zero]

/-- The hidden parts take any values on a set of honest senders that leaves one out, or whose values cancel. -/
theorem exists_hid (c : G.Rg) {P E : Finset H} (hP : 2 * f + 1 ≤ #P) (hE : E ⊆ P \ G.corrupt) (n : H → G.K c)
    (h : (∃ l₀ ∈ P \ G.corrupt, l₀ ∉ E) ∨ ∑ l ∈ E, n l = 0) : ∃ r, ∀ l ∈ E, hid c P r l = n l := by
  obtain ⟨u, sum, zero, hit⟩ : ∃ u : H → G.K c, ∑ l ∈ P, u l = 0 ∧ (∀ l ∈ G.corrupt, u l = 0) ∧ ∀ l ∈ E, u l = n l := by
    have part : ∑ l ∈ P, (if l ∈ E then n l else 0) = ∑ l ∈ E, n l := by
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (hE.trans sdiff_subset)]
    have out (l : H) (hl : l ∈ G.corrupt) : l ∉ E := fun e => (mem_sdiff.1 (hE e)).2 hl
    rcases h with ⟨l₀, h₀, no⟩ | h
    · refine ⟨fun l => (if l ∈ E then n l else 0) + if l = l₀ then -∑ l ∈ E, n l else 0, ?_, fun l hl => ?_, fun l hl => ?_⟩
      · rw [sum_add_distrib, part, sum_ite_eq' P l₀, if_pos (mem_sdiff.1 h₀).1, add_neg_cancel]
      · beta_reduce; rw [if_neg (out l hl), if_neg fun e : l = l₀ => (mem_sdiff.1 h₀).2 (e ▸ hl), add_zero]
      · beta_reduce; rw [if_pos hl, if_neg fun e : l = l₀ => no (e ▸ hl), add_zero]
    · exact ⟨fun l => if l ∈ E then n l else 0, part.trans h, fun l hl => if_neg (out l hl), fun l hl => if_pos hl⟩
  have unit (l : H) := Points.isUnit_weight ((G.slots c).slot G.base) P l
  obtain ⟨r, hr⟩ := (span H _ _ _ (G.slots c) f G.corrupt P {G.base} G.hidden hides (by simpa using hP)
    fun l => Ring.inverse ((G.pts c).weight ((G.slots c).a G.base) P l) * u l).1 ⟨fun s hs => by
      obtain rfl := mem_singleton.1 hs
      rw [← sum]
      exact sum_congr rfl fun l _ => by rw [← mul_assoc, Ring.mul_inverse_cancel _ (unit l), one_mul],
    fun l hl => mul_eq_zero_of_right _ (zero l (mem_inter.1 hl).1)⟩
  refine ⟨r, fun l hl => ?_⟩
  rw [hid, hr l (mem_sdiff.1 (hE hl)).1, ← mul_assoc, Ring.mul_inverse_cancel _ (unit l), one_mul, hit l hl]

omit span hides in
/-- Each entry has an honest sender among `2f + 1` or more, and each key has one frame. -/
def Neat (L : G.Log) : Prop := ∀ κ l y, L.made κ l = some y →
  l ∈ y.1.P \ G.corrupt ∧ 2 * f + 1 ≤ #y.1.P ∧ ∀ l' y', L.made κ l' = some y' → y'.1 = y.1

/-- Let the blinds move by `β`. Then some move of the words makes each entry move by `n`, if this fits the sum of each completed key. -/
theorem exists_shift {L : G.Log} (neat : Neat L) (β : G.Blind → G.Blinds) (n : G.Key → H → G.Entry)
    (h : ∀ κ b c, L.Done κ b c → ∑ l, ((L.made κ l).map fun y => n κ l c - ∑ i, β b c i * y.2.1.e c i).getD 0 = 0) :
    ∃ r : G.Key → (c : G.Rg) → Sets H f → Coeffs H (G.K c), ∀ κ l y, L.made κ l = some y → ∀ c ∈ y.1.rings,
      ∑ i, β y.1.blind c i * y.2.1.e c i + hid c y.1.P (r κ c) l = n κ l c := by
  suffices one : ∀ κ c, ∃ r : Sets H f → Coeffs H (G.K c), ∀ l y, L.made κ l = some y → c ∈ y.1.rings →
      ∑ i, β y.1.blind c i * y.2.1.e c i + hid c y.1.P r l = n κ l c by
    choose r hr using one
    exact ⟨r, fun κ l y s c hc => hr κ c l y s hc⟩
  intro κ c
  by_cases used : ∃ j y, L.made κ j = some y ∧ c ∈ y.1.rings
  swap
  · exact ⟨0, fun l y s hc => absurd ⟨l, y, s, hc⟩ used⟩
  obtain ⟨j, y₀, s₀, hc₀⟩ := used
  let E : Finset H := {l | L.made κ l ≠ none}
  let need (l : H) : G.K c := ((L.made κ l).map fun y => n κ l c - ∑ i, β y₀.1.blind c i * y.2.1.e c i).getD 0
  have hE : E ⊆ y₀.1.P \ G.corrupt := fun l hl => by
    obtain ⟨y, s⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hl).2
    exact (neat κ j y₀ s₀).2.2 l y s ▸ (neat κ l y s).1
  obtain ⟨r, hr⟩ := exists_hid span hides c (neat κ j y₀ s₀).2.1 hE need (by
    by_cases all : L.Others κ y₀.1.P j
    · refine .inr ((sum_subset (subset_univ E) fun l _ no => ?_).trans (h κ _ c ⟨j, y₀, s₀, rfl, hc₀, all⟩))
      have : L.made κ l = none := by simpa [E] using no
      simp [need, this]
    · obtain ⟨l, hl, no⟩ : ∃ l ∈ (y₀.1.P \ G.corrupt).erase j, L.made κ l = none := by
        simpa only [Tallying.Log.Others, not_forall, not_not, exists_prop] using all
      exact .inl ⟨l, mem_of_mem_erase hl, by simp [E, no]⟩)
  refine ⟨r, fun l y s _ => ?_⟩
  rw [(neat κ j y₀ s₀).2.2 l y s, hr l (by simp [E, s])]
  simp [need, s]

end RobustTools.Proof.Entries
