import Refine.Freshet.Proof.Finds.Shares
import Refine.RangeKeys.Proof.Sort
/-! # The search over erasures ends at a signature -/
noncomputable section
namespace Refine.Freshet.Found
open Common Spec Classical Polynomial
open Refine.RangeKeys.Spec (Vals shuffled)
variable [Lock]

/-- The voters P are in clear, T of them are good, and the mixed values w of exactly the good ones lie on p. -/
structure Scene (k : Task) (y : Shares) (P : List ℕ) (good : ℕ → Prop) (w : ℕ → Fq) (p : Fq[X]) : Prop where
  ok : k.T.s.Ok
  clear : (y.inClear k.T.s).Perm P
  range : ∀ i ∈ P, 1 ≤ i ∧ i ≤ k.T.s.n
  degree : p.natDegree ≤ k.T.s.degree
  lies : ∀ i ∈ P, p.eval (i : Fq) = w i ↔ good i
  many : k.T.s.t ≤ (P.filter good).length
/-- Good voters sign. -/
def Signs (k : Task) (y : Shares) (good : ℕ → Prop) : Prop := ∀ J : List ℕ, J.Nodup → k.T.s.degree + 1 ≤ J.length →
  (∀ i ∈ J.take (k.T.s.degree + 1), i ∈ y.inClear k.T.s ∧ good i) → y.sign k J ≠ none
/-- The search left the votes and shares of y, and each set that it noted gave no signature. -/
structure Same (k : Task) (y x : Shares) : Prop where
  (dig : x.dig = y.dig) (tally : x.tally = y.tally) (values : x.values = y.values) (clear : x.clear = y.clear) (met : y.met ≤ x.met)
  failed : ∀ J ∈ x.failed, J ∈ y.failed ∨ J.Nodup ∧ J ⊆ y.inClear k.T.s ∧ J.length = k.T.s.degree + 1 ∧ y.sign k J = none
variable {k : Task} {y x : Shares} {P kept : List ℕ} {good : ℕ → Prop} {w : ℕ → Fq} {p : Fq[X]}

theorem sign_congr (h : x.values = y.values) (J : List ℕ) : x.sign k J = y.sign k J := by
  have : x.response k.T.s J = y.response k.T.s J := by funext i; simp only [Shares.response, h]
  rw [Shares.sign, this, Shares.sign]
theorem sign_take (J : List ℕ) : x.sign k (J.take (k.T.s.degree + 1)) = x.sign k J := by
  have : x.response k.T.s (J.take (k.T.s.degree + 1)) = x.response k.T.s J := by
    funext i; simp only [Shares.response, List.take_take, min_self]
  rw [Shares.sign, this, Shares.sign]
theorem Same.rfl : Same k y y := ⟨.refl _, .refl _, .refl _, .refl _, le_rfl, fun _ => .inl⟩
theorem Same.inClear (h : Same k y x) : x.inClear k.T.s = y.inClear k.T.s := by simp only [Shares.inClear, h.clear]
theorem Same.decode (h : Same k y x) : x.decode k.T.s kept w = y.decode k.T.s kept w := by simp only [Shares.decode, h.inClear]
/-- Each set that failed holds a voter that is not good. -/
theorem Same.barred (h : Same k y x) (sg : Signs k y good) (hy : ∀ J ∈ y.failed, ∃ i ∈ J, ¬ good i) :
    ∀ J ∈ x.failed, ∃ i ∈ J, ¬ good i := fun J hJ => by
  rcases h.failed J hJ with a | ⟨a, b, c, d⟩
  · exact hy J a
  · by_contra all
    exact sg J a c.ge (fun i hi => ⟨b (List.mem_of_mem_take hi), not_not.1 fun e => all ⟨i, List.mem_of_mem_take hi, e⟩⟩) d
theorem decode_sublist : (y.decode k.T.s kept w).Sublist (y.inClear k.T.s) := by
  unfold Shares.decode
  split
  · exact List.nil_sublist _
  · split
    exacts [List.filter_sublist, List.nil_sublist _]

theorem attempt_same (ok : k.T.s.Ok) (hx : Same k y x) : Same k y (x.attempt k kept w).x := by
  have up := Nat.le_succ_of_le hx.met
  unfold Shares.attempt
  dsimp only
  split
  · exact ⟨hx.dig, hx.tally, hx.values, hx.clear, hx.met, hx.failed⟩
  split
  · exact ⟨hx.dig, hx.tally, hx.values, hx.clear, up, hx.failed⟩
  split
  · exact ⟨hx.dig, hx.tally, hx.values, hx.clear, up, hx.failed⟩
  rename_i c _ _ no
  refine ⟨hx.dig, hx.tally, hx.values, hx.clear, up, fun J hJ => ?_⟩
  rcases List.mem_append.1 hJ with a | a
  · exact hx.failed J a
  obtain rfl := List.mem_singleton.1 a
  have sub := (List.take_sublist (k.T.s.degree + 1) _).trans (hx.inClear ▸ decode_sublist (k := k) (y := x) (kept := kept) (w := w))
  have := degree_lt ok
  exact .inr ⟨(parties_nodup.filter _).sublist sub, sub.subset, by rw [List.length_take]; omega,
    by rw [sign_take, ← no]; exact sign_congr hx.values.symm _⟩
theorem attempt_fit : (x.attempt k kept w).fit = x.decode k.T.s kept w := by
  unfold Shares.attempt
  dsimp only
  split
  · rfl
  split
  · rfl
  split <;> rfl
theorem attempt_counts : (x.attempt k kept w).x.decodings ≤ x.decodings + 1 ∧
    (x.attempt k kept w).x.met = x.met + if (x.decode k.T.s kept w).length < k.T.s.t then 0 else 1 := by
  have : x.decodings + (if kept = [] then 0 else 1) ≤ x.decodings + 1 := by split <;> omega
  unfold Shares.attempt
  dsimp only
  split
  · exact ⟨this, rfl⟩
  split
  · exact ⟨this, rfl⟩
  split <;> exact ⟨this, rfl⟩

namespace Scene
variable (h : Scene k y P good w p)
include h
theorem nodup : P.Nodup := h.clear.nodup_iff.1 (parties_nodup.filter _)
theorem small {i : ℕ} (hi : i ∈ P) : 1 ≤ i ∧ i ≤ 128 := ⟨(h.range i hi).1, (h.range i hi).2.trans h.ok.2⟩
theorem split : (P.filter good).length + (P.filter (¬ good ·)).length = P.length := by
  simpa using (List.length_eq_length_filter_add (l := P) fun i => decide (good i)).symm
theorem length_le : P.length ≤ 128 := by
  rw [← h.clear.length_eq]
  exact (List.length_filter_le ..).trans (by simpa [Setting.parties] using h.ok.2)
theorem fit_true : ((y.inClear k.T.s).filter fun i : ℕ => p.eval (i : Fq) = w i) = (y.inClear k.T.s).filter good :=
  List.filter_congr fun i hi => by simp [h.lies i (h.clear.subset hi)]

/-- With few bad points, the decoder names the good voters. -/
theorem decode_few (hk : kept.Subperm P) (few : 2 * (kept.filter (¬ good ·)).length + k.T.s.degree + 1 ≤ kept.length) :
    y.decode k.T.s kept w = (y.inClear k.T.s).filter good := by
  obtain ⟨l, e, sub⟩ := hk
  have mem (i) (hi : i ∈ kept) : i ∈ P := sub.subset (e.symm.subset hi)
  rw [Shares.decode, if_neg (by rintro rfl; simp at few), nearest_list w (e.nodup_iff.1 (h.nodup.sublist sub))
    (fun i hi => h.small (mem i hi)) h.degree _ (fun i hi c => by simpa [← h.lies i (mem i hi)] using c) few]
  exact h.fit_true

/-- A polynomial that misses few voters is the true one. -/
theorem decode_many (big : P.length + k.T.s.degree < (y.decode k.T.s kept w).length + k.T.s.t) :
    y.decode k.T.s kept w = (y.inClear k.T.s).filter good := by
  have := h.split
  have := h.many
  unfold Shares.decode at big ⊢
  split at big
  · simp at big; omega
  rw [if_neg ‹_›]
  split at big
  swap
  · simp at big; omega
  rename_i r hr
  have e : r = p := by
    set fit := (y.inClear k.T.s).filter fun i : ℕ => r.eval (i : Fq) = w i
    have c1 := List.length_eq_length_filter_add (l := fit) fun i => decide (good i)
    have c2 : (fit.filter fun i => !decide (good i)).length ≤ (P.filter (¬ good ·)).length := by
      rw [← (h.clear.filter _).length_eq]
      simpa using ((show fit.Sublist (y.inClear k.T.s) from List.filter_sublist).filter fun i => !decide (good i)).length_le
    refine eq_of_agree (J := fit.filter good) (((parties_nodup.filter _).filter _).filter _) (fun i hi => ?_) (nearest_degree hr)
      h.degree (by omega) fun i hi => ?_
    · exact h.small (h.clear.subset (List.mem_filter.1 (List.mem_filter.1 hi).1).1)
    · obtain ⟨a, b⟩ := List.mem_filter.1 hi
      obtain ⟨a, c⟩ := List.mem_filter.1 a
      rw [of_decide_eq_true c, (h.lies i (h.clear.subset a)).2 (of_decide_eq_true b)]
  rw [e]
  exact h.fit_true

theorem fit_many : k.T.s.t ≤ ((y.inClear k.T.s).filter good).length := (h.clear.filter _).length_eq ▸ h.many
/-- The good voters are not barred, and sign. -/
theorem attempt_finds (sg : Signs k y good) (hy : ∀ J ∈ y.failed, ∃ i ∈ J, ¬ good i) (hx : Same k y x)
    (e : y.decode k.T.s kept w = (y.inClear k.T.s).filter good) : (x.attempt k kept w).made ≠ none := by
  have c := h.fit_many
  have sg' := sg ((y.inClear k.T.s).filter good) ((parties_nodup.filter _).filter _) ((degree_lt h.ok).trans c) fun i hi => by
    obtain ⟨a, b⟩ := List.mem_filter.1 (List.mem_of_mem_take hi)
    exact ⟨a, of_decide_eq_true b⟩
  unfold Shares.attempt
  dsimp only
  rw [hx.decode, e, if_neg (by omega), if_neg]
  · split
    · simp
    · rename_i c
      exact (sg' (by rw [← c]; exact sign_congr hx.values.symm _)).elim
  · rintro ⟨J, hJ, sub⟩
    obtain ⟨i, hi, c⟩ := hx.barred sg hy J hJ
    exact c (of_decide_eq_true (List.mem_filter.1 (sub hi)).2)

/-- Let a turn that decodes to the good voters reach a goal, which later turns keep. The loop reaches the goal, if it starts there or
one of its turns keeps points that decode to the good voters. -/
theorem loop_reaches {goal : Try → Prop} (made : ∀ r : Try, r.made ≠ none → goal r)
    (hit : ∀ x kept, Same k y x → y.decode k.T.s kept w = (y.inClear k.T.s).filter good → goal (x.attempt k kept w))
    (stay : ∀ (r : Try) kept, r.made = none → goal r → goal (r.x.attempt k kept w)) (c : Prop)
    {_ : ∀ r : Try, Decidable (c ∧ r.made = none ∧ r.fit.length + k.T.s.t ≤ P.length + k.T.s.degree)} (K : ℕ → List ℕ) (L : List ℕ)
    (r : Try) (hr : Same k y r.x) (hL : goal r ∨ r.fit.length + k.T.s.t ≤ P.length + k.T.s.degree ∧ c ∧
      ∃ j ∈ L, y.decode k.T.s (K j) w = (y.inClear k.T.s).filter good) :
    goal (L.foldl (fun r j => if c ∧ r.made = none ∧ r.fit.length + k.T.s.t ≤ P.length + k.T.s.degree then r.x.attempt k (K j) w
      else r) r) := by
  induction L generalizing r with
  | nil => simpa using hL
  | cons a L ih =>
    rw [List.foldl_cons]
    split
    · rename_i m
      refine ih _ (attempt_same h.ok hr) ?_
      rcases hL with b | ⟨-, hc, j, hj, e⟩
      · exact .inl (stay _ _ m.2.1 b)
      rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl (hit _ _ hr e)
      · exact or_iff_not_imp_right.2 fun b => hit _ _ hr (h.decode_many (not_le.1 fun l => b ⟨by rwa [attempt_fit, hr.decode], hc, j, hj, e⟩))
    · rename_i m
      exact ih _ hr (.inl (hL.elim id fun ⟨l, hc, _⟩ => made _ fun e => m ⟨hc, e, l⟩))

/-- Some turn erases g points and leaves few bad ones. -/
theorem exists_turn (d : ℕ → ℕ) {g groups : ℕ} (hg : g = P.length + k.T.s.degree + 1 - 2 * k.T.s.t) (pos : 0 < g)
    (hgr : groups = if g < 2 then P.length else (P.length - k.T.s.t - 1) / (g - 1)) :
    let within := choices g 0 ((P.length + groups - 1) / groups)
    ∃ j ∈ List.range (groups * within.length), y.decode k.T.s
      (without (shuffled P d P.length) within[j / groups * 10007 % within.length]! (j % groups) groups) w =
        (y.inClear k.T.s).filter good := by
  intro within
  have := h.split
  have := h.many
  have := degree_lt h.ok
  have := h.length_le
  have pm := Refine.RangeKeys.shuffled_perm P d le_rfl
  have ⟨g0, g1⟩ : 0 < groups ∧ groups * (g - 1) < P.length - k.T.s.t := by
    rw [hgr]
    split
    · exact ⟨by omega, by rw [show g - 1 = 0 by omega]; omega⟩
    · exact ⟨Nat.div_pos (by omega) (by omega), (Nat.div_mul_le_self _ _).trans_lt (by omega)⟩
  obtain ⟨r, hr, c, hc, sub, len, few⟩ := exists_choice (shuffled P d P.length) (¬ good ·) pos g0
    (by rw [(pm.filter _).length_eq]; omega) (by rw [pm.length_eq]; omega) g1
  rw [pm.length_eq] at hc len
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem hc
  have m : (P.length + groups - 1) / groups ≤ 128 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul g0).2 (by omega))
  have e : within.length = ((P.length + groups - 1) / groups).choose g := card_choices ..
  obtain ⟨u, hu, eu⟩ := stride m (e ▸ hi)
  refine ⟨r + groups * u, List.mem_range.2 ?_, ?_⟩
  · rw [e]
    exact (Nat.add_lt_add_right hr _).trans_le (by rw [add_comm, ← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hu)
  · rw [Nat.add_mul_div_left _ _ g0, Nat.div_eq_of_lt hr, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, e, eu,
      getElem!_pos within i hi, show within[i] = c from ei]
    exact h.decode_few (sub.subperm.trans pm.subperm) (by omega)

end Scene
end Refine.Freshet.Found
