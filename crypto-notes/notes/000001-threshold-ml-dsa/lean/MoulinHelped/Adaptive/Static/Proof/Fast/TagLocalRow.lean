-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagLocalRow`.
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgTag
import MoulinHelped.Adaptive.Static.Proof.Fast.TagLocalDefs
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal

theorem vals4_element (v : Vals) (k : ℕ) (c : Fin 8) : coords (element v k).1 c = (v (8 * k + c)).1 :=
  congrFun (coords.apply_symm_apply fun c : Fin 8 => (v (8 * k + c)).1) c
theorem vals8_element (v : Vals) (k : ℕ) (c : Fin 16) : coordsq (element v k).2 c = (v (16 * k + c)).2 :=
  congrFun (coordsq.apply_symm_apply fun c : Fin 16 => (v (16 * k + c)).2) c
theorem elt_ext {a b : Elt} (h : ∀ c, coords a.1 c = coords b.1 c) (h' : ∀ c, coordsq a.2 c = coordsq b.2 c) : a = b :=
  Prod.ext (coords.injective (funext h)) (coordsq.injective (funext h'))
theorem row_fst (x : ℕ → Elt) (i : ℕ) :
    (row x i).1 = if i < 64 then coords (x (i / 8)).1 ⟨i % 8, Nat.mod_lt _ (by decide)⟩ else 0 := by
  simp only [row, cut, nth_eq, dif_pos (Nat.mod_lt i (by decide : 0 < 8))]
theorem row_snd (x : ℕ → Elt) (i : ℕ) :
    (row x i).2 = if i < 128 then coordsq (x (i / 16)).2 ⟨i % 16, Nat.mod_lt _ (by decide)⟩ else 0 := by
  simp only [row, cut, nth_eq, dif_pos (Nat.mod_lt i (by decide : 0 < 16))]
theorem element_row (x : ℕ → Elt) {k : ℕ} (h : k < 8) : element (row x) k = x k := by
  refine elt_ext (fun c => ?_) fun c => ?_
  · have := c.2
    rw [vals4_element, row_fst, if_pos (by omega)]
    rw [show (8 * k + c) / 8 = k by omega]
    exact congrArg _ (Fin.ext (show (8 * k + c) % 8 = c by omega))
  · have := c.2
    rw [vals8_element, row_snd, if_pos (by omega)]
    rw [show (16 * k + c) / 16 = k by omega]
    exact congrArg _ (Fin.ext (show (16 * k + c) % 16 = c by omega))
theorem row_element (v : Vals) : row (element v) = cut (64, 128) v := by
  funext i
  refine Prod.ext ?_ ?_
  · rw [row_fst, vals4_element]; simp only [cut, Nat.div_add_mod]
  · rw [row_snd, vals8_element]; simp only [cut, Nat.div_add_mod]
theorem row_add (x y : ℕ → Elt) : row (fun k => x k + y k) = row x + row y := by
  funext i
  refine Prod.ext ?_ ?_
  · rw [Pi.add_apply, Prod.fst_add, row_fst, row_fst, row_fst]; split_ifs <;> simp
  · rw [Pi.add_apply, Prod.snd_add, row_snd, row_snd, row_snd]; split_ifs <;> simp
theorem row_congr {x y : ℕ → Elt} (h : ∀ k < 8, x k = y k) : row x = row y := by
  funext i
  refine Prod.ext ?_ ?_
  · rw [row_fst, row_fst]; split_ifs with c
    exacts [by rw [h _ (by omega)], rfl]
  · rw [row_snd, row_snd]; split_ifs with c
    exacts [by rw [h _ (by omega)], rfl]
theorem element_add (v w : Vals) (k : ℕ) : element (v + w) k = element v k + element w k := MoulinHelped.Adaptive.element_add v w k
theorem element_sub (v w : Vals) (k : ℕ) : element (v - w) k = element v k - element w k := MoulinHelped.Adaptive.element_sub v w k
theorem only_eq (p : ℕ → Prop × Prop) (u : Vals) :
    only p u = row fun k => (if (p k).1 then (element u k).1 else 0, if (p k).2 then (element u k).2 else 0) := by
  funext i
  refine Prod.ext ?_ ?_
  · rw [row_fst]; simp only [only, cut]
    split_ifs
    exacts [by rw [vals4_element]; simp only [Nat.div_add_mod], by simp, rfl]
  · rw [row_snd]; simp only [only, cut]
    split_ifs
    exacts [by rw [vals8_element]; simp only [Nat.div_add_mod], by simp, rfl]
theorem cut_row (x : ℕ → Elt) : cut (64, 128) (row x) = row x := cut_cut ..
theorem cat_cut (n : ℕ × ℕ) (x y : Vals) : cat n (cut n x) y = cat n x y := by
  funext i; simp only [cat, cut]; ext <;> split_ifs <;> rfl
theorem skip_cut {m n : ℕ × ℕ} (h : n.1 ≤ m.1 ∧ n.2 ≤ m.2) (v : Vals) : skip m (cut n v) = 0 := by
  funext i; simp only [skip, cut]; ext <;> simp only [Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] <;> rw [if_neg (by omega)]
theorem cut_over {l m n : ℕ × ℕ} (h : l.1 = n.1 + m.1 ∧ l.2 = n.2 + m.2) (x y : Vals) : cut l (cat n x y) = cat n x (cut m y) := by
  funext i; simp only [cut, cat, h.1, h.2]; ext <;> dsimp only <;> split_ifs <;> first | rfl | omega
theorem skip_over {l m n : ℕ × ℕ} (h : l.1 = n.1 + m.1 ∧ l.2 = n.2 + m.2) (x y : Vals) : skip l (cat n x y) = skip m y := by
  rw [← skip_cat n x (y := y), skip_skip, skip_cat, ← h.1, ← h.2]
theorem cut_byCoef (n : ℕ × ℕ) (x : ℕ → Elt) : cut (8 * n.1, 16 * n.2) (byCoef n x) = byCoef n x := by
  rw [byCoef, cut_cut, min_self, min_self]
variable (tk v₀ r : Elt) (v : Vals)
theorem cut_recGap : cut (2944, 1280) (recGap tk v₀ v) = 0 ∧ cut (5912, 2608) (recGap tk v₀ v) = recGap tk v₀ v := by
  refine ⟨(cut_cat ..).trans (map_zero (cutL _)), ?_⟩
  rw [recGap, cut_over (m := (2968, 1328)) (by decide), cut_over (m := (2960, 1312)) (by decide),
    cut_over (m := (8 * (369, 81).1, 16 * (369, 81).2)) (by decide), cut_byCoef]
theorem skip_recGap : skip (2960, 1312) (recGap tk v₀ v) = byCoef (369, 81) fun b => (if b = 0 then v₀ else shareBlock v b) * tk := by
  rw [recGap, skip_over (m := (16, 32)) (by decide), skip_over (m := (8, 16)) (by decide), skip_cat]
theorem recordAt_recGap (b : ℕ) : shareBlock (recGap tk v₀ v) b = if b = 0 then v₀ else 0 := by
  unfold shareBlock
  split_ifs
  · rw [recGap, skip_cat, ← element_at_zero, element_cat_zero]
  · rw [(cut_recGap tk v₀ v).1, element_zero]
theorem tagKey_recGap : tagKey (recGap tk v₀ v) = tk := by
  rw [tagKey, recGap, skip_over (m := (8, 16)) (by decide), skip_cat, ← element_at_zero, element_cat_zero]
theorem tagAt_recGap (b : ℕ) : let y := (if b = 0 then v₀ else shareBlock v b) * tk
    (b < 369 → (tagAt (recGap tk v₀ v) b).1 = y.1) ∧ (b < 81 → (tagAt (recGap tk v₀ v) b).2 = y.2) := by
  rw [tagAt_eq, skip_recGap]; exact coefAt_byCoef (369, 81) _ b
theorem reads_recGap : tagKey (recGap tk v₀ v) = tk ∧ combineBy r (shareBlock (recGap tk v₀ v)) = r * v₀ := by
  refine ⟨tagKey_recGap .., Prod.ext ?_ ?_⟩ <;> simp only [combineBy, recordAt_recGap]
  · rw [sum_eq_single 0 (fun b _ h => by simp [h]) (by simp)]; simp
  · rw [sum_eq_single 0 (fun b _ h => by simp [h]) (by simp)]; simp
theorem share_parts {v : Vals} (hv : cut (2944, 1280) v = v) : shareBlock v 0 = 0 ∧ tagKey v = 0 ∧ ∀ b, tagAt v b = 0 := by
  refine ⟨?_, ?_, fun b => ?_⟩
  · rw [shareBlock, if_pos rfl, ← hv, skip_cut (by decide), wide_zero]
  · rw [tagKey, ← hv, skip_cut (by decide), wide_zero]
  · rw [tagAt_eq, ← hv, skip_cut (by decide)]; exact wide_zero
theorem tagged_recGap (hv : cut (2944, 1280) v = v) : let y := v + recGap tk v₀ v
    byCoef (369, 81) (fun b => shareBlock y b * tagKey y - tagAt y b) = 0 := by
  obtain ⟨h0, h1, h2⟩ := share_parts hv
  have e (b : ℕ) : shareBlock v b + (if b = 0 then v₀ else 0) = if b = 0 then v₀ else shareBlock v b := by
    split_ifs with h
    exacts [by rw [h, h0, zero_add], add_zero _]
  simp only [recordAt_add, tagKey_add, tagAt_add, h1, h2, zero_add, recordAt_recGap, tagKey_recGap, e]
  exact byCoef_eq_zero.2 ⟨fun b hb => sub_eq_zero.2 ((tagAt_recGap tk v₀ v b).1 hb).symm,
    fun b hb => sub_eq_zero.2 ((tagAt_recGap tk v₀ v b).2 hb).symm⟩

section
variable {x : OutputShares → Vals} {o γ : OutputShares} {c : Twin} {τ : Vals} (ht : γ .tagTest = c • τ)
include ht
theorem test_add (k : ℕ) : element ((o + γ) .tagTest) k = element (o .tagTest) k + up c * element τ k := by
  rw [Pi.add_apply, ht, element_add, element_smul]
theorem coin_gap {n : ℕ} (h : element τ n = 0) : entryCoin n (o + γ) = entryCoin n o := by
  rw [entryCoin, test_add ht, h, mul_zero, add_zero, entryCoin]
theorem key_gap {mo : Elt → OutputShares → Vals} (hx : x (o + γ) = x o + c • recGap tk v₀ v) (h0 : element τ 0 = tk)
    (h1 : element τ 1 = r * v₀) (hm : mo r (o + γ) = mo r o) : entryKey x mo r (o + γ) = entryKey x mo r o := by
  have e : combineBy r (shareBlock (x o + c • recGap tk v₀ v)) = combineBy r (shareBlock (x o)) + up c * (r * v₀) := by
    rw [← (reads_recGap tk v₀ r v).2, ← weighedBy_mul, ← weighedBy_add]
    exact congrArg _ (funext fun b => by rw [recordAt_add, recordAt_smul])
  rw [entryKey, entryKey, hx, hm, test_add ht, test_add ht, h0, h1, e, tagKey_add, tagKey_smul, tagKey_recGap,
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]
theorem more_gap (hm : cut (5912, 2608) (γ .keyMask) = c • recGap tk v₀ v)
    (h : fitSum (5960, 2704) r (cat (5912, 2608) (recGap tk v₀ v) τ) = 0) : more r (o + γ) = more r o := by
  rw [more, more, Pi.add_apply, Pi.add_apply, cat_add, ← cat_cut _ (γ .keyMask), hm, ht, cat_smul, ← fitSumL_apply, map_add, map_smul,
    fitSumL_apply, fitSumL_apply, h, smul_zero, add_zero]
theorem gap_gap {s l : Vals} (hx : x (o + γ) = x o + c • recGap tk v₀ v) (h : element l 0 * element τ 1 + element l 1 * element τ 0 +
    element τ 2 - combineBy r (tagAt (recGap tk v₀ v)) = element τ 4) : entryGap x s r l (o + γ) = entryGap x s r l o := by
  have e : combineBy r (tagAt (x o + c • recGap tk v₀ v)) = combineBy r (tagAt (x o)) + up c * combineBy r (tagAt (recGap tk v₀ v)) := by
    rw [← weighedBy_mul, ← weighedBy_add]
    exact congrArg _ (funext fun b => by rw [tagAt_add, tagAt_smul])
  simp only [entryGap, hx, test_add ht, e]
  exact congrArg narrow (by linear_combination up c * h)
theorem test_gap {s : Vals} {y : Elt} (h : y * element τ 3 + element τ 5 = 0) : entryTest s y (o + γ) = entryTest s y o := by
  simp only [entryTest, test_add ht]
  exact congrArg narrow (by linear_combination up c * h)
end
theorem fit_tail {w : Vals} (h : cut (48, 96) w = 0) : fitSum (5960, 2704) r (cat (5912, 2608) 0 w) = narrow (element w 6) := by
  have e : skip (5960, 2704) (cat (5912, 2608) 0 w) = skip (8 * 6, 16 * 6) w := skip_over (by decide) ..
  rw [fitSum, e, sum_eq_zero fun k hk => ?_, sum_eq_zero fun k hk => ?_]
  · exact congrArg narrow (add_zero _)
  · have h2 := congrArg (fun z => (z (k - 2608)).2) h
    have := mem_range.1 hk
    simp only [cat, cut] at h2 this ⊢
    split_ifs at h2 ⊢ <;> first | omega | simp [h2]
  · have h1 := congrArg (fun z => (z (k - 5912)).1) h
    have := mem_range.1 hk
    simp only [cat, cut] at h1 this ⊢
    split_ifs at h1 ⊢ <;> first | omega | simp [h1]
theorem blind_gap (y : ℕ → Elt) (h : y 6 = -wide (fitSum (5960, 2704) r (cat (5912, 2608) (recGap tk v₀ v) (row (Function.update y 6 0))))) :
    fitSum (5960, 2704) r (cat (5912, 2608) (recGap tk v₀ v) (row y)) = 0 := by
  have e : row y = row (Function.update y 6 0) + row (Pi.single 6 (y 6)) := by
    rw [← row_add]
    refine row_congr fun k _ => ?_
    by_cases c : k = 6
    · simp [c]
    · simp [c]
  have z : cut (48, 96) (row (Pi.single 6 (y 6))) = 0 := by
    funext i
    refine Prod.ext ?_ ?_ <;> simp only [cut, row_fst, row_snd] <;> split_ifs <;>
      first | rfl | (rw [Pi.single_eq_of_ne (by omega)]; simp)
  rw [e, ← add_zero (recGap tk v₀ v), cat_add, ← fitSumL_apply, map_add, fitSumL_apply, fitSumL_apply, fit_tail r z,
    element_row _ (by decide), Pi.single_eq_same, h, ← narrowAdd_apply (-_), map_neg, narrowAdd_apply, narrow_wide,
    cut_fitSum le_rfl le_rfl, add_neg_cancel]
theorem element_blind (φ : Elt) (n : ℕ) : element (cat (48, 96) 0 (narrow φ)) n = if n = 6 then φ else 0 := by
  refine elt_ext (fun c => ?_) fun c => ?_
  · have := c.2
    rw [vals4_element]; simp only [cat, narrow, nth_eq]
    split_ifs <;> first | omega | simp | skip
    subst n; exact congrArg _ (Fin.ext (by simp))
  · have := c.2
    rw [vals8_element]; simp only [cat, narrow, nth_eq]
    split_ifs <;> first | omega | simp | skip
    subst n; exact congrArg _ (Fin.ext (by simp))
theorem more_noted {k : ℕ} (hk : k = 4 ∨ k = 5) (e u : Vals) : fitSum (5960, 2704) r (cat (5912, 2608) 0 (noted True k r e u)) = 0 := by
  have z (x : Vals) : cut (48, 96) (cat (48, 96) 0 x) = 0 := (cut_cat ..).trans (map_zero (cutL _))
  have s (x y : Vals) : cat (5912, 2608) 0 (x - y) = cat (5912, 2608) 0 x - cat (5912, 2608) 0 y := by
    rw [eq_sub_iff_add_eq, ← cat_add, add_zero, sub_add_cancel]
  rw [noted, if_pos ⟨trivial, by omega⟩, s, ← fitSumL_apply, map_sub, fitSumL_apply, fitSumL_apply, fit_tail r (z _), sub_eq_zero]
  exact congrArg narrow ((element_blind _ 6).trans (if_pos rfl)).symm
theorem element_noted (hand : Prop) {k : ℕ} (hk : k = 3 ∨ k = 4 ∨ k = 5) (e u : Vals) {n : ℕ} (hn : n ≠ 6) :
    element (noted hand k r e u) n = element (picked hand k e u) n ∧ (¬ hand → element (noted hand k r e u) 6 = 0) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [noted]; split_ifs
    · rw [element_sub, fitSum, element_blind, if_neg hn, sub_zero]
    · rfl
  · rw [noted, if_neg fun c => h c.1, picked, only_eq, element_row _ (by decide)]
    rcases hk with rfl | rfl | rfl <;> simp [h]
theorem cut_noted (hand : Prop) (k : ℕ) (e u : Vals) : cut (64, 128) (noted hand k r e u) = noted hand k r e u := by
  have p : cut (64, 128) (picked hand k e u) = picked hand k e u := cut_cut ..
  rw [noted]; split_ifs
  · rw [← cutL_apply, map_sub, cutL_apply, cutL_apply, p, cut_over (m := (16, 32)) (by decide),
      cut_fitSum (by decide) (by decide)]
  · exact p
end MoulinHelped.Adaptive.Tags
