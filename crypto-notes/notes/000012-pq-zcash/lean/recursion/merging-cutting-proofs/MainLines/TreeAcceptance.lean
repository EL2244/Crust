import MainLines.MainTheorem
/-! V on trees, Cut, the existence of a rule for needed items, examples of the weight condition, the finders' pick, the work factors without collisions, the bound on the chance that a run is not open. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys
variable {S : Sys} (L : List (S.Ask × S.Ans))
/-- V accepts a tree: the local tests hold at every occurrence. -/
def Acc : S.Occ → Prop
  | .mk rc cnt kid => S.Local L (.mk rc cnt kid) ∧ ∀ c j, Acc (kid c j)
theorem acc_placed {tops} (h : ∀ z ∈ tops, Acc L z.1) {o p} (pl : Placed tops o p) : Acc L o ∧ S.Local L o := by
  have : Acc L o := by
    induction pl with
    | top m => exact h _ m
    | kid c j _ ih => exact ih.2 c j
  exact ⟨this, by cases o; exact this.1⟩
/-- o' is o with any set of node slots cut, at any depths. -/
inductive Cut : S.Occ → S.Occ → Prop
  | mk {rc cnt kid cnt' kid'} : (∀ c, cnt' c = cnt c ∨ (cnt' c = none ∧ ¬ S.leaf rc.id)) →
      (∀ c j j', j.val = j'.val → Cut (kid c j) (kid' c j')) → Cut (.mk rc cnt kid) (.mk rc cnt' kid')
theorem Cut.rc {o o' : S.Occ} (h : Cut o o') : o'.rc = o.rc := by cases h; rfl
theorem Cut.acc {o o' : S.Occ} (h : Cut o o') : Acc L o → Acc L o' := by
  induction h with
  | @mk rc cnt kid cnt' kid' h1 h2 ih =>
    rintro ⟨⟨a1, a2, a3, a4⟩, k⟩
    have same : ∀ c, cnt' c = cnt c → (Occ.mk rc cnt' kid').content c = (Occ.mk rc cnt kid).content c := fun c e => by
      have : (List.ofFn fun j => (kid' c j).rc) = List.ofFn fun j => (kid c j).rc :=
        List.ext_getElem (by simp [e]) fun i _ _ => by simp only [List.getElem_ofFn]; exact (h2 c _ _ (by rfl)).rc
      simp only [Occ.content, this]
      exact congrArg (Option.map _) e
    refine ⟨⟨a1, a2, fun l c hc => (same c ((h1 c).resolve_right fun h => h.2 l)).trans (a3 l c hc), fun c R hR => ?_⟩,
      fun c j => ?_⟩
    · exact a4 c R ((same c ((h1 c).resolve_right fun h => by simp [Occ.content, h.1] at hR)).symm.trans hR)
    · have lt := j.2
      have e := (h1 c).resolve_right fun h => by simp [h.1] at lt
      exact ih c ⟨j, e ▸ lt⟩ j rfl (k _ _)

/-- A rule for the needed items always exists. -/
theorem need_exists (t : Tree S.Ask S.Ans) (H : t.Run) (P : S.Item → Prop) (hP : ∀ a, P a → S.Fresh (t.qlog H) a.rc) :
    ∃ N : Finset S.Item, (∀ a ∈ N, P a) ∧ (∀ a ∈ N, ∀ a' ∈ N, a.rc.q 0 = a'.rc.q 0 → a.c = a'.c → a = a') ∧
      ∀ a, P a → ∃ a' ∈ N, a'.rc.q 0 = a.rc.q 0 ∧ a'.c = a.c := by
  let pick : S.Qry → S.Sl → Option S.Item := fun q c => if h : ∃ a, P a ∧ a.rc.q 0 = q ∧ a.c = c then some h.choose else none
  have sp : ∀ q c a, pick q c = some a → P a ∧ a.rc.q 0 = q ∧ a.c = c := fun q c a h => by
    simp only [pick] at h; split_ifs at h with e; exact Option.some.inj h ▸ e.choose_spec
  refine ⟨univ.biUnion fun x : t.Fork × S.Sl => (pick (t.qry x.1).1 x.2).toFinset, fun a h => ?_, fun a h a' h' e1 e2 => ?_,
    fun a h => ?_⟩
  · obtain ⟨x, -, h⟩ := mem_biUnion.mp h; exact (sp _ _ a (by simpa using h)).1
  · obtain ⟨x, -, h⟩ := mem_biUnion.mp h
    obtain ⟨x', -, h'⟩ := mem_biUnion.mp h'
    simp only [Option.mem_toFinset, Option.mem_def] at h h'
    rw [← (sp _ _ _ h).2.1, ← (sp _ _ _ h).2.2, e1, e2, (sp _ _ _ h').2.1, (sp _ _ _ h').2.2, h'] at h
    exact (Option.some.inj h).symm
  · obtain ⟨b, hb⟩ := hP a h
    obtain ⟨e, -, he⟩ := List.mem_map.mp hb
    have ex : ∃ a', P a' ∧ a'.rc.q 0 = a.rc.q 0 ∧ a'.c = a.c := ⟨a, h, rfl, rfl⟩
    refine ⟨ex.choose, mem_biUnion.mpr ⟨(e.1, a.c), mem_univ _, ?_⟩, ex.choose_spec.2⟩
    simp only [Option.mem_toFinset, Option.mem_def, (Prod.mk.inj he).1, pick, dif_pos ex]

/-- The weight condition from sizes: l lists the sizes of the slots of node records in the content. -/
theorem W_sizes {α : ℝ} (α0 : 0 ≤ α) (l : List ℕ) {sz : ℕ} (h : (l.map (1 + ·)).sum ≤ sz) :
    (l.map fun s => (1 + α) ^ (s + 1) - 1).sum ≤ (1 + α) ^ sz - 1 := by
  have one : 1 ≤ 1 + α := by linarith
  refine le_trans ?_ (sub_le_sub_right (pow_le_pow_right₀ one h) 1)
  clear h
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, pow_add _ (1 + s), add_comm s 1]
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ one (n := 1 + s))) (sub_nonneg.mpr
      (one_le_pow₀ one (n := (l.map (1 + ·)).sum)))]
/-- The weight condition from sizes and heights: l lists pairs (size, height). -/
theorem W_heights {α δ : ℝ} (α0 : 0 ≤ α) (δ0 : 0 ≤ δ) (l : List (ℕ × ℕ)) {sz ht : ℕ} (h : (l.map (1 + ·.1)).sum ≤ sz)
    (hh : ∀ z ∈ l, z.2 < ht) :
    (l.map fun z => 1 + α + (1 + δ) * (α * z.1 * (1 + δ) ^ z.2) - 1).sum ≤ α * sz * (1 + δ) ^ ht := by
  have one : 1 ≤ 1 + δ := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) α0) (by positivity))
  rw [Nat.cast_list_sum, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right]
  refine List.sum_le_sum fun z hz => ?_
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (hh z hz)) (mul_nonneg α0 (Nat.cast_nonneg z.1))
  have b := mul_le_mul_of_nonneg_left (one_le_pow₀ one (n := ht)) α0
  simp only [Function.comp, Nat.cast_add, Nat.cast_one, pow_succ] at *
  linarith

namespace Main
variable (M : Main S) (ok : S.OK)
include ok in
/-- The weights with which the finders pick an item are probabilities. -/
theorem pick_ok {N : ℝ} (Z0 : 0 < N * S.wb) (H : M.Run) (hN : #(M.Need H) ≤ N) :
    ∑ a ∈ M.Need H, a.w / (N * S.wb) ≤ 1 ∧ ∑ a ∈ M.Need H, a.wh / (N * S.wb) ≤ 1 := by
  have wb0 : 0 ≤ S.wb := not_lt.mp fun c => by nlinarith [(Nat.cast_nonneg _).trans hN]
  have h : ∑ a ∈ M.Need H, a.wh ≤ N * S.wb := (sum_le_card_nsmul _ _ _ fun a ha => ok.wb _ _ _ (loc' ha).2.1).trans
    ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right hN wb0))
  simp only [← sum_div, div_le_one Z0]
  refine ⟨(sum_le_sum fun a _ => ?_).trans h, h⟩
  unfold Item.wh Item.w Sys.wh; split_ifs with l
  exacts [by rw [Sys.w, if_pos l]; exact le_add_of_nonneg_right (by positivity), le_rfl]
/-- Without collisions the work factors hold. -/
theorem work_of_inj {T N : ℝ} (hD : ∀ id i, Function.Injective (S.D id i)) (hh : Function.Injective S.h) (TW : 0 ≤ T / S.W') :
    M.Work T N := by
  have n1 : ∀ ω tp a, ¬ M.DevWin ω tp a := fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, h⟩ => h.1 (hD _ _ h.2)
  have n2 : ∀ ω tp a, ¬ M.ColWin ω tp a := fun _ _ _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h.1 (hh h.2)
  exact ⟨by simp only [ind_neg (n1 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    by simp only [ind_neg (n2 _ _ _), mul_zero, sum_const_zero]; simp [Space.MeanU],
    (Law.P_mono _ fun _ ⟨_, _, _, _, _, _, h⟩ => h.1 (hD _ _ h.2)).trans ((Law.P_false _).trans_le (mul_nonneg TW
      (add_nonneg zero_le_one (Law.E_nonneg _ fun _ => sum_nonneg fun _ _ => rc_nonneg _ _))))⟩
theorem not_open (Q T : ℕ) (hQ : ∀ H, M.t.nq H ≤ Q) (hT : ∀ s, #(M.flds s) ≤ T) (QT : Q ≤ T) {κ : ℝ}
    (hκ : M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) ≤ κ) : M.law.P (¬ M.Open ·) ≤ κ + 1.5 * Q * T / Fintype.card S.Link :=
  (Law.P_mono _ fun H h => by unfold Open at h; tauto).trans ((Law.P_or _ _ _).trans (add_le_add hκ (M.clash_prob Q T hQ hT QT)))
end Main
end TapeTheorems.CompiledLine
