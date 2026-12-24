import MainLines.TreeAcceptance
/-! No declared integers; sizes; the simplest case; using witnesses. -/
open Finset BigOperators Classical
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace TapeTheorems.CompiledLine
open Car Sys Space
variable {S : Sys}
namespace Main
variable (M : Main S) (ok : S.OK)
/-- a is at or below a' along parents. -/
def Below (H : M.Run) : S.Item → S.Item → Prop := Relation.ReflTransGen fun a a' => ∃ j, M.up H a = some (a', j)
include ok
/-- A false item has a caught or missed item at or above it. -/
theorem false_above (ω : M.X) (tp : M.Tapes) : ∀ a ∈ M.Need ω.1, ¬ S.leaf a.rc.id → M.fls ω tp a ≤ ∑ a' ∈ M.Need ω.1,
    ind (M.Below ω.1 a a') * (ind (¬ S.leaf a'.rc.id) * (ind (M.Caught ω tp a') + M.mis ω tp a')) := by
  set g := fun a' : S.Item => ind (¬ S.leaf a'.rc.id) * (ind (M.Caught ω tp a') + M.mis ω tp a') with hg
  have g0 : ∀ a, 0 ≤ g a := fun a => mul_nonneg (ind_nonneg _) (add_nonneg (ind_nonneg _) mis_nonneg)
  by_contra no
  push Not at no
  obtain ⟨a, ha, mx⟩ := exists_max_image {a ∈ M.Need ω.1 | ¬ S.leaf a.rc.id ∧
    ∑ a' ∈ M.Need ω.1, ind (M.Below ω.1 a a') * g a' < M.fls ω tp a} (M.rk ω.1) (no.imp fun a h => mem_filter.mpr h)
  obtain ⟨ha, nl, lt⟩ := mem_filter.mp ha
  have one : M.fls ω tp a ≤ 1 := by unfold fls; cases M.site ω.1 a _; exacts [zero_le_one, ind_le_one _]
  have term : ∀ a' ∈ M.Need ω.1, M.Below ω.1 a a' → ¬ S.leaf a'.rc.id → ind (M.Caught ω tp a') + M.mis ω tp a' < M.fls ω tp a :=
    fun a' h b l => lt_of_le_of_lt (le_trans (by simp [hg, ind_pos b, ind_pos l]) (single_le_sum
      (fun a' _ => mul_nonneg (ind_nonneg (M.Below ω.1 a a')) (g0 a')) h)) lt
  have f := false_le (tp := tp) ok ha nl
  have t0 := term a ha .refl nl
  have m0 := mis_nonneg (ω := ω) (tp := tp) (a := a)
  rcases up_spec ha with ⟨b, h1, -⟩ | ⟨z, a1, j, -, h2, h3, h4, -, h6⟩
  · simp only [up, h1, Sum.elim_inl, Option.elim_none] at f; linarith
  have t1 := term a1 h3 (.single ⟨j, h2⟩) h4
  have c0 : ind (M.Caught ω tp a) = 0 := ind_neg fun c => by rw [ind_pos c] at t0; linarith
  have m1 : M.mis ω tp a1 = 0 := by
    have := ind_nonneg (M.Caught ω tp a1)
    unfold mis at t1 ⊢
    cases hs : M.site ω.1 a1 (S.io a1.rc.id)
    exacts [rfl, ind_neg fun c => by rw [hs, Option.elim_some, gMiss, ind_pos c] at t1; linarith]
  refine absurd (mx a1 (mem_filter.mpr ⟨h3, h4, lt_of_le_of_lt (sum_le_sum fun a' _ => mul_le_mul_of_nonneg_right
    (ind_mono fun b => Relation.ReflTransGen.head ⟨j, h2⟩ b) (g0 a')) (lt.trans_le ?_)⟩)) (not_le.mpr h6)
  simpa only [h2, Option.elim_some, c0, m1, zero_add, add_zero] using f
theorem fail_free {α Δ : ℝ} (hα : ∀ id hd c, S.α id hd c ≤ α) (α0 : 0 ≤ α) (lt : α * Δ < 1)
    (hw : ∀ id hd c, S.wn id hd c = 1 / (1 - α * Δ))
    (hΔ : ∀ H, ∀ a' ∈ M.Need H, ∑ a ∈ M.Need H, ind (¬ S.leaf a.rc.id ∧ M.Below H a a') ≤ Δ)
    {T N : ℝ} (T0 : 0 ≤ T) (Z0 : 0 < N * S.wb) (work : M.Work T N) :
    M.space.PP.real (Ev M.Wins)ᶜ ≤ M.law.P (¬ M.Open ·) + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) +
      M.NN (S.Λ T S.wn (S.F * S.wn)) := by
  have p : 0 < 1 - α * Δ := sub_pos.mpr lt
  refine M.fail_NN ok T0 Z0 work _ _ (fun _ _ _ => mul_nonneg (F0 _ _ _) (zero_le_one.trans (ok.wn1 _ _ _)))
    (fun H a ha nl => ?_) fun n => ?_
  · change _ ≤ S.F _ _ _ * _
    rw [Sys.F, ← (((loc' ha).2.2.2 _ _ (content ha)).2 nl).1, List.map_map, ← List.sum_map_mul_right]
    refine List.sum_le_sum fun r _ => (sum_le_card_nsmul _ _ _ fun c _ => ?_).trans_eq (nsmul_eq_mul _ _)
    unfold Sys.w; split_ifs; exacts [ok.wn1 _ _ _, (hw _ _ _).trans_le (hw _ _ _).ge]
  have h1 := M.miss_le ok n S.wn fun _ _ _ => zero_le_one.trans (ok.wn1 _ _ _)
  have h3 := M.SI_add n (fun ω tp a => ind (¬ S.leaf a.rc.id) * M.mis ω tp a)
    fun ω tp a => ind (¬ S.leaf a.rc.id) * (S.wn a.rc.id a.rc.hd a.c - 1) * M.mis ω tp a
  simp only [← add_mul, ← mul_one_add, add_sub_cancel] at h3
  have h2 := (M.space.Mean_mono n (f := fun ω tp => ∑ a ∈ M.Need ω.1, ind (¬ S.leaf a.rc.id) * S.wn a.rc.id a.rc.hd a.c *
      S.α a.rc.id a.rc.hd a.c * M.fls ω tp a) fun ω tp _ => ?_).trans_eq (M.SI_add n
    (fun ω tp a => (a.w - 1) * ind (M.Caught ω tp a))
    fun ω tp a => ind (¬ S.leaf a.rc.id) * (S.wn a.rc.id a.rc.hd a.c - 1) * M.mis ω tp a)
  · unfold SI at *; linarith
  refine (sum_le_sum (g := fun a => ∑ a' ∈ M.Need ω.1, α / (1 - α * Δ) * ind (¬ S.leaf a.rc.id ∧ M.Below ω.1 a a') *
    (ind (¬ S.leaf a'.rc.id) * (ind (M.Caught ω tp a') + M.mis ω tp a'))) fun a ha => ?_).trans
      (sum_comm.trans_le (sum_le_sum fun a' ha' => ?_))
  · by_cases l : S.leaf a.rc.id
    · simp [ind, l]
    · simp only [ind_and, ind_pos l, one_mul, mul_assoc (α / _), ← mul_sum, hw, one_div_mul_eq_div]
      exact mul_le_mul (div_le_div_of_nonneg_right (hα _ _ _) p.le) (M.false_above ok ω tp a ha l) fls_nonneg (by positivity)
  · rw [← sum_mul, ← mul_sum]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hΔ _ a' ha') (by positivity))
      (mul_nonneg (ind_nonneg _) (add_nonneg (ind_nonneg _) mis_nonneg))).trans_eq ?_
    by_cases l : S.leaf a'.rc.id
    · simp [Sys.w, ind, l]
    · simp only [Item.w, Sys.w, if_neg l, ind_pos l, hw]; field_simp; ring
/-- Extractor and algorithm together: 2 + T_N + T_L in draws. -/
theorem using_time (n : ℕ) : M.space.Mean n (fun ω tp => 2 + ∑ a ∈ M.Need ω.1, M.rc ω.1 a +
    ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ≤ 2 + M.NN S.ΛN + M.NN S.ΛL := by
  rw [Mean_add, Mean_run, Law.E_add, Law.E_const]
  refine add_le_add (add_le_add le_rfl (le_trans (le_of_eq ?_) M.TN_le)) (M.fill_cost ok n)
  simp only [space, Law.E_ext, Law.E_const]; rfl
omit ok in
theorem need_card {Q cb : ℕ} (hQ : ∀ H, M.t.nq H ≤ Q) (hc : ∀ id, #(S.slots id) ≤ cb) (H : M.Run) : #(M.Need H) ≤ cb * Q := by
  refine (card_le_mul_card_image (f := fun a : S.Item => a.rc.q 0) _ cb fun q hq => ?_).trans (Nat.mul_le_mul_left _ ?_)
  · obtain ⟨a0, -, rfl⟩ := mem_image.mp hq
    refine (card_le_card_of_injOn (·.c) (fun a ha => ?_) fun a ha a' ha' e => M.need_one H a (mem_filter.mp ha).1 a'
      (mem_filter.mp ha').1 ((mem_filter.mp ha).2.trans (mem_filter.mp ha').2.symm) e).trans (hc a0.rc.id)
    exact (Rec.of_q (mem_filter.mp ha).2).1 ▸ slot_mem (mem_filter.mp ha).1
  · refine (card_le_card (t := ((M.L H).map (·.1.1)).toFinset) fun q hq => ?_).trans ((List.toFinset_card_le _).trans ?_)
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hq
      obtain ⟨b, hb⟩ := (M.need_ok H a ha).2.2.1
      exact List.mem_toFinset.mpr (List.mem_map_of_mem hb)
    · simpa [Tree.qlog] using (M.t.log_length H).trans (hQ H)
end Main

theorem flat {β : Type} [AddCommMonoid β] (R : List S.Rec) (g : S.Rec → S.Sl → β) :
    (R.flatMap fun r => if S.leaf r.id then [] else (S.slots r.id).toList.map (g r)).sum =
    (R.map fun r => if S.leaf r.id then 0 else ∑ c ∈ S.slots r.id, g r c).sum := by
  induction R with
  | nil => rfl
  | cons r R ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]; split_ifs <;> simp
/-- Declared sizes give the weight condition. -/
theorem weights_of_sizes {α : ℝ} (α0 : 0 ≤ α) (sz : S.Ty → S.Hd → S.Sl → ℕ) (hα : ∀ id hd c, S.α id hd c = α)
    (hw : ∀ id hd c, S.wn id hd c = (1 + α) ^ (sz id hd c + 1)) (rule : ∀ id hd c R, S.rule id hd c R →
      (R.map fun r => if S.leaf r.id then 0 else ∑ c' ∈ S.slots r.id, (1 + sz r.id r.hd c')).sum ≤ sz id hd c) :
    S.Weights fun id hd c => (1 + α) ^ sz id hd c - 1 := by
  refine ⟨fun _ _ _ => sub_nonneg.mpr (one_le_pow₀ (by linarith)), fun _ _ _ => by rw [hw, hα]; ring, fun id hd c R h => ?_⟩
  have := W_sizes α0 (R.flatMap fun r => if S.leaf r.id then [] else (S.slots r.id).toList.map (sz r.id r.hd))
    (sz := sz id hd c) (le_trans (le_of_eq ?_) ((flat R _).trans_le (rule id hd c R h)))
  · refine le_trans (le_of_eq ?_) this
    simp only [List.map_flatMap, apply_ite (List.map _), List.map_nil, List.map_map, flat]
    refine congrArg _ (List.map_congr_left fun r _ => ?_)
    unfold Sys.w; split_ifs <;> simp [hw]
  · simp only [List.map_flatMap, apply_ite (List.map _), List.map_nil, List.map_map]; rfl
theorem pow_three {N : ℕ} (h : 6 ≤ N) : (1 + 1 / (N : ℝ)) ^ (N + 1) ≤ 3 := by
  by_cases s : N < 10
  · interval_cases N <;> norm_num
  have n : (10 : ℝ) ≤ N := by exact_mod_cast not_lt.mp s
  have a : (1 + 1 / (N : ℝ)) ^ N ≤ Real.exp 1 := (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le
    (Real.add_one_le_exp _)) N).trans_eq (by rw [← Real.exp_nat_mul]; congr 1; field_simp)
  have b : 1 / (N : ℝ) ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) n
  rw [pow_succ]
  nlinarith [Real.exp_one_lt_d9, mul_le_mul a (add_le_add_right b 1) (by positivity) (Real.exp_pos 1).le]
/-- l_j = 2 k_j and ν_j = 6 N; k_1 is r.k1 + 1. -/
def _root_.TapeTheorems.RP.Simple {K : Type} (r : RP K) (N : ℕ) : Prop := r.l1 = 2 * (r.k1 + 1) ∧ r.l2 = 2 * (r.k2 + 1) ∧
  r.l3 = 2 * ((r.k1 + 1) * (r.k2 + 1)) ∧ r.ν1 = 6 * N ∧ r.ν2 = 6 * N ∧ r.ν3 = 6 * N
theorem simple_reader {K : Type} [Field K] [Fintype K] {r : RP K} {N : ℕ} (h : r.Simple N) (hN : 6 ≤ N) :
    r.α ≤ 1 / N ∧ r.ζ ≤ 108 * N ^ 2 / Fintype.card K ∧ r.n ≤ 12 * N * ((r.k1 + 2) * (r.k2 + 2)) := by
  obtain ⟨a, b, c, d, e, f⟩ := h
  have n : (6 : ℝ) ≤ N := by exact_mod_cast hN
  have β : ∀ k : ℕ, RP.β (2 * k) k ≤ 2 := fun k => by
    rw [RP.β, show 2 * k + 1 - k = k + 1 by omega, div_le_iff₀ (by positivity)]; push_cast; linarith
  have β1 := β (r.k1 + 1); have β2 := β (r.k2 + 1); have β3 := β ((r.k1 + 1) * (r.k2 + 1))
  simp only [RP.α, RP.ζ, RP.n, a, b, c, d, e, f]
  push_cast
  refine ⟨?_, div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (N : ℝ)]) (Nat.cast_nonneg _), by nlinarith⟩
  rw [← add_div, ← add_div, div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
/-- The setting of the simplest case. -/
structure Simplest (S : Sys) (sz : S.Ty → S.Hd → S.Sl → ℕ) (N cb ℓ k1 k2 r t : ℕ) (F ε : ℝ) : Prop where
  N6 : 6 ≤ N
  sz_le : ∀ id hd c, S.allowed id hd → sz id hd c ≤ N
  rule : ∀ id hd c R, S.rule id hd c R →
    (R.map fun r => if S.leaf r.id then 0 else ∑ c' ∈ S.slots r.id, (1 + sz r.id r.hd c')).sum ≤ sz id hd c
  α : ∀ id hd c, S.α id hd c = 1 / N
  wn : ∀ id hd c, S.wn id hd c = (1 + 1 / N) ^ (sz id hd c + 1)
  rp : ∀ id hd c, (S.rp id hd c).Simple N ∧ (S.rp id hd c).k1 + 1 ≤ k1 ∧ (S.rp id hd c).k2 + 1 ≤ k2
  full : S.W' = S.W
  types : ∀ id, #(S.slots id) ≤ cb ∧ S.ℓ id ≤ ℓ ∧ S.last id + 1 ≤ r ∧ S.t id ≤ t ∧ ∀ i, S.ε id i ≤ ε
  (F0 : 0 ≤ F) (F_le : ∀ id hd c, S.F id hd c ≤ F) (ε0 : 0 ≤ ε)
  wb3 : 3 ≤ S.wb
  wbL : ∀ id, S.leaf id → 1 + (S.v id : ℝ) / (S.e id + 1) ≤ S.wb
theorem fold_le (l : List ℝ) {b : ℝ} (b0 : 0 ≤ b) (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact b0
  | cons a l ih => exact max_le (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
theorem Simplest.max {sz N cb ℓ k1 k2 r t F ε} (h : Simplest S sz N cb ℓ k1 k2 r t F ε) (ok : S.OK) {T : ℝ} (T0 : 0 ≤ T) :
    S.Max (S.Λ T (1 + fun id hd c => (1 + 1 / (N : ℝ)) ^ sz id hd c - 1) (S.F + fun id hd c => (1 + 1 / (N : ℝ)) ^ sz id hd c - 1))
      (cb * (3 * (ε + T / S.W) + 1 * (S.wb * ℓ * T / S.W) + 1 * (3 * (108 * N ^ 2 / Fintype.card S.K) +
        12 * N * ((k1 + 1) * (k2 + 1)) * T * (1 / S.W + (F + 2) * (S.wb * (r + t + 3) / S.W))))) := by
  have W0 := ok.W0; have F0 := h.F0; have ε0 := h.ε0
  have wb0 : 0 ≤ S.wb := by linarith [h.wb3]
  have one : 1 ≤ 1 + 1 / (N : ℝ) := le_add_of_nonneg_right (by positivity)
  refine ⟨by positivity, fun id hd al i _ => (mul_le_of_le_one_left (sum_nonneg fun c _ => Main.Λ0 ok T0
    (fun _ _ _ => by simp; positivity) (fun _ _ _ => add_nonneg (Main.F0 _ _ _) (sub_nonneg.mpr (one_le_pow₀ one))) _ _ _ _)
    (pow_le_one₀ (by norm_num) (by norm_num))).trans ((sum_le_card_nsmul _ _ _ fun c _ => ?_).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h.types id).1) (by positivity))))⟩
  have p : ∀ j ≤ N + 1, (1 + 1 / (N : ℝ)) ^ j ≤ 3 := fun j hj => (pow_le_pow_right₀ one hj).trans (pow_three h.N6)
  have p0 := p _ ((h.sz_le id hd c al).trans (Nat.le_succ _))
  have a1 : S.w id hd c ≤ 3 := by
    unfold Sys.w; split_ifs; exacts [by norm_num, h.wn _ _ _ ▸ p _ (Nat.succ_le_succ (h.sz_le id hd c al))]
  obtain ⟨-, a2, a3⟩ := simple_reader (h.rp id hd c).1 h.N6
  have a4 : (S.rp id hd c).n ≤ 12 * N * ((k1 + 1) * (k2 + 1)) := a3.trans (by
    have : ((S.rp id hd c).k1 + 2 : ℝ) ≤ k1 + 1 := by exact_mod_cast Nat.succ_le_succ (h.rp id hd c).2.1
    have : ((S.rp id hd c).k2 + 2 : ℝ) ≤ k2 + 1 := by exact_mod_cast Nat.succ_le_succ (h.rp id hd c).2.2
    gcongr)
  have a5 : S.Ξ id hd c ≤ S.wb * (r + t + 3) / S.W := fold_le _ (by positivity) (List.forall_mem_map.mpr fun j _ => by
    have b1 : (S.last j + 1 : ℝ) ≤ r := by exact_mod_cast (h.types j).2.2.1
    have b2 : (S.t j : ℝ) ≤ t := by exact_mod_cast (h.types j).2.2.2.1
    have b3 : (if S.leaf j then 1 + (S.v j : ℝ) / (S.e j + 1) else 1) ≤ S.wb := by
      split_ifs with l; exacts [h.wbL j l, by linarith [h.wb3]]
    rw [h.full, ← add_div]
    refine div_le_div_of_nonneg_right ?_ W0.le
    nlinarith [mul_le_mul_of_nonneg_left b3 (by positivity : (0 : ℝ) ≤ S.t j + 2), h.wb3, Nat.cast_nonneg (α := ℝ) r])
  have a6 := ok.wb id hd c al
  have a7 := h.F_le id hd c
  have := Main.w0 ok id hd c; have := Main.wh0 ok id hd c; have := ok.ε0 id i; have := Main.F0 id hd c
  have := Main.Ξ0 id hd c; have := (S.rp id hd c).ζ0; have := (S.rp id hd c).n0
  have := sub_nonneg.mpr (one_le_pow₀ one (n := sz id hd c))
  simp only [Sys.Λ, h.full, Pi.add_apply, Pi.one_apply, add_sub_cancel]
  gcongr
  exacts [(h.types id).2.2.2.2 i, ind_le_one _, (h.types id).2.1, ind_le_one _, by linarith]
end TapeTheorems.CompiledLine
