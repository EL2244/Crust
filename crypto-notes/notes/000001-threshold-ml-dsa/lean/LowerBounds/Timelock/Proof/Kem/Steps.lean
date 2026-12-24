import LowerBounds.Timelock.Proof.Kem.Observer
/-! The observer opens a view whose recorded keys are authorized. -/

namespace LowerBounds.Timelock.Kem

open Finset LowerBounds.Timelock LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

variable {K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr : Type*}

theorem flatten_len {α : Type*} (b : ℕ) : ∀ L : List (List α), (∀ l ∈ L, l.length ≤ b) → L.flatten.length ≤ L.length * b
  | [], _ => by simp
  | l :: L, h => by
    have := flatten_len b L fun l' hl => h l' (by simp [hl])
    have := h l (by simp)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem four {A S B M : Type*} [Fintype A] [Fintype S] [Fintype B] [Fintype M] (a b : ℝ) (ws : S → ℝ) (wm : M → ℝ)
    (f : A → S → B → M → ℝ) : ∑ x, ∑ s, a * ws s * ∑ y, ∑ m, b * wm m * f x s y m =
      ∑ s, ∑ m, ws s * wm m * (a * b * ∑ x, ∑ y, f x s y m) := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

namespace Scheme
variable (Z : Scheme K Pb Rho Ct Sk Adv Rel Θs Msg Rw Wr)

noncomputable def Tr (v : ℕ) (θo : Encaps Pb Rho Ct Sk) (p : Adv) (rs : ℕ → Option Rel) (c : (Pb → Rho) × Msg × Rw) : Tree K Pb Bool :=
  toTree θo (bind (Z.derive p) fun out => mapT (fun m' => decide (m' = c.2.1))
    (Z.decrypt v p rs (Z.keys v p out) (Z.enc v p (Z.keys v p out) (encapsulated (θo, c.1)) c.2)))

theorem Tr_spec (v : ℕ) (Γ : K → Pb) (θo : Encaps Pb Rho Ct Sk) (p : Adv) (rs : ℕ → Option Rel) (c : (Pb → Rho) × Msg × Rw) :
    let l := Z.keys v p (Tree.run (answer Γ θo) (Z.derive p))
    let T := Z.decrypt v p rs l (Z.enc v p l (encapsulated (θo, c.1)) c.2)
    Tree.run Γ (Z.Tr v θo p rs c) = decide (Tree.run (answer Γ θo) T = c.2.1) ∧
      Tree.calls Γ (Z.Tr v θo p rs c) = xs (Tree.calls (answer Γ θo) (Z.derive p)) ++ xs (Tree.calls (answer Γ θo) T) := by
  intro l T
  unfold Tr
  rw [(toTree_spec Γ θo _).1, (toTree_spec Γ θo _).2, run_bind, run_mapT, calls_bind, calls_mapT]
  exact ⟨rfl, List.filterMap_append⟩

variable [Fintype K] [Fintype Pb]

theorem observer_win (hmono : ∀ v p l s t, s ⊆ t → Z.auth v p l s → Z.auth v p l t)
    (hopen : ∀ v p l cts M sk r U, U ⊆ l.toFinset → Z.auth v p l U →
      Z.unwrap v p l cts (Z.wrap v p l cts M (restrict l.toFinset sk) r) (restrict U sk) = M)
    (Td qA R m v : ℕ) (hD : ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td) (hA : ∀ p, AtMost (Z.derive p) qA) (hv : v ≤ R)
    (cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw) (Γ : K → Pb) (θ : Encaps Pb Rho Ct Sk × Θs) (rs : ℕ → Option Rel)
    (c : (Pb → Rho) × Msg × Rw)
    (h : Z.auth v (Z.pub Γ θ).1 (Z.list v Γ θ) ((RecAdv (fun θo p => toTree θo (Z.derive p)) Z.Tr R m v θ.1 (Z.pub Γ θ).1 rs cs Γ).image Γ ∩
      (Z.list v Γ θ).toFinset)) :
    Tree.run (answer Γ θ.1) (Z.observer R m v (qA + (R - 1) * m * Td) cs (Z.pub Γ θ).1 rs (Z.challenge v Γ θ c)) = c.2.1 := by
  set p := (Z.pub Γ θ).1
  set H := answer Γ θ.1
  have htr : ∀ j c', Tree.run H (Z.test j p rs (Z.out Γ θ) c') = xs (Tree.calls H (Z.decrypt j p (trunc j rs) (Z.list j Γ θ)
      (Z.enc j p (Z.list j Γ θ) (encapsulated (θ.1, c'.1)) c'.2))) := fun j c' => by
    have e : Tree.run H (encapsAll (K := K) c'.1 (Z.list j Γ θ) (fun _ => none, fun _ => none)) =
        (restrict (Z.list j Γ θ).toFinset (encapsulated (θ.1, c'.1)).1, restrict (Z.list j Γ θ).toFinset (encapsulated (θ.1, c'.1)).2) := by
      rw [encapsAll_run]; refine Prod.ext (funext fun ek => ?_) (funext fun ek => ?_) <;> simp [restrict, encapsulated]
    change Tree.run H (bind (encapsAll c'.1 (Z.list j Γ θ) (fun _ => none, fun _ => none)) _) = _
    rw [run_bind, e, run_mapT, recording_run]; rfl
  set xl := xs (Tree.calls H (Z.derive p)) ++
    (((idx R m v).map fun ji => Z.test ji.1 p rs (Z.out Γ θ) (cs ji.1 ji.2)).map (Tree.run H)).flatten
  have hlen : xl.length ≤ qA + (R - 1) * m * Td := by
    have h1 : (xs (Tree.calls H (Z.derive p))).length ≤ qA := (List.length_filterMap_le _ _).trans ((hA p).len H)
    have h2 := flatten_len Td (((idx R m v).map fun ji => Z.test ji.1 p rs (Z.out Γ θ) (cs ji.1 ji.2)).map (Tree.run H))
      fun l hl => by
        simp only [List.map_map, List.mem_map, Function.comp] at hl
        obtain ⟨ji, -, rfl⟩ := hl
        rw [htr]; exact (List.length_filterMap_le _ _).trans ((hD _ _ _ _ _).len H)
    have h3 := Nat.mul_le_mul_right Td (idx_len R m v hv)
    simp only [List.length_map] at h2
    simp only [xl, List.length_append]; omega
  set U := (Z.list v Γ θ).toFinset.filter fun ek => ∃ x ∈ xl, Γ x = ek
  have hrun : Tree.run H (Z.observer R m v (qA + (R - 1) * m * Td) cs p rs (Z.challenge v Γ θ c)) =
      Z.unwrap v p (Z.list v Γ θ) (Z.challenge v Γ θ c).1 (Z.challenge v Γ θ c).2 (restrict U (encapsulated (θ.1, c.1)).2) := by
    unfold observer
    rw [run_bind, recording_run, run_bind, inTurn_run, run_bind, keyPairs_run, run_mapT]
    change Z.unwrap v p (Z.list v Γ θ) _ _ (Tree.run H (decapsAll ((xl.take _).map _) _ (Z.list v Γ θ) _)) = _
    rw [List.take_of_length_le hlen, decapsAll_run Γ θ.1 c.1 xl _ _ _ fun ek hek => by simp [challenge, enc, restrict, encapsulated, hek]]
    congr 1; funext ek; simp [restrict, U, encapsulated]
  rw [hrun]
  refine hopen v p _ _ c.2.1 _ c.2.2 U (filter_subset _ _) (hmono _ _ _ _ _ (fun ek hek => ?_) h)
  obtain ⟨h1, h2⟩ := mem_inter.1 hek
  obtain ⟨x, hx, rfl⟩ := mem_image.1 h1
  refine mem_filter.2 ⟨h2, x, ?_, rfl⟩
  simp only [RecAdv, mem_union, List.mem_toFinset, mem_biUnion, mem_univ, true_and] at hx
  rcases hx with hx | ⟨j, hj, i, hx⟩
  · rw [(toTree_spec Γ θ.1 _).2] at hx; exact List.mem_append_left _ hx
  · rw [(Z.Tr_spec j Γ θ.1 p _ _).2, List.mem_append] at hx
    rcases hx with hx | hx
    · exact List.mem_append_left _ hx
    · refine List.mem_append_right _ (List.mem_flatten.2 ⟨_, ?_, hx⟩)
      simp only [List.map_map, List.mem_map, Function.comp]
      exact ⟨(j, i), by simp only [idx, mem_toList, mem_product, mem_univ, and_true]; exact hj, htr j (cs j i)⟩

variable [Fintype Rho] [Fintype Ct] [Fintype Sk] [Fintype Θs] [Fintype Msg] [Fintype Rw]

noncomputable def wθ (ws : Θs → ℝ) (θ : Encaps Pb Rho Ct Sk × Θs) : ℝ := (Fintype.card (Encaps Pb Rho Ct Sk) : ℝ)⁻¹ * ws θ.2
noncomputable def wc (wm : Msg × Rw → ℝ) (c : (Pb → Rho) × Msg × Rw) : ℝ := (Fintype.card (Pb → Rho) : ℝ)⁻¹ * wm c.2

omit [Fintype K] in
theorem hit_avg [Nonempty (Encaps Pb Rho Ct Sk)] [Nonempty Rho] (ws : Θs → ℝ) (hs0 : ∀ s, 0 ≤ ws s) (hs1 : ∑ s, ws s = 1)
    (wm : Msg × Rw → ℝ) (hm0 : ∀ x, 0 ≤ wm x) (hm1 : ∑ x, wm x = 1) (qs Td : ℕ) (hS : ∀ s, AtMost (Z.setupDerive s) qs)
    (hD : ∀ v p rs l ct, AtMost (Z.decrypt v p rs l ct) Td) (hq : 2 * (qs + Td) ≤ Fintype.card Rho) (v : ℕ) (Γ : K → Pb) :
    ∑ θ, wθ ws θ * Pw (wc wm) (fun c => Hit Γ (Z.Pc v θ.2 c.2) (θ.1, c.1)) ≤ 2 * (qs + Td) / Fintype.card Rho := by
  have hO : (0 : ℝ) < Fintype.card (Encaps Pb Rho Ct Sk) := by exact_mod_cast Fintype.card_pos
  have hP : (0 : ℝ) < Fintype.card (Pb → Rho) := by exact_mod_cast Fintype.card_pos
  have hR : (0 : ℝ) < Fintype.card Rho := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ s mr, (Fintype.card (Encaps Pb Rho Ct Sk) : ℝ)⁻¹ * (Fintype.card (Pb → Rho) : ℝ)⁻¹ *
      ∑ x : Encaps Pb Rho Ct Sk, ∑ y : Pb → Rho, (if Hit Γ (Z.Pc v s mr) (x, y) then (1 : ℝ) else 0) ≤
      2 * (qs + Td) / Fintype.card Rho := fun s mr => by
    have hc := hit_count Γ (Z.Pc v s mr) (qs + Td) fun d => AtMost.bind (hS s) fun _ => hD _ _ _ _ _
    have e : ∑ x : Encaps Pb Rho Ct Sk, ∑ y : Pb → Rho, (if Hit Γ (Z.Pc v s mr) (x, y) then (1 : ℝ) else 0) =
        (univ.filter (Hit Γ (Z.Pc v s mr))).card := by
      rw [card_filter]; push_cast
      exact (Fintype.sum_prod_type (f := fun ω : Encaps Pb Rho Ct Sk × (Pb → Rho) =>
        if Hit Γ (Z.Pc v s mr) ω then (1 : ℝ) else 0)).symm
    have h2 : (univ.filter (Hit Γ (Z.Pc v s mr))).card * Fintype.card Rho ≤
        2 * (qs + Td) * Fintype.card (Encaps Pb Rho Ct Sk × (Pb → Rho)) := by
      have : Fintype.card Rho ≤ 2 * (Fintype.card Rho - (qs + Td)) := by omega
      calc _ ≤ (univ.filter (Hit Γ (Z.Pc v s mr))).card * (2 * (Fintype.card Rho - (qs + Td))) := Nat.mul_le_mul_left _ this
        _ = 2 * ((univ.filter (Hit Γ (Z.Pc v s mr))).card * (Fintype.card Rho - (qs + Td))) := by ring
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hc
    rw [Fintype.card_prod] at h2
    have h3 : ((univ.filter (Hit Γ (Z.Pc v s mr))).card : ℝ) * Fintype.card Rho ≤
        2 * (qs + Td) * (Fintype.card (Encaps Pb Rho Ct Sk) * Fintype.card (Pb → Rho)) := by exact_mod_cast h2
    rw [e, le_div_iff₀ hR, mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]
    linarith
  rw [Fintype.sum_prod_type]
  simp only [wθ, Pw, wc, Fintype.sum_prod_type (f := fun c : (Pb → Rho) × Msg × Rw => _)]
  rw [four]
  calc _ ≤ ∑ s, ∑ mr, ws s * wm mr * (2 * (qs + Td) / Fintype.card Rho) := sum_le_sum fun s _ => sum_le_sum fun mr _ =>
        mul_le_mul_of_nonneg_left (h1 s mr) (mul_nonneg (hs0 s) (hm0 mr))
    _ = _ := by simp only [← sum_mul, ← mul_sum, hm1, mul_one, hs1, one_mul]
end Scheme

end LowerBounds.Timelock.Kem
