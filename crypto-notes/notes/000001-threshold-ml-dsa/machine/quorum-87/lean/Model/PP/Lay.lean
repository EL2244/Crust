import Model.PP.FactsPass
set_option linter.unusedSectionVars false
namespace E2E.PP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open E2E.PE (mem_hon mem_cor nodup_of_sorted)

theorem sorted_len : ∀ (l : List Id) (b : Nat), l.Pairwise (· < ·) → (∀ i ∈ l, b ≤ i.val ∧ i.val < 128) → l.length ≤ 128 - b
  | [], _, _, _ => Nat.zero_le _
  | a :: l, b, hp, hb => by
    have p := List.pairwise_cons.1 hp
    have := sorted_len l (a.val + 1) p.2 fun i hi => ⟨p.1 i hi, (hb i (List.mem_cons_of_mem _ hi)).2⟩
    have := hb a List.mem_cons_self
    simp only [List.length_cons]; omega

theorem sep_old {G : List Id} (hG : G.Nodup) (h0 : ∀ i ∈ G, i.val < 128) {κ : Nat} (hκ : κ ≤ 64) : Sep ptP slP G κ := by
  have hP : Fields.P = 16291530649 := rfl
  refine ⟨placePt_distinct (by decide) hG (Or.inl h0), fun a ha b hb e => ?_, fun i hi g hg e => ?_⟩
  · have := nat_inj (p := Fields.P) (a := Index.sl a) (b := Index.sl b) (by unfold Index.sl; split <;> omega)
      (by unfold Index.sl; split <;> omega) e
    unfold Index.sl at this; split at this <;> split at this <;> omega
  · have := h0 i hi
    have := nat_inj (p := Fields.P) (a := i.val % 128 + 1) (b := Index.sl g) (by omega) (by unfold Index.sl; split <;> omega) e
    unfold Index.sl at this; split at this <;> omega
theorem slP_zero : slP 0 = 0 := rfl

theorem openSet_ok {G : List Id} (hG : G.Nodup) {dg : Nat} (h : dg + 2 ≤ G.length) (x : Nat) : Open G (openSet G dg x) dg := by
  have lt : ∀ j ∈ run G.length x (G.length - dg - 1), j < G.length := fun j hj => ((mem_run x (by omega)).1 hj).1
  have g : ∀ j (hj : j < G.length), G.getD j 0 = G[j] := fun j hj => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have len : (openSet G dg x).length = G.length - dg - 1 := by simp only [openSet, List.length_map, run_length]
  refine ⟨hG, nodup_map_of_injOn _ (run_nodup x (by omega)) fun a ha b hb e => ?_, fun y hy => ?_,
    fun e => by rw [e] at len; simp at len; omega, by omega⟩
  · rw [g a (lt a ha), g b (lt b hb)] at e
    exact (List.getElem_inj hG).1 e
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    rw [g j (lt j hj)]; exact List.getElem_mem _

theorem live_ok (R : Par) (cs : List Common) : R.task.Live (R.live cs) ∧ ∀ a, a < R.task.K → R.live cs a ∉ (R.pDraw cs).1 := by
  have nd : ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1)).Nodup := List.nodup_range.filter _
  have len : R.task.K ≤ ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1)).length := by
    have key : ∀ aud : List Nat, aud.Nodup → aud ⊆ List.range R.task.Kc → aud.length ≤ R.task.Ka →
        R.task.K ≤ ((List.range R.task.Kc).filter (· ∉ aud)).length := fun aud h1 h2 h3 => by
      have := length_filter_not_mem List.nodup_range h1 h2
      rw [List.length_range] at this; unfold Task.Kc at this ⊢; omega
    unfold Par.pDraw
    split
    · split
      · rename_i hd
        exact key _ (hd.1.imp fun h => Nat.ne_of_lt h) (fun c hc => List.mem_range.2 (hd.2.2.1 c hc)) (Nat.le_of_eq hd.2.1)
      · exact key _ List.nodup_nil (fun _ h => by cases h) (Nat.zero_le _)
    · exact key _ List.nodup_nil (fun _ h => by cases h) (Nat.zero_le _)
  have g : ∀ a (ha : a < R.task.K), R.live cs a = ((List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1))[a]'(by omega) := fun a ha => by
    unfold Par.live; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have m : ∀ a, a < R.task.K → R.live cs a ∈ (List.range R.task.Kc).filter (· ∉ (R.pDraw cs).1) := fun a ha => by
    rw [g a ha]; exact List.getElem_mem _
  refine ⟨⟨fun a ha => List.mem_range.1 (List.mem_filter.1 (m a ha)).1, fun a b ha hb e => ?_⟩,
    fun a ha => by simpa using (List.mem_filter.1 (m a ha)).2⟩
  rw [g a ha, g b hb] at e
  exact (List.getElem_inj nd).1 e

noncomputable def layG (R : Par) (cs : List Common) : Layout FP EP Id R.task :=
  { R.lay cs with CS := R.places.take R.f, CW := R.S.take R.f, ς := 1, γ2 := 0 }

theorem usp_eq (R : Par) (cs : List Common) : (R.lay cs).usp = Less.uspReal R.task om := rfl

section
variable {R : Par} (h : R.Ok) (k : R.pk)
include h k

theorem task_eq : R.task.m = R.places.length ∧ R.task.f = R.f ∧ R.task.κ = R.kap ∧ R.task.k = R.K / 4 ∧ R.task.w = R.S.length := by
  have := h.K_ok k.1
  have p := h.P_ok k
  unfold Par.task
  rw [dif_pos ⟨h.f_pos, p.1, p.2.1, h.S_len, by omega⟩]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem K_eq : R.task.K = R.K ∧ R.task.k ≤ 8 ∧ R.K % 4 = 0 := by
  have := h.K_ok k.1
  have e := (task_eq h k).2.2.2.1
  unfold Task.K; omega
theorem pl_nodup : R.places.Nodup := nodup_of_sorted (h.P_ok k).2.2.1
theorem pl_old : ∀ i ∈ R.places, i.val < 128 := fun i hi =>
  (List.mem_append.1 hi).elim (h.S_old i) ((h.P_ok k).2.2.2 i)
theorem m_le : R.task.m ≤ 128 := by
  rw [(task_eq h k).1]; exact sorted_len _ 0 (h.P_ok k).2.2.1 fun i hi => ⟨Nat.zero_le _, pl_old h k i hi⟩
theorem fb_eq : R.task.fb = R.f + R.kap - 1 ∧ R.task.wd = R.places.length - R.f ∧ 1 ≤ R.kap ∧ R.kap ≤ 63 ∧
    2 * R.task.fb + 1 ≤ R.places.length := by
  have e := task_eq h k
  have z := R.task.sizes (m_le h k)
  have p := h.P_ok k
  unfold Task.fb Task.wd; omega
omit h k in
theorem take_w : R.places.take R.S.length = R.S := List.take_left' rfl
theorem D_eq : R.D = R.S.take (2 * R.f + 1) := by unfold Par.D; rw [if_neg (by rw [k.1]; decide)]
omit h k in
theorem cOld_facts : R.cOld.Nodup ∧ ∀ i ∈ R.cOld, i.val < 128 ∧ R.C i = true :=
  ⟨((List.nodup_finRange 256).filter _).filter _, fun i hi =>
    ⟨by simpa using (List.mem_filter.1 (mem_cor.1 hi).1).2, (mem_cor.1 hi).2⟩⟩
theorem mem_cOld' {i : Id} (hi : i ∈ R.places) (hc : R.C i = true) : i ∈ R.cOld :=
  mem_cor.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, by simpa using pl_old h k i hi⟩, hc⟩
theorem hon_len' {l : List Id} (hl : l.Nodup) (hs : l ⊆ R.places) : l.length ≤ (R.hon l).length + R.f := by
  have a := List.length_eq_countP_add_countP (l := l) R.C
  have b : (R.cor l).length ≤ R.cOld.length := List.Nodup.length_le_of_subset (hl.filter _) fun i hi =>
    mem_cOld' h k (hs (mem_cor.1 hi).1) (mem_cor.1 hi).2
  have c := h.S_cor
  simp only [Par.hon, Par.cor, ← List.countP_eq_length_filter] at b ⊢
  have : l.countP (fun a => !R.C a) = l.countP fun a => decide (¬ R.C a = true) := by congr; funext a; simp
  omega
theorem hon_sizes : R.task.wd ≤ (R.hon R.places).length ∧ R.task.fb + 1 ≤ (R.hon R.places).length ∧
    R.f + 1 ≤ (R.hon R.S).length ∧ R.f + 1 ≤ (R.hon R.D).length := by
  have a := hon_len' h k (pl_nodup h k) fun _ x => x
  have b := hon_len' h k (PE.S_nodup h) S_sub
  have c := hon_len' h k (PE.D_nodup h) fun _ x => S_sub (PE.D_sub h x)
  have d := PE.D_len h
  have e := fb_eq h k
  have := h.S_len
  omega
theorem sepP : Sep ptP slP R.places R.kap := sep_old (pl_nodup h k) (pl_old h k) (by have := fb_eq h k; omega)
theorem sepC : Sep ptP slP R.cOld R.kap := sep_old cOld_facts.1 (fun i hi => (cOld_facts.2 i hi).1) (by have := fb_eq h k; omega)
theorem distQ : Distinct ptQ R.places := placePt_distinct (by decide) (pl_nodup h k) (Or.inl (pl_old h k))
theorem openS (x : Nat) : Open R.places (openSet R.places R.task.fb x) R.task.fb :=
  openSet_ok (pl_nodup h k) (by have := fb_eq h k; have := h.f_pos; omega) x
theorem openW (x : Nat) : Open R.S (openSet R.S R.f x) R.f := openSet_ok (PE.S_nodup h) (by have := h.S_len; have := h.f_pos; omega) x

theorem bounds : R.task.n0 ≤ 2 ^ 22 ∧ R.task.n1 ≤ 2 ^ 22 ∧ R.task.n2 ≤ 2 ^ 22 ∧ nD R.task ≤ 2 ^ 22 ∧ R.task.Kc ≤ 40 ∧
    R.task.K ≤ 32 ∧ R.task.M1 + R.task.M2 ≤ 7601 := by
  have z := R.task.sizes (m_le h k)
  have l := R.task.largest_counts (m_le h k)
  have m := R.task.M2_le (m_le h k)
  have z0 := R.task.n0_le (m_le h k)
  have m1 := R.task.M1_eq
  have w := R.task.wd_pos
  have e0 := n0_eq R.task
  have e1 := st12 R.task
  have a : R.task.nmx ≤ R.task.wd * R.task.nmx := Nat.le_mul_of_pos_left _ w
  have b : R.task.nun ≤ R.task.wd * R.task.κ * R.task.nun := Nat.le_mul_of_pos_left _ (Nat.mul_pos w R.task.κ_pos)
  have c : R.task.nzr ≤ R.task.st 12 := cdiv_le_of_le_mul w (Nat.le_mul_of_pos_left _ w)
  have d : R.task.wd * R.task.κ * R.task.nun ≤ R.task.n1 := by unfold Task.n1; omega
  unfold Task.combS Task.combW at l
  have : R.task.n2 = 3840 * R.task.Kc + 64 := rfl
  unfold nD; omega

theorem M_facts : R.task.M1 = 972 ∧ R.task.M2 ≤ 6629 ∧ 1 ≤ R.task.M1 ∧ 1 ≤ R.task.M2 := by
  have := R.task.M2_le (m_le h k); have := R.task.M1_eq; omega

theorem layG_ok (cs : List Common) : (layG R cs).Ok R.places ∧ (layG R cs).P.Fit1 ∧ (layG R cs).P.Fit2 := by
  have hP : Fields.P = 16291530649 := rfl
  have e := task_eq h k
  have fb := fb_eq h k
  have b := bounds h k
  have M := M_facts h k
  have lv := (live_ok R cs).1
  have tk : ∀ {G : List Id}, G.Nodup → G ⊆ R.places → R.f ≤ G.length → (G.take R.f).Nodup ∧
      Sep ptP slP (G.take R.f) R.task.κ ∧ (G.take R.f).length = R.task.f := fun hG hs hl =>
    have n := hG.sublist (List.take_sublist R.f _)
    ⟨n, e.2.2.1 ▸ (sepP h k).mono n (fun _ x => hs (List.take_subset _ _ x)) (Nat.le_refl _), by rw [List.length_take]; omega⟩
  have c1 := tk (pl_nodup h k) (fun _ x => x) (by omega)
  have c2 := tk (PE.S_nodup h) S_sub (by have := h.S_len; omega)
  refine ⟨⟨e.2.2.1 ▸ sepP h k, e.1.symm, fun a => ?_, rfl, ?_, lv, fun v i => ?_, Real.rm_range, fun i => Real.at_ok rfl _ _,
      Real.at_ok rfl 5, Real.at_ok rfl 6, Real.at_ok rfl 11, fun t => (Less.uspReal_ok R.task om t).2, fun _ => IsPoly.zero _,
      fun _ => IsPoly.zero _, spec_fields.1.1, ⟨Example.trueFold_ok M.2.2.2 (by omega), rfl, rfl⟩,
      ⟨c1.1, c1.2.1, c1.2.2, fun j a b => absurd a b⟩, ⟨c2.1, c2.2.1, c2.2.2, fun j a b => absurd (List.take_subset _ _ a) b⟩,
      fun x => Field.zero_ne_one x.symm, fun j h1 h2 x => ?_⟩,
    Real.lengths rfl rfl rfl rfl fun t => (Less.uspReal_ok R.task om t).1⟩
  · cases a with
    | inl x => exact openS h k _
    | inr x =>
      show Open (R.places.take R.task.w) (openSet R.S R.f x) R.task.f
      rw [e.2.2.2.2, take_w, e.2.1]; exact openW h k _
  · have : (2 : FP) ^ 8 ≠ 0 := by decide +kernel
    have := Field.mul_inv_cancel this
    show ((2 : FP) ^ 8)⁻¹ * 2 ^ 8 = 1
    grind
  · constructor
    · intro e
      exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some e), show R.live cs i = v by simpa using List.find?_some e⟩
    · rintro ⟨hi, rfl⟩
      show (List.range R.task.K).find? (fun x => decide (R.live cs x = R.live cs i)) = some i
      cases e : (List.range R.task.K).find? fun x => decide (R.live cs x = R.live cs i) with
      | none => exact absurd (List.find?_eq_none.1 e i (List.mem_range.2 hi)) (by simp)
      | some j => rw [lv.inj j i (List.mem_range.1 (List.mem_of_find?_eq_some e)) hi (by simpa using List.find?_some e)]
  · have h2' : j ≤ R.task.M2 := h2
    exact nat_ne_zero (p := Fields.P) (a := j) (by omega) (by omega) (XP.hom.inj (x.symm.trans XP.hom.zero.symm))

theorem X_ok (cs : List Common) : (R.lay cs).X.Ok := Layout.X_ok (L := layG R cs) (layG_ok h k cs).1
theorem P_ok (cs : List Common) : (R.lay cs).P.Ok (R.lay cs).Φ :=
  Layout.P_ok (L := layG R cs) (layG_ok h k cs).1 (layG_ok h k cs).2.1 (layG_ok h k cs).2.2
theorem Φ_eq (cs : List Common) : (R.lay cs).Φ.M1 = R.task.M1 ∧ (R.lay cs).Φ.M2 = R.task.M2 := (layG_ok h k cs).1.fold.2
theorem ellS_cor (g : Nat) {c : Id} (hc : c ∈ R.cOld) : ellS R g (ptP c) = 0 :=
  pk_party (sepC h k) cOld_facts.1 (fun _ x => x) (Nat.le_refl _) _ _ hc
theorem ellS_slot (g : Nat) {g' : Nat} (hg : g' < R.kap) : ellS R g (slP g') = if g' = g then 1 else 0 :=
  pk_slot (sepC h k) cOld_facts.1 (fun _ x => x) (Nat.le_refl _) _ _ hg
end

end E2E.PP
