import Moulin.Proof.Layer.Prim.Law
import MoulinMajority.Proof.Findings.AuditChance
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Proof.Programs.MakeTop
open Moulin Moulin.Engine
noncomputable section
namespace MoulinMajority.Find
open Classical Finset Shared.Games Moulin.Proof Common
open scoped ENNReal
variable {G : Setup}

def RowEvent (t : Task G) (r : Broadcast G) (e : Party G → ℕ → Pair) : Prop := ∃ g < 40, ¬ RowOk t (rowSum t r e g)

def rowDraw (t : Task G) : PMF (Broadcast G) :=
  (given (unif (Finset (Fin 64))) fun u => #u = t.audits ∧ ∀ c ∈ u, c.val < t.candidates).bind fun u =>
    (unif (Fin 40 → Fin 90112 → Bool)).bind fun g =>
      PMF.pure { audited := u.image (·.val), rows := fun i n => g (.ofNat 40 i) (.ofNat 90112 n) }

def completion (t : Task G) (D : Finset (Party G)) (e : Party G → ℕ → Pair) : ℝ≥0∞ :=
  mean (unif (Party G → Fin 64 → Both Fp)) fun e' => mean (rowDraw t) fun r =>
    if RowEvent t r (fun i c => if i ∈ D then e i c else centred (e' i (.ofNat 64 c))) then 1 else 0

def potential (t : Task G) (D : Finset (Party G)) (e : Party G → ℕ → Pair) : ℝ≥0∞ :=
  .ofReal Chain.dithered ^ (64 * #(t.rounders \ D)) * completion t D e

theorem mean_unif_update {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] (i : ι) (φ : (ι → β) → ℝ≥0∞) :
    mean (unif β) (fun b => mean (unif (ι → β)) fun x => φ (Function.update x i b)) = mean (unif (ι → β)) φ :=
  Shared.Gauss.Tool.Hyb.avg_update i φ

theorem rowDraw_audited (t : Task G) : ∀ r ∈ (rowDraw t).support, ∀ c ∈ r.audited, c < 64 := by
  intro r hr c hc
  unfold rowDraw at hr
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨u, -, g, -, rfl⟩ := hr
  simp only [Finset.mem_image] at hc
  obtain ⟨v, -, rfl⟩ := hc
  exact v.isLt

theorem getD_sort_lt (s : Finset ℕ) (hs : ∀ c ∈ s, c < 64) (k : ℕ) : (s.sort (· ≤ ·)).getD k 0 < 64 := by
  rw [List.getD_eq_getElem?_getD]
  rcases h : (s.sort (· ≤ ·))[k]? with _ | c
  · simp
  · exact hs c ((Finset.mem_sort _).1 (List.mem_of_getElem? h))

theorem rowEvent_congr (t : Task G) {r : Broadcast G} (hr : ∀ c ∈ r.audited, c < 64) {e₁ e₂ : Party G → ℕ → Pair}
    (h : ∀ j ∈ t.rounders, ∀ c < 64, e₁ j c = e₂ j c) : RowEvent t r e₁ ↔ RowEvent t r e₂ := by
  have hs : ∀ g, rowSum t r e₁ g = rowSum t r e₂ g := by
    intro g
    unfold rowSum
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun j hj => ?_
    rw [h j hj _ (getD_sort_lt _ hr _)]
  simp only [RowEvent, hs]

theorem audits_le32 (t : Task G) (hK : t.attempts ≤ 32) : t.audits ≤ 32 := by unfold Task.audits; split_ifs <;> omega
theorem draw_some (t : Task G) (hK : t.attempts ≤ 32) :
    ∃ x ∈ (unif (Finset (Fin 64))).support, #x = t.audits ∧ ∀ c ∈ x, c.val < t.candidates := by
  have := audits_le32 t hK
  refine ⟨Finset.Iio ⟨t.audits, by omega⟩, by simp, by simp, fun c hc => ?_⟩
  have h1 := Finset.mem_Iio.1 hc
  have h2 : c.val < t.audits := h1
  unfold Task.candidates; omega

theorem rowDraw_facts (t : Task G) (hK : t.attempts ≤ 32) :
    ∀ r ∈ (rowDraw t).support, #r.audited = t.audits ∧ ∀ c ∈ r.audited, c < 64 := by
  intro r hr
  refine ⟨?_, rowDraw_audited t r hr⟩
  unfold rowDraw at hr
  simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
  obtain ⟨u, hu, g, -, rfl⟩ := hr
  have := mem_support_given (draw_some t hK) hu
  rw [Finset.card_image_of_injective _ Fin.val_injective]
  exact this.1

theorem unif_inst {α : Type} (i₁ i₂ : Fintype α) (n₁ n₂ : Nonempty α) : @unif α i₁ n₁ = @unif α i₂ n₂ := by
  cases Subsingleton.elim i₁ i₂
  rfl

def placesOf : (Party G → Fin 64 → Both Fp) ≃ (Party G × Fin 64 × Fin 2816 → Fp) where
  toFun e' p := flatEquiv (e' p.1 p.2.1) p.2.2
  invFun y j c := flatEquiv.symm fun k => y (j, c, k)
  left_inv e' := by funext j c; simp
  right_inv y := by funext p; simp

theorem row_tail (t : Task G) (r : Broadcast G) (hcard : #r.audited = t.audits) (hlt : ∀ c ∈ r.audited, c < 64) (g : ℕ) :
    mean (unif (Party G → Fin 64 → Both Fp)) (fun e' =>
      if ¬ RowOk t (rowSum t r (fun j c => centred (e' j (.ofNat 64 c))) g) then 1 else 0) ≤
      .ofReal (2 * Real.exp (-(2 * 8027 / 500))) := by
  set L := r.audited.sort (· ≤ ·) with hL
  have hLlen : L.length = t.audits := by rw [hL, Finset.length_sort, hcard]
  let cand (n : ℕ) : ℕ := L.getD (n / 2816) 0
  let A := (range (2816 * t.audits)).filter fun n => r.rows g n
  let f : ℕ × Party G → Party G × Fin 64 × Fin 2816 := fun p =>
    (p.2, .ofNat 64 (cand p.1), ⟨p.1 % 2816, Nat.mod_lt _ (by norm_num)⟩)
  let S := (A ×ˢ t.rounders).image f
  have hcand : ∀ n (hn : n ∈ A), cand n = L[n / 2816]'(by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hn).1; rw [hLlen]; omega) := by
    intro n hn
    simp only [cand, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem]
    rfl
  have hinj : Set.InjOn f (A ×ˢ t.rounders : Finset _) := by
    rintro ⟨n₁, i₁⟩ h₁ ⟨n₂, i₂⟩ h₂ he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at h₁ h₂
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨rfl, hc, hm⟩ := he
    have lt₁ := getD_sort_lt _ hlt (n₁ / 2816)
    have lt₂ := getD_sort_lt _ hlt (n₂ / 2816)
    have hc' : cand n₁ = cand n₂ := by
      have := congrArg Fin.val hc
      simp only [Fin.val_ofNat] at this
      rwa [Nat.mod_eq_of_lt lt₁, Nat.mod_eq_of_lt lt₂] at this
    rw [hcand n₁ h₁.1, hcand n₂ h₂.1] at hc'
    have hd := (List.Nodup.getElem_inj_iff (Finset.sort_nodup _ _)).1 hc'
    have : n₁ = n₂ := by
      rw [← Nat.div_add_mod n₁ 2816, ← Nat.div_add_mod n₂ 2816, hd, hm]
    rw [this]
  have hsum : ∀ y : Party G × Fin 64 × Fin 2816 → Fp,
      rowSum t r (fun j c => centred (placesOf.symm y j (.ofNat 64 c))) g = ∑ p ∈ S, (y p).valMinAbs := by
    intro y
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.sum_product]
    unfold rowSum
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => ?_
    have e1 := flat_centred (placesOf.symm y i (.ofNat 64 (cand n))) ⟨n % 2816, Nat.mod_lt _ (by norm_num)⟩
    have e2 : flatEquiv (placesOf.symm y i (.ofNat 64 (cand n))) ⟨n % 2816, Nat.mod_lt _ (by norm_num)⟩ = y (f (n, i)) := by
      simp [placesOf, f]
    rw [e2] at e1
    exact e1
  have hS : #S ≤ 2816 * t.audits * #t.rounders := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp))
  have key := rowTail_sub S (2816 * t.audits * #t.rounders) hS
  rw [mean_unif_equiv placesOf]
  convert key using 2
  · exact unif_inst _ _ _ _
  funext y
  rw [hsum y]
  unfold RowOk
  push_cast
  simp only [not_le]

theorem completion_empty (t : Task G) (hK : t.attempts ≤ 32) (e : Party G → ℕ → Pair) :
    completion t ∅ e ≤ .ofReal (80 * Real.exp (-(2 * 8027 / 500))) := by
  unfold completion
  simp only [Finset.notMem_empty, if_false]
  rw [mean_comm]
  calc _ ≤ mean (rowDraw t) (fun _ => .ofReal (80 * Real.exp (-(2 * 8027 / 500)))) := mean_mono _ fun r hr => ?_
    _ = _ := mean_const _ _
  obtain ⟨hcard, hlt⟩ := rowDraw_facts t hK r hr
  have hsum : ∀ e' : Party G → Fin 64 → Both Fp, (if RowEvent t r (fun j c => centred (e' j (.ofNat 64 c))) then (1 : ℝ≥0∞) else 0) ≤
      ∑ g : Fin 40, if ¬ RowOk t (rowSum t r (fun j c => centred (e' j (.ofNat 64 c))) g) then 1 else 0 := by
    intro e'
    split_ifs with h
    · obtain ⟨g, hg, hn⟩ := h
      exact (Finset.single_le_sum (f := fun g : Fin 40 => if ¬ RowOk t (rowSum t r (fun j c => centred (e' j (.ofNat 64 c))) g)
        then (1 : ℝ≥0∞) else 0) (fun _ _ => zero_le) (Finset.mem_univ ⟨g, hg⟩)).trans_eq' (by dsimp only; rw [if_pos hn])
    · exact zero_le
  calc _ ≤ mean (unif (Party G → Fin 64 → Both Fp)) (fun e' => ∑ g : Fin 40,
          if ¬ RowOk t (rowSum t r (fun j c => centred (e' j (.ofNat 64 c))) g) then 1 else 0) := mean_mono _ fun e' _ => hsum e'
    _ = ∑ g : Fin 40, mean (unif (Party G → Fin 64 → Both Fp)) (fun e' =>
          if ¬ RowOk t (rowSum t r (fun j c => centred (e' j (.ofNat 64 c))) g) then 1 else 0) := mean_fin_sum _ _
    _ ≤ ∑ _g : Fin 40, .ofReal (2 * Real.exp (-(2 * 8027 / 500))) :=
        Finset.sum_le_sum fun g _ => row_tail t r hcard hlt g
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          show (80 : ℝ) * Real.exp (-(2 * 8027 / 500)) = 40 * (2 * Real.exp (-(2 * 8027 / 500))) by ring,
          ENNReal.ofReal_mul (by norm_num)]
        norm_num

theorem potential_draw (law : ResidueLaw) (t : Task G) (thin : Thin t.roundingRow) (D : Finset (Party G)) (e : Party G → ℕ → Pair) {i : Party G}
    (hi : i ∈ t.rounders \ D) (x : ℕ → Both Fp) :
    mean (each 64 fun _ => dither t.roundingRow) (fun d => potential t (insert i D)
      (Function.update e i fun c => residue t.row (x c) (nth d c))) ≤ potential t D e := by
  have hiD : i ∉ D := (Finset.mem_sdiff.1 hi).2
  have hk : #(t.rounders \ D) = #(t.rounders \ insert i D) + 1 := by
    rw [Finset.sdiff_insert, Finset.card_erase_of_mem hi]
    have : 0 < #(t.rounders \ D) := Finset.card_pos.2 ⟨i, hi⟩
    omega
  let H (e' : Party G → Fin 64 → Both Fp) (v : Fin 64 → Pair) : Party G → ℕ → Pair := fun j c =>
    if j = i then (if h : c < 64 then v ⟨c, h⟩ else residue t.row (x c) 0) else if j ∈ D then e j c else centred (e' j (.ofNat 64 c))
  have hH : ∀ e' d, (fun j c => if j ∈ insert i D then Function.update e i (fun c => residue t.row (x c) (nth d c)) j c
      else centred (e' j (.ofNat 64 c))) = H e' (fun k => residue t.row (x k) (d k)) := by
    intro e' d
    funext j c
    by_cases hj : j = i
    · subst hj
      simp only [H, Finset.mem_insert_self, if_true, Function.update_self]
      by_cases hc : c < 64
      · simp [hc, nth]
      · simp [hc, nth]
    · simp [H, hj, Finset.mem_insert]
  unfold potential
  rw [hk, show 64 * (#(t.rounders \ insert i D) + 1) = 64 * #(t.rounders \ insert i D) + 64 by ring, pow_add, mean_mul,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le
  unfold completion
  simp only [hH]
  have step1 : (mean (each 64 fun _ => dither t.roundingRow) fun d => mean (unif (Party G → Fin 64 → Both Fp)) fun e' =>
      mean (rowDraw t) fun r => if RowEvent t r (H e' fun k => residue t.row (x k) (d k)) then 1 else 0) =
      mean (unif (Party G → Fin 64 → Both Fp)) fun e' => mean (rowDraw t) fun r =>
        mean (each 64 fun _ => dither t.roundingRow) fun d => if RowEvent t r (H e' fun k => residue t.row (x k) (d k)) then 1 else 0 := by
    rw [mean_comm]
    exact mean_congr _ fun e' _ => mean_comm _ _ _
  rw [step1]
  calc _ ≤ mean (unif (Party G → Fin 64 → Both Fp)) fun e' => mean (rowDraw t) fun r =>
          .ofReal Chain.dithered ^ 64 * mean (each 64 fun _ => unif (Both Fp)) fun u =>
            if RowEvent t r (H e' fun k => centred (u k)) then 1 else 0 :=
        mean_mono _ fun e' _ => mean_mono _ fun r _ =>
          law t.roundingRow thin 64 (fun k => x k) fun v => if RowEvent t r (H e' v) then 1 else 0
    _ = .ofReal Chain.dithered ^ 64 * mean (unif (Party G → Fin 64 → Both Fp)) fun e' => mean (rowDraw t) fun r =>
          mean (each 64 fun _ => unif (Both Fp)) fun u => if RowEvent t r (H e' fun k => centred (u k)) then 1 else 0 := by
        simp only [mean_mul]
    _ = _ := by
        congr 1
        let φ : (Party G → Fin 64 → Both Fp) → ℝ≥0∞ := fun e' => mean (rowDraw t) fun r =>
          if RowEvent t r (fun j c => if j ∈ D then e j c else centred (e' j (.ofNat 64 c))) then 1 else 0
        rw [each_unif]
        calc _ = mean (unif (Fin 64 → Both Fp)) fun u => mean (unif (Party G → Fin 64 → Both Fp)) fun e' =>
              mean (rowDraw t) fun r => if RowEvent t r (H e' fun k => centred (u k)) then 1 else 0 := by
              exact (mean_congr _ fun e' _ => mean_comm _ _ _).trans (mean_comm _ _ _)
          _ = mean (unif (Fin 64 → Both Fp)) fun u => mean (unif (Party G → Fin 64 → Both Fp)) fun e' =>
              φ (Function.update e' i u) := by
              refine mean_congr _ fun u _ => mean_congr _ fun e' _ => mean_congr _ fun r hr => ?_
              refine if_congr (rowEvent_congr t (rowDraw_audited t r hr) fun j _ c hc => ?_) rfl rfl
              by_cases hj : j = i
              · subst hj
                simp only [H, if_true, dif_pos hc, if_neg hiD, Function.update_self]
                congr 2
                ext
                simp [Nat.mod_eq_of_lt hc]
              · simp [H, hj]
          _ = mean (unif (Party G → Fin 64 → Both Fp)) φ := mean_unif_update i φ

theorem potential_full (t : Task G) (D : Finset (Party G)) (hD : t.rounders ⊆ D) (e : Party G → ℕ → Pair) :
    potential t D e = mean (rowDraw t) fun r => if RowEvent t r e then 1 else 0 := by
  have h0 : #(t.rounders \ D) = 0 := by rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact hD
  have hev : ∀ (e' : Party G → Fin 64 → Both Fp) r, RowEvent t r (fun i c => if i ∈ D then e i c else centred (e' i (.ofNat 64 c))) ↔
      RowEvent t r e := by
    intro e' r
    have hs : ∀ g, rowSum t r (fun i c => if i ∈ D then e i c else centred (e' i (.ofNat 64 c))) g = rowSum t r e g := by
      intro g
      unfold rowSum
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i hi => ?_
      dsimp only
      rw [if_pos (hD hi)]
    simp only [RowEvent, hs]
  unfold potential completion
  rw [h0, mul_zero, pow_zero, one_mul]
  simp only [hev]
  exact Base.mean_const _ _

end MoulinMajority.Find
