import Aggregate.Inner.Proof.Verifier.Sum
open Compressed

open Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Inner.Trees

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Sum

variable {E : Type} [Field E]

theorem prod_pow_add (a b : ℕ) (F : ℕ → E) :
    ∏ x ∈ range (2 ^ (a + b)), F x = ∏ h ∈ range (2 ^ b), ∏ l ∈ range (2 ^ a), F (2 ^ a * h + l) :=
  sum_pow_add (V := Additive E) a b fun x => Additive.ofMul (F x)

theorem foldr_up (T : ℕ → ℕ → E) (i : ℕ) : ∀ (as : List ℕ) (p : ℕ),
    as.foldr up T i p = ∏ j ∈ range (2 ^ as.sum), T i (2 ^ as.sum * p + j)
  | [], p => by simp
  | a :: as, p => by
    rw [List.foldr_cons, up, List.sum_cons, add_comm a, prod_pow_add]
    refine prod_congr rfl fun h _ => ?_
    rw [foldr_up T i as]
    refine prod_congr rfl fun l _ => ?_
    congr 1
    rw [pow_add]; ring

theorem layers_sum (h : ℕ) : (layers h).sum = h := by
  simp only [layers, List.sum_append, List.sum_replicate, smul_eq_mul]; omega

theorem layers_mem {h a : ℕ} (ha : a ∈ layers h) : a = 1 ∨ a = 2 := by
  simp only [layers, List.mem_append, List.mem_replicate] at ha; omega

theorem top_eq (h : ℕ) (T : ℕ → ℕ → E) (i p : ℕ) :
    top h T i p = ∏ j ∈ range (2 ^ h), T i (2 ^ h * p + j) := by
  rw [top, foldr_up, layers_sum]

theorem top_add_two (h : ℕ) (T : ℕ → ℕ → E) : top (h + 2) T = top h (up 2 T) := by
  unfold top layers
  rw [Nat.add_mod_right, show (h + 2) / 2 = h / 2 + 1 by omega, List.replicate_succ',
    ← List.append_assoc, List.foldr_append]
  rfl

def child (a : ℕ) (T : ℕ → ℕ → E) (j : ℕ) : ℕ → ℕ → E := fun i p => T i (2 ^ a * p + j)

def layerQ (nr np a : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) : E :=
  ∏ j ∈ range (2 ^ a), ext2 nr np (child a T j) pt

theorem layerQ_mdeg (nr np a : ℕ) (T : ℕ → ℕ → E) : MDeg (2 ^ a) (layerQ nr np a T) := by
  have := MDeg.prod (range (2 ^ a)) (Q := fun j => ext2 nr np (child a T j))
    fun j _ => mdeg_of_aff (aff_ext2 nr np _)
  rwa [card_range] at this

theorem layerQ_reads (nr np a : ℕ) (T : ℕ → ℕ → E) : Reads (nr + np) (layerQ nr np a T) :=
  fun p p' h => prod_congr rfl fun _ _ => reads_of_aff (aff_ext2 nr np _) p p' h

theorem layerCoords_perm {nr : ℕ} (h3 : 3 ≤ nr) (np : ℕ) :
    (layerCoords nr np).Perm (List.range (nr + np)) := by
  refine ((List.subperm_of_subset List.nodup_range fun k hk => ?_).perm_of_length_le ?_).symm
  · simp only [List.mem_range] at hk
    simp only [layerCoords, List.mem_append, List.mem_map, List.mem_reverse, List.mem_range,
      List.mem_cons, List.not_mem_nil]
    by_cases h1 : k < 3
    · right; omega
    · left
      by_cases h2 : k < nr
      · exact Or.inl ⟨k - 3, by omega, by omega⟩
      · exact Or.inr ⟨k - nr, by omega, by omega⟩
  · simp [layerCoords]; omega

theorem layerCoords_nodup {nr : ℕ} (h3 : 3 ≤ nr) (np : ℕ) : (layerCoords nr np).Nodup :=
  (layerCoords_perm h3 np).nodup_iff.2 List.nodup_range

theorem ext2_shiftIn (nr np a : ℕ) (T : ℕ → ℕ → E) (pt y : ℕ → E) :
    ext2 nr (np + a) T (shiftIn nr a pt y) =
      ∑ j ∈ range (2 ^ a), eqv a y j * ext2 nr np (child a T j) pt := by
  unfold ext2
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := sum_eqv_add a np (fun k => shiftIn nr a pt y (nr + k))
    fun p => eqv nr (shiftIn nr a pt y) i * T i p
  rw [add_comm np a]
  refine ((sum_congr rfl fun p _ => by ring).trans h).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun p _ => ?_
  rw [eqv_congr (n := nr) (p := shiftIn nr a pt y) (p' := pt) fun b hb => by simp [shiftIn, hb],
    eqv_congr (n := a) (p := fun k => shiftIn nr a pt y (nr + k)) (p' := y) fun b hb => by
      simp [shiftIn, hb],
    eqv_congr (n := np) (p := fun k => shiftIn nr a pt y (nr + (a + k)))
      (p' := fun k => pt (nr + k)) fun b _ => by
      simp only [shiftIn]
      rw [if_neg (by omega), if_neg (by omega), show nr + (a + b) - a = nr + b by omega]]
  unfold child
  ring

variable [CharP E 2]

theorem wSum_layer {nr : ℕ} (h3 : 3 ≤ nr) (np a : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) :
    wSum wtEq (layerQ nr np a T) (layerCoords nr np) pt = ext2 nr np (up a T) pt := by
  rw [wSum_eq (layerCoords_perm h3 np) (layerQ_reads nr np a T), (aff_ext2 nr np (up a T)).extends]
  refine sum_congr rfl fun y _ => ?_
  congr 1
  unfold layerQ
  rw [ext2_pick nr np id y (P := bitsOf y) fun _ _ => rfl]
  exact prod_congr rfl fun j _ => by rw [ext2_pick nr np id y (P := bitsOf y) fun _ _ => rfl]; rfl

theorem join_two (nr np : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) (y : E) :
    ext2 nr (np + 1) T (shiftIn nr 1 pt fun _ => y) = ext2 nr np (child 1 T 0) pt +
      y * (ext2 nr np (child 1 T 0) pt + ext2 nr np (child 1 T 1) pt) := by
  rw [ext2_shiftIn]
  simp [sum_range_succ, eqv]
  ring

theorem join_four (nr np : ℕ) (T : ℕ → ℕ → E) (pt y : ℕ → E) :
    ext2 nr (np + 2) T (shiftIn nr 2 pt y) =
      ∑ j : Fin 4, eqv 2 y j * ext2 nr np (child 2 T j) pt := by
  rw [ext2_shiftIn, Fin.sum_univ_eq_sum_range (fun j => eqv 2 y j * ext2 nr np (child 2 T j) pt) 4]
  rfl

theorem layerQ_two (nr np : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) : layerQ nr np 1 T pt =
    ext2 nr np (child 1 T 0) pt * ext2 nr np (child 1 T 1) pt := by
  simp [layerQ, prod_range_succ]

theorem layerQ_four (nr np : ℕ) (T : ℕ → ℕ → E) (pt : ℕ → E) : layerQ nr np 2 T pt =
    ext2 nr np (child 2 T 0) pt * ext2 nr np (child 2 T 1) pt * ext2 nr np (child 2 T 2) pt *
      ext2 nr np (child 2 T 3) pt := by
  simp [layerQ, prod_range_succ]

variable [Fintype E]

theorem div_card_le {a b κ : ℚ} (hab : a ≤ b) (h : b / Fintype.card E ≤ κ) :
    a / Fintype.card E ≤ κ :=
  (div_le_div_of_nonneg_right hab (by positivity)).trans h

theorem chance_join_four {v t : Fin 4 → E} (h : v ≠ t) :
    chance {y : Fin 2 → E | ∑ j : Fin 4, eqv 2 (point y) j * v j =
      ∑ j : Fin 4, eqv 2 (point y) j * t j} ≤ 2 / (Fintype.card E : ℚ) := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h
  have hf : AffOn (Set.Iio 2) fun p : ℕ → E => ∑ i : Fin 4, eqv 2 p i * (v i - t i) :=
    AffOn.sum _ fun i _ => (AffOn.eqv 2 i).mul_const _
  have hz := chance_zero hf ⟨bitsOf j, by
    rw [sum_eq_single j (fun i _ hi => by
      rw [eqv_bits (n := 2) j.2 i.2, if_neg fun e => hi (Fin.ext e.symm), zero_mul]) (by simp),
      eqv_bits (n := 2) j.2 j.2, if_pos rfl, one_mul]
    exact sub_ne_zero.2 hj⟩
  refine le_trans (chance_mono fun y hy => ?_) (by exact_mod_cast hz)
  have hy' : ∑ j : Fin 4, eqv 2 (pt0 y) j * v j = ∑ j : Fin 4, eqv 2 (pt0 y) j * t j := hy
  show ∑ i : Fin 4, eqv 2 (pt0 y) i * (v i - t i) = 0
  simp only [mul_sub, sum_sub_distrib, hy', sub_self]

theorem end2_sound {c t₀ t₁ : E} {κ : ℚ} (hκ : 1 / (Fintype.card E : ℚ) ≤ κ) (h : c ≠ t₀ * t₁) :
    Doomed (ENNReal.ofReal κ) (fun e => e.1 = t₀ + e.2 * (t₀ + t₁)) (layerEnd2 c) := by
  intro v
  have hd : ∀ a b : E, Deg 1 fun y => a + y * b := fun a b =>
    ((Deg.const 1 a).add (Deg.id.const_mul b)).congr fun t => by ring
  by_cases hc : v.1 * v.2 = c
  · refine doomed_draw_of {y | v.1 + y * (v.1 + v.2) = t₀ + y * (t₀ + t₁)}
      (le_trans ((hd _ _).chance_eq (hd _ _) fun e => h ?_) (by exact_mod_cast hκ))
      fun y hy => doomed_check.2 fun _ => hy
    have e0 : v.1 = t₀ := by simpa using e 0
    have e1 : v.2 = t₁ := by have := e 1; rw [e0] at this; simpa using this
    rw [← hc, e0, e1]
  · exact doomed_draw_of ∅ (by rw [chance_empty]; exact le_trans (by positivity) hκ)
      fun _ _ => doomed_check.2 fun e => absurd e hc

theorem end2_live {c t₀ t₁ : E} {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1) (h : c = t₀ * t₁) :
    ¬ Doomed (ENNReal.ofReal δ) (fun e => e.1 = t₀ + e.2 * (t₀ + t₁)) (layerEnd2 c) :=
  nd_send (t₀, t₁) (nd_draw Set.univ h0 (by rwa [chance_univ]) fun _ _ =>
    nd_check h.symm fun hn => hn rfl)

theorem end4_sound {c : E} {t : Fin 4 → E} {κ : ℚ} (hκ : 2 / (Fintype.card E : ℚ) ≤ κ)
    (h : c ≠ t 0 * t 1 * t 2 * t 3) :
    Doomed (ENNReal.ofReal κ) (fun e => e.1 = ∑ j : Fin 4, eqv 2 (point e.2) j * t j)
      (layerEnd4 c) := by
  intro v
  by_cases hc : v 0 * v 1 * v 2 * v 3 = c
  · exact doomed_draw_of _ ((chance_join_four (v := v) (t := t) fun e => h (by rw [← hc, e])).trans hκ)
      fun y hy => doomed_check.2 fun _ => hy
  · exact doomed_draw_of ∅ (by rw [chance_empty]; exact le_trans (by positivity) hκ)
      fun _ _ => doomed_check.2 fun e => absurd e hc

theorem end4_live {c : E} {t : Fin 4 → E} {δ : ℚ} (h0 : 0 ≤ δ) (h1 : δ < 1)
    (h : c = t 0 * t 1 * t 2 * t 3) :
    ¬ Doomed (ENNReal.ofReal δ) (fun e => e.1 = ∑ j : Fin 4, eqv 2 (point e.2) j * t j)
      (layerEnd4 c) :=
  nd_send t (nd_draw Set.univ h0 (by rwa [chance_univ]) fun _ _ => nd_check h.symm fun hn => hn rfl)

theorem rounds_sound {nr np a : ℕ} {κ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr) (ha : a = 1 ∨ a = 2)
    (hκ : 4 / (Fintype.card E : ℚ) ≤ κ) (st : E × (ℕ → E)) (h : st.1 ≠ ext2 nr np (up a T) st.2) :
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = layerQ nr np a T o.2)
      (overCoords (eqRound (2 ^ a)) (layerCoords nr np) st) :=
  over_sound (eq_sound _) (layerQ_mdeg nr np a T)
    (div_card_le (by rcases ha with rfl | rfl <;> norm_num) hκ) (layerCoords_nodup h3 np) st
    (by rwa [wSum_layer h3])

theorem rounds_live {nr np a : ℕ} {δ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr) (h0 : 0 ≤ δ) (h1 : δ < 1)
    (st : E × (ℕ → E)) (h : st.1 = ext2 nr np (up a T) st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = layerQ nr np a T o.2)
      (overCoords (eqRound (2 ^ a)) (layerCoords nr np) st) :=
  over_live' (eq_live _) (layerQ_mdeg nr np a T) h0 h1 (layerCoords_nodup h3 np) st
    (by rwa [wSum_layer h3])

theorem layer_sound {nr np a : ℕ} {κ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr) (ha : a = 1 ∨ a = 2)
    (hκ : 4 / (Fintype.card E : ℚ) ≤ κ) (st : E × (ℕ → E)) (h : st.1 ≠ ext2 nr np (up a T) st.2) :
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = ext2 nr (np + a) T o.2) (layer nr np a st) := by
  refine Doomed.bind (fun o ho => ?_) (rounds_sound h3 ha hκ st h)
  rcases ha with rfl | rfl
  · rw [if_pos rfl]
    exact (end2_sound (div_card_le (by norm_num) hκ) (by rwa [layerQ_two] at ho)).map
      fun e he => by rwa [← join_two]
  · rw [if_neg (by norm_num)]
    exact (end4_sound (t := fun j => ext2 nr np (child 2 T j) o.2) (div_card_le (by norm_num) hκ)
      (by rwa [layerQ_four] at ho)).map fun e he => by rwa [← join_four]

theorem layer_live {nr np a : ℕ} {δ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr) (ha : a = 1 ∨ a = 2)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (st : E × (ℕ → E)) (h : st.1 = ext2 nr np (up a T) st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = ext2 nr (np + a) T o.2) (layer nr np a st) := by
  refine nd_bind (fun o ho => ?_) (rounds_live h3 h0 h1 st h)
  rcases ha with rfl | rfl
  · rw [if_pos rfl]
    exact nd_bind (fun e he hn => doomed_ret.1 hn (by rwa [← join_two] at he))
      (end2_live h0 h1 (by rwa [layerQ_two] at ho))
  · rw [if_neg (by norm_num)]
    exact nd_bind (fun e he hn => doomed_ret.1 hn (by rwa [← join_four] at he))
      (end4_live (t := fun j => ext2 nr np (child 2 T j) o.2) h0 h1 (by rwa [layerQ_four] at ho))

theorem layersFrom_sound {nr : ℕ} {κ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr)
    (hκ : 4 / (Fintype.card E : ℚ) ≤ κ) : ∀ (as : List ℕ), (∀ a ∈ as, a = 1 ∨ a = 2) →
    ∀ (np : ℕ) (st : E × (ℕ → E)), st.1 ≠ ext2 nr np (as.foldr up T) st.2 →
    Doomed (ENNReal.ofReal κ) (fun o => o.1 = ext2 nr (np + as.sum) T o.2) (layersFrom nr as np st)
  | [], _, _, _, h => h
  | a :: as, ha, np, st, h => by
    rw [List.sum_cons, ← add_assoc]
    exact Doomed.bind (fun o ho => layersFrom_sound h3 hκ as
      (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (np + a) o ho)
      (layer_sound h3 (ha a List.mem_cons_self) hκ st h)

theorem layersFrom_live {nr : ℕ} {δ : ℚ} {T : ℕ → ℕ → E} (h3 : 3 ≤ nr) (h0 : 0 ≤ δ) (h1 : δ < 1) :
    ∀ (as : List ℕ), (∀ a ∈ as, a = 1 ∨ a = 2) →
    ∀ (np : ℕ) (st : E × (ℕ → E)), st.1 = ext2 nr np (as.foldr up T) st.2 →
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = ext2 nr (np + as.sum) T o.2) (layersFrom nr as np st)
  | [], _, _, _, h => fun hn => hn h
  | a :: as, ha, np, st, h => by
    rw [List.sum_cons, ← add_assoc]
    exact nd_bind (fun o ho => layersFrom_live h3 h0 h1 as
      (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (np + a) o ho)
      (layer_live h3 (ha a List.mem_cons_self) h0 h1 st h)

theorem dense_sound : DenseStmt := by
  intro E _ _ _ nr np h κ T st h3 hκ hne
  have := layersFrom_sound (T := T) h3 hκ (layers h) (fun _ => layers_mem) np st hne
  rwa [layers_sum] at this

theorem dense_live' {nr np h : ℕ} {δ : ℚ} {T : ℕ → ℕ → E} {st : E × (ℕ → E)} (h3 : 3 ≤ nr)
    (h0 : 0 ≤ δ) (h1 : δ < 1) (he : st.1 = ext2 nr np (top h T) st.2) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => o.1 = ext2 nr (np + h) T o.2) (dense nr np h st) := by
  have := layersFrom_live (T := T) h3 h0 h1 (layers h) (fun _ => layers_mem) np st he
  rwa [layers_sum] at this

theorem denseWith_sound : DenseWithStmt := by
  intro E _ _ _ C _ _ nr np h κ ε T R st h3 h2 hκ hε hκ' hR hne
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  rw [top_add_two] at hne
  refine Doomed.bind (fun s hs => ?_) (dense_sound E nr np k κ (up 2 T) st h3 hκ hne)
  refine Doomed.bind (fun o ho v => ?_) (rounds_sound (a := 2) h3 (Or.inr rfl) hκ s hs)
  rw [layerQ_four] at ho
  by_cases hc : v 0 * v 1 * v 2 * v 3 = o.1
  · have hv : v ≠ fun j : Fin 4 => ext2 nr (np + k) (child 2 T j) o.2 := fun e => ho (by
      rw [← hc, e]; rfl)
    let U : Set (Fin 2 → E) := {y | ∑ j : Fin 4, eqv 2 (point y) j * v j =
      ∑ j : Fin 4, eqv 2 (point y) j * ext2 nr (np + k) (child 2 T j) o.2}
    let V : (Fin 2 → E) → Set C := fun y => {c | y ∉ U ∧
      R (∑ j : Fin 4, eqv 2 (point y) j * v j, shiftIn nr 2 o.2 (point y)) c}
    have hV : ∀ y, chance (V y) ≤ ε := fun y => by
      by_cases hy : y ∈ U
      · rw [show V y = ∅ from Set.eq_empty_of_forall_notMem fun c hc => hc.1 hy, chance_empty]
        exact hε
      · refine le_trans (chance_mono fun c hc => hc.2) (hR _ fun e => hy ?_)
        rw [← add_assoc] at e
        exact e.trans (join_four nr (np + k) T o.2 (point y))
    refine doomed_draw_of ({d : (Fin 2 → E) × C | d.1 ∈ U} ∪ {d | d.2 ∈ V d.1})
      ((chance_union_le _ _).trans (le_trans (add_le_add ?_ (chance_snd_le V hε hV)) hκ'))
      fun y hy => doomed_check.2 fun _ hr => hy ?_
    · rw [chance_fst]; exact chance_join_four hv
    · by_cases hu : y.1 ∈ U
      · exact Or.inl hu
      · exact Or.inr ⟨hu, hr⟩
  · exact doomed_draw_of ∅ (by rw [chance_empty]; exact le_trans (by positivity) hκ)
      fun _ _ => doomed_check.2 fun e => absurd e hc

theorem dense_live : DenseLiveStmt := by
  intro E _ _ _ C _ _ nr np h δ T st h3 h0 h1 he
  refine ⟨dense_live' h3 h0 h1 he, fun h2 => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, h = k + 2 := ⟨h - 2, by omega⟩
  rw [top_add_two] at he
  refine nd_bind (fun s hs => ?_) (dense_live' h3 h0 h1 he)
  refine nd_bind (fun o ho => ?_) (rounds_live (a := 2) h3 h0 h1 s hs)
  rw [layerQ_four] at ho
  refine nd_send (fun j : Fin 4 => ext2 nr (np + k) (child 2 T j) o.2)
    (nd_draw Set.univ h0 (by rwa [chance_univ]) fun y _ => nd_check ho.symm fun hn => hn ?_)
  rw [← add_assoc]
  exact (join_four nr (np + k) T o.2 (point y.1)).symm

end Aggregate.Iop.Inner.Trees
