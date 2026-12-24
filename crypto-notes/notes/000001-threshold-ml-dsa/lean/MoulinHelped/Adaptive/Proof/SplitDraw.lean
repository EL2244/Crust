import MoulinHelped.Adaptive.Proof.SplitDrawMean
/-! # The draw before a step of the test -/
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Rift
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags MoulinHelped.Adaptive.Hand
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {k : ℕ} {v : Vals}
attribute [local irreducible] Check.instFintypeF4 instFintypeF8

omit [Bad] in
theorem few_or {A : Type} {m n : ℕ} {p p' : A → Prop} (h : Few m p) (h' : Few n p') : Few (m + n) fun a => p a ∨ p' a :=
  let ⟨Z, h1, h2⟩ := h; let ⟨Z', h1', h2'⟩ := h'
  ⟨Z ∪ Z', (card_union_le ..).trans (add_le_add h1 h1'), fun a x => mem_union.2 (x.imp (h2 a) (h2' a))⟩
/-- If the two gaps differ, each is 0 for one blinding value. -/
theorem either_rare (r : Elt) {v : Vals} (hv : cut (2944, 1280) v = v) (e : Vals) (y : ℕ → Elt) : avg (unif (Elt × Elt)) (fun κ =>
    Tags.ind (Either (xOf κ.1 κ.2 v e r) (xOf κ.1 κ.2 v e r - tagKey e * combineBy r y))) ≤ 1 / 2 ^ 346 := by
  have z : (r.1 = 0 → (combineBy r y).1 = 0) ∧ (r.2 = 0 → (combineBy r y).2 = 0) := by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp [combineBy, h]
  simp only [Either, xOf_affine _ _ r v hv]
  generalize wide (skip (5912, 2608) e) - combineBy r (tagAt e) + tagKey e * (combineBy r (shareBlock v) + combineBy r (shareBlock e)) = c
  generalize combineBy r (shareBlock e) = B
  generalize combineBy r y = K at z ⊢
  generalize tagKey e = t
  refine le_trans (chance_or _ _ (fun _ => id) ?_ ?_) (Tags.parts 1 1 347 346 (by decide +kernel))
  · by_cases h : t.1 * K.1 = 0
    · exact chance_none fun a x => x.1 (by simp [h])
    have ne : t.1 * r.1 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul h) fun c => h (by rw [z.1 c, mul_zero])
    exact chance_snd fun tk => chance_fst fun b => chance4 1 347 ((few_or (few_line (c + tk * B).1 ne)
      (few_line (c + tk * B - t * K).1 ne)).mono fun a x => x.2.imp id fun x => (sub_add_eq_add_sub ..).trans x) (by norm_num)
  · by_cases h : t.2 * K.2 = 0
    · exact chance_none fun a x => x.1 (by simp [h])
    have ne : t.2 * r.2 ≠ 0 := mul_ne_zero (left_ne_zero_of_mul h) fun c => h (by rw [z.2 c, mul_zero])
    exact chance_snd fun tk => chance_snd fun b => chance8 1 347 ((few_or (few_line (c + tk * B).2 ne)
      (few_line (c + tk * B - t * K).2 ne)).mono fun a x => x.2.imp id fun x => (sub_add_eq_add_sub ..).trans x) (by norm_num [q])
theorem met_congr {n n' : Noise G} (h : ∀ c : Fin 8, 6 ≤ c.val → nth n' C.keyNo c = nth n C.keyNo c) : Met s C d k n' ↔ Met s C d k n := by
  simp only [Met, h 6 (by decide), h 7 (by decide)]

variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d) (st : C.at d = C.lag k)
  (hk : k ∈ Icc 3 5) (un : drew s C.no k = none)
include hG good hC ht re st in
/-- Few keys meet the errors. -/
theorem met_rare (nb : ¬ Rooty s Γ w ds) :
    avg (unif (Noise G)) (fun n => Tags.ind (Met s C d k n)) ≤ (if k = 4 ∨ k = 5 then 1 else 0 : ℕ) / 2 ^ 346 := by
  by_cases c4 : k = 4
  · subst c4
    have := either_rare C.r (good.cut_first (C := C) (d := d)) (errs s C d) (shareBlock (keyOf (Tags.first s C d)))
    rw [if_pos (.inl rfl), Nat.cast_one]
    refine le_trans ?_ (((mean_keys (⟨_, key_lt good hC ht⟩ : Fin G.maxRuns) _).trans_le this))
    refine Up.mean_mono _ fun n _ => ?_
    simp only [Tags.ind, Met, nth_row (key_lt good hC ht)]
    split_ifs with a b
    exacts [le_rfl, absurd ((a.resolve_right fun x => by cases x.1).2.2) b, zero_le, le_rfl]
  by_cases c5 : k = 5
  · subst c5
    have := x_rare C.r _ (good.cut_first (C := C) (d := d)) (errs s C d) (not_root hG good hC ht re nb (st ▸ lag_lt (by decide) (by decide)))
    simp only [ite_ind] at this
    rw [if_pos (.inr rfl), Nat.cast_one]
    refine le_trans ?_ (((mean_keys (⟨_, key_lt good hC ht⟩ : Fin G.maxRuns) _).trans_le this))
    refine Up.mean_mono _ fun n _ => ?_
    simp only [Tags.ind, Met, nth_row (key_lt good hC ht)]
    split_ifs with a b
    exacts [le_rfl, absurd ((a.resolve_left fun x => by cases x.1).2) b, zero_le, le_rfl]
  · exact chance_none fun n x => x.elim (c4 ·.1) (c5 ·.1)
include good hC un in
theorem count_drawn {m : ℕ} : #{no ∈ range ds.length | (drew s no m).isSome} + (if k = m then 1 else 0) ≤
    #{no ∈ range ds.length | (drew (drawnState w s C d k v) no m).isSome} := by
  have sub : {no ∈ range ds.length | (drew s no m).isSome} ⊆ {no ∈ range ds.length | (drew (drawnState w s C d k v) no m).isSome} :=
    fun no h => mem_filter.2 ⟨(mem_filter.1 h).1, drew_mono (mem_filter.1 h).2⟩
  split_ifs with c
  · subst c
    refine card_lt_card ((ssubset_iff_of_subset sub).2 ⟨C.no, mem_filter.2 ⟨mem_range.2 (good.index_lt hC), by rw [drew_self]; rfl⟩, fun h => ?_⟩)
    have := (mem_filter.1 h).2
    rw [un] at this; cases this
  · exact card_le_card sub
include hG good hC ht re st hk un in
theorem rooty_drawn (good' : Good (drawnState w s C d k v) Γ g w ds) (coin : element v C.coinAt = 0) (h2 : element v 2 = 0)
    (h : Rooty (drawnState w s C d k v) Γ w ds) : Rooty s Γ w ds := by
  have ok := good.ok hC
  have k0 : k ≠ 0 := by have := mem_Icc.1 hk; omega
  have past : C.lag 2 < C.at d := st ▸ lag_lt (by decide) (mem_Icc.1 hk).1
  obtain ⟨C', h', t', ns, j, d', re', lt, root⟩ := h
  have rep' := rep_coin hG good'.well.tidy h' t' re' lt
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h'
  rw [crowds_drawn good hk un] at hm
  obtain ⟨C₂, e, rfl⟩ := Option.map_eq_some_iff.1 hm
  have h₂ := List.mem_of_getElem? e
  obtain rfl : C₂.no = m := (good.well.tidy.crowds.2 _ _ e).1
  by_cases c : C₂.no = C.no
  · obtain rfl : C₂ = C := Option.some.inj (e.symm.trans (c ▸ good.at hC))
    rw [Pi.single_eq_same] at root ns rep'
    have rep₀ := rep_coin hG good.well.tidy hC ht re past
    have rep : C₂.rep d' 1 = C₂.rep d 1 := rep'.symm.trans rep₀
    rw [RootFit, errs_drawn hG ok ht k0 rep h2, turned_r hG ok ht coin, errs_congr rep] at root
    exact ⟨C₂, hC, ht, ns, i, d, re, past, root.imp (fun x => ⟨fit_turned hG ok ht x.1, x.2⟩) fun x => ⟨x.1, hidden_turned hG ok ht x.2⟩⟩
  · rw [Pi.single_eq_of_ne c, turned_zero] at root ns t' re' lt
    have er : errs (drawnState w s C d k v) C₂ d' = errs s C₂ d' := by
      rw [errs, errs, Tags.first, Tags.first, base_other good hC hk ht h₂ t' c]
    rw [RootFit, er] at root
    exact ⟨C₂, h₂, t', ns, j, d', reached_mono (s := drawnState w s C d k v) (fun _ => id) re', lt, root⟩
omit hG good hC ht re st hk un

theorem draws' (logs : Logs) : Draws' := by
  rintro G g ⟨s, Γ, w, ds, W⟩ C j d k hk hG fine nb hC ht re st un W' i'
  have good : Good s Γ g w ds := fine.good
  have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by have := mem_Icc.1 hk; omega
  have hV (n n') (near : Near C.no n n') : W' n ↔ W' n' := and_congr
    (fine.weighed.keys n n' fun C₂ _ _ _ c hc => near.high _ (by omega)) (not_congr (met_congr fun c hc => near.high _ (by omega)).symm)
  refine ⟨fun u => ?_, fun Φ => ?_⟩
  swap
  · obtain rfl | rfl | rfl := hk'
    exacts [third hG good hC ht re hV Φ st un, fourth hG good hC ht re hV Φ st un, fifth hG good hC ht re hV Φ nb st un fun n h => h.2]
  let v := noted (C.t.receivers ≠ ∅) k C.r (errs s C d) (nth u)
  have good' : Good (drawnState w s C d k v) Γ g w ds := good_drawn hG good hC ht re ⟨re.under, st⟩ hk un rfl
  refine ⟨⟨good', ?_, fun n n' h => ?_, ?_⟩, ?_, fun h => nb (rooty_drawn hG good hC ht re st hk un good' (coin_noted ht hk' ..)
    (noted_off _ hk' _ _ _ (by decide) nofun (by split_ifs <;> omega)) h)⟩
  · refine (logs G g _ s ds hG good.well fine.logged).2.2.2 _ _ ((world_rids ..).trans (world_rids ..).symm) rfl ?_
    show ((s.runs.map _).map _) = _
    rw [List.map_map]; rfl
  · have up {C₂} (h₂ : C₂ ∈ crowds s w ds) : turned ((Pi.single C.no v : ℕ → Vals) C₂.no) C₂ ∈ crowds (drawnState w s C d k v) w ds :=
      List.mem_of_getElem? ((crowds_drawn good hk un C₂.no).trans (by rw [good.at h₂, Option.map_some]))
    have key {C₂} (h₂ : C₂ ∈ crowds s w ds) (t₂ : Tests C₂) (x : (drew (drawnState w s C d k v) C₂.no 4).isSome) :
        ∀ c : Fin 8, 6 ≤ c.val → nth n' C₂.keyNo c = nth n C₂.keyNo c := h (turned ((Pi.single C.no v : ℕ → Vals) C₂.no) C₂) (up h₂) t₂ x
    refine and_congr (fine.weighed.keys n n' fun C₂ h₂ t₂ x => key h₂ t₂ (drew_mono x)) (not_congr ?_)
    by_cases c : k = 3
    · exact iff_of_false (fun x => x.elim (fun y => by omega) fun y => by omega) fun x => x.elim (fun y => by omega) fun y => by omega
    refine (met_congr (key hC ht ?_)).symm
    by_cases c4 : k = 4
    · rw [← c4, drew_self]; rfl
    · exact drew_mono (good.sent hC hG ht re (k := 4) (by decide) (st ▸ lag_lt (by decide) (by omega)))
  · have c4 := count_drawn (d := d) (v := v) (m := 4) good hC un
    have c5 := count_drawn (d := d) (v := v) (m := 5) good hC un
    refine le_trans (Up.mean_mono _ (g' := fun n => (if W n then 0 else 1) + Tags.ind (Met s C d k n)) fun n _ => ?_)
      ((Up.mean_add ..).trans_le ((add_le_add fine.weighed.mass (met_rare hG good hC ht re st nb)).trans ?_))
    · by_cases a : W n <;> by_cases b : Met s C d k n <;> simp [i', W', Tags.ind, a, b]
    · rw [← ENNReal.add_div, ← Nat.cast_add]
      refine ENNReal.div_le_div_right (Nat.cast_le.2 ?_) _
      show _ ≤ #{no ∈ range ds.length | (drew (drawnState w s C d k v) no 4).isSome} + #{no ∈ range ds.length | (drew (drawnState w s C d k v) no 5).isSome}
      dsimp only
      split_ifs at c4 c5 ⊢ <;> omega
  · refine drawn_each (P := fun C' => Tests C' → ∀ m ∈ Icc 3 5, (drew (drawnState w s C d k v) C'.no m).isSome →
      some (C'.no, m) = some (C.no, k) ∨ ∃ τ ∈ s.tags, AtStep C' τ.2.1 m) good hC hk un (fun _ m hm x => ?_) fun C' h c t m hm x => ?_
    · by_cases e : m = k
      · exact .inl (by rw [e]; rfl)
      · rw [show (turned v C).no = C.no from rfl, drew_else (by have := mem_Icc.1 hm; omega) (.inr e)] at x
        exact .inr ((fine.told C hC ht m hm x).resolve_left nofun)
    · rw [drew_else (by have := mem_Icc.1 hm; omega) (.inl c)] at x
      exact .inr ((fine.told C' h t m hm x).resolve_left nofun)
end MoulinHelped.Adaptive.Rift
