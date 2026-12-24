import LargeTables.Proof.Supply.Wedge

/-! # The wedge on keys of three is sound -/
noncomputable section
namespace LargeTables.Proof
open Finset Function Classical

variable {H σ W Val : Type} [Fintype H] [LinearOrder H] [AddCommGroup W] [AddCommGroup Val] {k : Ring H σ} {w : Wedge k W Val} {f : ℕ}
  {code : AddSubgroup (H → k.P × W)} {chosen : (H → k.P × W) →+ Val}

theorem wedge_adds (u u' : Finset H → k.P × (w.words → W)) (v v' : w.words → Val) :
    (∀ j, w.deal.draft j (u + u') (v + v') = w.deal.draft j u v + w.deal.draft j u' v') ∧ w.deal.list (u + u') (v + v') = w.deal.list u v + w.deal.list u' v' := by
  have add (c) : w.meet (w.first u c + w.first u' c, v c + v' c) = w.meet (w.first u c, v c) + w.meet (w.first u' c, v' c) := by rw [← map_add]; rfl
  refine ⟨fun j => funext fun c => ?_, Prod.ext (funext fun i => funext fun c => ?_) (Prod.ext (funext fun c => funext fun s => ?_) (funext fun c => funext fun j => ?_))⟩
  · simp only [Pi.add_apply, first_add, early_add, add]; split_ifs <;> rfl
  · simp only [Pi.add_apply, Prod.fst_add, first_add, early_add]; split_ifs <;> ring
  · simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, first_add, add]
    split_ifs
    · rw [← Ring.extend_add]; exact Ring.extend_congr (fun j _ => by simp only [Prod.fst_sub, Prod.fst_add]; ring) _
    · simp
  · simp only [Pi.add_apply, Prod.snd_add, first_add, add]
    split_ifs
    · simp
    · simp only [Prod.snd_sub, Prod.snd_add]; abel

theorem three (p a b : H) : #({p, a, b} : Finset H) ≤ 3 := card_le_three

theorem wedge_own (j : H) (u u' : Finset H → k.P × (w.words → W)) (v v' : w.words → Val) (h : w.deal.Alike 3 j u u') (e : j = w.dealer → v = v') :
    w.deal.draft j u v = w.deal.draft j u' v' ∧ (j = w.dealer → w.deal.list u v = w.deal.list u' v') := by
  by_cases hj : j = w.dealer
  · have val (a) : w.value u a = w.value u' a := value_congr w fun b => h _ (hj ▸ mem_insert_self _ _) (three ..)
    have early (c) : w.early u c = w.early u' c := funext fun a => by simp only [Wedge.early, val]
    have first (c) : w.first u c = w.first u' c := funext fun l => by
      simp only [Wedge.first, early, h {w.dealer, l} (hj ▸ mem_insert_self _ _) (card_le_two.trans (by norm_num))]
    simp only [e hj, early, first, implies_true, and_self]
  · refine ⟨funext fun c => ?_, fun e => absurd e hj⟩
    have val : w.value u j = w.value u' j := value_congr w fun b => h _ (by simp) (three ..)
    simp only [if_neg hj, Wedge.early, val, Wedge.first, h {w.dealer, j} (by simp) (card_le_two.trans (by norm_num))]

theorem first_fits (ok : w.Ok f code chosen) (u : Finset H → k.P × (w.words → W)) (c : w.words) : k.Fits univ (f + #w.used - 1) fun j => (w.first u c j).1 := by
  have := (Ring.has_through (k := k) (.id _) w.nodes (w.early u c)).extended (by rw [ok.2.1]; omega) univ
  rw [ok.2.1] at this
  exact this.fits

theorem wedge_fits (ok : w.Ok f code chosen) (u : Finset H → k.P × (w.words → W)) (v : w.words → Val) (c : w.words) :
    (fun j => w.deal.draft j u v c - w.deal.fix (w.deal.list u v) j c) = w.meet (w.first u c, v c) := by
  obtain ⟨used, nodes, dealer, zeros, words, meets, fit, keeps⟩ := id ok
  have card : f + #w.used - 1 < #(univ : Finset H) := by have := card_le_univ w.nodes; rw [card_univ]; omega
  set z := w.meet (w.first u c, v c) with hz
  have diff := ((first_fits ok u c).has card).sub ((fit z (meets.1 _ _).1).has card)
  have fill (j) : k.fill w.used w.zeros (fun s => if s ∈ w.used then k.extend univ (fun j => (w.first u c j - z j).1) (k.slots.a s) else 0) 0 j =
      (w.first u c j).1 - (z j).1 := by
    rw [diff.eq_fill (subset_univ w.zeros) used (by omega) (mem_univ j)]
    refine congrFun (Ring.fill_congr (fun s hs => ?_) fun l hl => ?_) j
    · rw [if_pos hs, ← Ring.extend_sub]; rfl
    · rw [hz, keeps _ _ (first_fits ok u c) l hl, sub_self]; rfl
  have hc := words c c.2
  have low (j) (hj : j ≠ w.dealer) : (if h : j ∈ w.words ∧ j < c then -(w.deal.list u v).1 c ⟨j, h.1⟩ else (w.deal.list u v).1 j c) = gap w u j c := by
    split_ifs with h
    · simp only [hc.1, hc.2.1, h.2, not_false_eq_true, ne_eq, and_self, if_true]
      exact (gap_anti w u j c).1.symm
    · by_cases hn : j ∈ w.nodes
      · simp only [hn, not_true, false_and, if_false, gap, Ring.extend_mem _ hn, sub_self]
      · rcases lt_trichotomy j c with l | rfl | l
        · exact absurd ⟨hc.2.2 j l hn hj, l⟩ h
        · simp only [lt_irrefl, and_false, if_false]; exact (gap_anti w u c c).2.symm
        · simp only [hn, hj, l, not_false_eq_true, ne_eq, and_self, if_true]; rfl
  funext j
  by_cases hj : j = w.dealer
  · have none : (if h : j ∈ w.words ∧ j < c then -(w.deal.list u v).1 c ⟨j, h.1⟩ else (w.deal.list u v).1 j c) = 0 := by
      rw [dif_neg fun h => (words j h.1).2.1 hj]; simp [hj]
    refine Prod.ext ?_ ?_
    · show (if j = w.dealer then _ else _ : k.P × W).1 - (_ + k.fill w.used w.zeros _ 0 j) = _
      rw [none, fill, if_pos hj]; ring
    · show (if j = w.dealer then _ else _ : k.P × W).2 - (if j = w.dealer then _ else _) = _
      rw [if_pos hj, if_pos hj, sub_zero]
  · refine Prod.ext ?_ ?_
    · show (if j = w.dealer then _ else _ : k.P × W).1 - (_ + k.fill w.used w.zeros _ 0 j) = _
      rw [low j hj, fill, if_neg hj]; simp only [gap, Wedge.first]; ring
    · show (if j = w.dealer then _ else _ : k.P × W).2 - (if j = w.dealer then _ else _) = _
      rw [if_neg hj, if_neg hj]; simp [hz]

theorem triple_eq {p a b a' b' : H} (h : ({p, a, b} : Finset H) = {p, a', b'}) (l : a < b) (l' : a' < b') (ha : a ≠ p) (hb : b ≠ p) (ha' : a' ≠ p) (hb' : b' ≠ p) :
    a' = a ∧ b' = b := by
  have m₁ : a ∈ ({p, a', b'} : Finset H) := h ▸ by simp
  have m₂ : b ∈ ({p, a', b'} : Finset H) := h ▸ by simp
  have m₃ : a' ∈ ({p, a, b} : Finset H) := h ▸ by simp
  simp only [mem_insert, mem_singleton, ha, hb, ha', false_or] at m₁ m₂ m₃
  rcases m₁ with rfl | rfl
  · rcases m₂ with rfl | rfl
    exacts [absurd l (lt_irrefl _), ⟨rfl, rfl⟩]
  · rcases m₃ with rfl | rfl
    exacts [absurd l' (lt_irrefl _), absurd l' l.not_gt]

theorem wedge_hides (ok : w.Ok f code chosen) (C' : Finset H) (y : w.words → H → k.P × W) (card : #C' ≤ f) (hp : w.dealer ∉ C')
    (hy : ∀ c, y c ∈ code ∧ ∀ j ∈ C', y c j = 0) : ∃ u : Finset H → k.P × (w.words → W), (∀ B, ¬ Disjoint B C' → u B = 0) ∧
      w.deal.list u (chosen <| y ·) = 0 ∧ ∀ j c, w.deal.draft j u (chosen <| y ·) c = y c j := by
  obtain ⟨used, nodes, dealer, zeros, words, meets, fit, keeps⟩ := id ok
  have pos := card_pos.2 used
  have flat {z : H → k.P} (h : k.Fits univ (f + #w.used - 1) z) (l) : k.extend w.nodes z (k.pts.x l) = z l :=
    let ⟨_, h⟩ := Ring.fits_iff.1 h; h.extend_point (subset_univ _) (by omega) (mem_univ l)
  let one (c b : H) : k.P := if b = c then 1 else 0
  let ν (c b : H) : k.P := one c b - k.extend C' (one c) (k.pts.x b)
  have ν₀ (c) {b} (hb : b ∈ C') : ν c b = 0 := by simp only [ν, Ring.extend_mem _ hb, sub_self]
  have ν₁ (c c' : w.words) : ν c' c - k.extend w.nodes (ν c') (k.pts.x c) = if c = c' then 1 else 0 := by
    have through : k.Fits univ (f + #w.used - 1) fun b => k.extend C' (one c') (k.pts.x b) := by
      rcases C'.eq_empty_or_nonempty with rfl | hC
      · exact ⟨0, by simp, fun j _ => by simp [Ring.extend]⟩
      · have := card_pos.2 hC
        exact (((Ring.has_through (k := k) (.id _) C' (one c')).extended (by omega) univ).mono (by omega)).fits
    have zero : k.extend w.nodes (one c') (k.pts.x c) = 0 := by
      refine (Ring.extend_congr (S := w.nodes) (y := one c') (y' := fun _ => 0) (fun j hj => ?_) _).trans (Ring.extend_zero ..)
      exact if_neg fun e : j = (c' : H) => (words c' c'.2).1 (e ▸ hj)
    have e : k.extend w.nodes (ν c') (k.pts.x c) = _ := Ring.extend_sub ..
    rw [e, flat through, zero]
    simp only [ν, one, Subtype.ext_iff]; ring
  let t (a b : H) : k.P := ∑ c : w.words, ((y c a).1 * ν c b - ν c a * (y c b).1)
  let u (B : Finset H) : k.P × (w.words → W) :=
    (∑ z : H × H with z.1 < z.2 ∧ z.1 ≠ w.dealer ∧ z.2 ≠ w.dealer ∧ B = {w.dealer, z.1, z.2}, t z.1 z.2, fun c => ∑ j with B = {w.dealer, j}, (y c j).2)
  have u₁ {a b} (l : a < b) (ha : a ≠ w.dealer) (hb : b ≠ w.dealer) : (u {w.dealer, a, b}).1 = t a b :=
    sum_eq_single_of_mem (f := fun z : H × H => t z.1 z.2) (a, b) (by simp [l, ha, hb]) fun z hz ne => by
      obtain ⟨-, l', ha', hb', e⟩ := mem_filter.1 hz
      exact absurd (Prod.ext (triple_eq e l l' ha hb ha' hb').1 (triple_eq e l l' ha hb ha' hb').2) ne
  have u₂ (j c) : (u {w.dealer, j}).2 c = (y c j).2 :=
    sum_eq_single_of_mem (f := fun j => (y c j).2) j (by simp) fun l hl ne => by
      have e := (mem_filter.1 hl).2
      have a : j ∈ ({w.dealer, l} : Finset H) := e ▸ by simp
      have b : l ∈ ({w.dealer, j} : Finset H) := e ▸ by simp
      simp only [mem_insert, mem_singleton] at a b
      rcases a with rfl | rfl
      · rcases b with rfl | rfl <;> exact absurd rfl ne
      · exact absurd rfl ne
  have val {a b} (ha : a ≠ w.dealer) (hb : b ≠ w.dealer) : w.value u a b = t a b := by
    rcases lt_trichotomy a b with l | rfl | l
    · rw [Wedge.value, if_pos l, u₁ l ha hb]
    · simp [Wedge.value, t, mul_comm]
    · rw [Wedge.value, if_neg l.not_gt, if_pos l, pair_comm, u₁ l hb ha, ← sum_neg_distrib]
      exact sum_congr rfl fun c _ => by ring
  have early (c : w.words) {a} (ha : a ≠ w.dealer) : w.early u c a = (y c a).1 := by
    rw [Wedge.early, val ha (words c c.2).2.1, Ring.extend_congr (y' := t a) fun b hb => val ha fun e => dealer (e ▸ hb)]
    simp only [t, Ring.extend_sum, Ring.extend_sub, Ring.extend_mul, flat (fit _ (hy _).1), ← sum_sub_distrib]
    rw [sum_congr rfl (g := fun c' => (y c' a).1 * if c = c' then 1 else 0) fun c' _ => by rw [← ν₁]; ring]
    simp
  have first (c : w.words) : w.first u c = y c := funext fun j => by
    rw [Wedge.first, u₂, Ring.extend_congr (y' := fun j => (y c j).1) (fun a ha => early c fun e => dealer (e ▸ ha)), flat (fit _ (hy c).1)]
  have fix (c : w.words) : w.meet (y c, chosen (y c)) = y c := meets.2 _ (hy c).1
  refine ⟨u, fun B hB => Prod.ext (sum_eq_zero fun z hz => ?_) (funext fun c => sum_eq_zero fun j hj => ?_), ?_, fun j c => ?_⟩
  · obtain ⟨l, hl, hl'⟩ := not_disjoint_iff.1 hB
    rw [(mem_filter.1 hz).2.2.2.2] at hl
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl | rfl
    · exact absurd hl' hp
    · exact sum_eq_zero fun c _ => by simp [(hy c).2 _ hl', ν₀ _ hl']
    · exact sum_eq_zero fun c _ => by simp [(hy c).2 _ hl', ν₀ _ hl']
  · obtain ⟨l, hl, hl'⟩ := not_disjoint_iff.1 hB
    rw [(mem_filter.1 hj).2] at hl
    rcases mem_insert.1 hl with rfl | hl
    · exact absurd hl' hp
    · rw [(hy c).2 j (mem_singleton.1 hl ▸ hl')]; rfl
  · refine Prod.ext (funext fun i => funext fun c => ?_) (Prod.ext (funext fun c => funext fun s => ?_) (funext fun c => funext fun j => ?_))
    · simp only [first]; split_ifs with h
      exacts [by rw [early c h.2.1, sub_self]; rfl, rfl]
    · simp only [first, fix, sub_self]; split_ifs
      exacts [Ring.extend_zero .., rfl]
    · simp only [first, fix, sub_self]; split_ifs <;> rfl
  · simp only [first, fix]; split_ifs with h
    exacts [rfl, by rw [early c h]]

theorem dealsSound : DealsSound := fun _ _ _ _ _ _ _ _ =>
  ⟨fun code chosen p meet _ hg m => pair_sound code chosen p meet hg m, fun _ _ w _ _ ok => ⟨wedge_adds, wedge_own, fun u v c => by
    intro y
    rw [show y = _ from wedge_fits ok u v c]; exact ok.2.2.2.2.2.1.1 _ _, fun C' y card hp hy => wedge_hides ok C' y card hp hy⟩⟩

theorem secondStep : SecondStep := by
  intro H σ W _ _ _ k f h B aim code used hB hd off idem mem
  let m (s : H → k.P × W) := aim (h.values univ (s · |>.1), (s · |>.2))
  let meet : (H → k.P × W) × Unit →+ H → k.P × W := .mk' (fun z j => (k.fill h.used B (m z.1) (z.1 · |>.1) j, (z.1 j).2)) fun a b => funext fun j => by
    have e : m (a + b).1 = m a.1 + m b.1 := by
      simp only [m, ← map_add, Prod.mk_add_mk, ← Ring.Shape.values_add]; rfl
    rw [e]
    exact Prod.ext (Ring.fill_add h.used B _ _ (a.1 · |>.1) (b.1 · |>.1) j) rfl
  refine ⟨meet, ⟨fun s v => ⟨(mem _).2 ?_, rfl⟩, fun y hy => funext fun j => Prod.ext ?_ rfl⟩, fun s v j => ⟨rfl, fun hj => Ring.fill_mem _ _ _ hj⟩⟩
  · have := Ring.fill_shape h hB hd (s · |>.1) (off (h.values univ (s · |>.1), (s · |>.2)))
    exact ⟨this.1, this.2.trans ((idem _ _).symm.trans (congrArg (fun x => aim (x, _)) this.2.symm))⟩
  · obtain ⟨fit, e⟩ := (mem y).1 hy
    have has := fit.has (by rwa [card_univ])
    refine Eq.trans (congrFun (Ring.fill_congr (fun s hs => ?_) fun _ _ => rfl) j) (has.eq_fill (subset_univ B) used (by rw [hB]; rfl) (mem_univ j)).symm
    exact (congrFun e s).symm.trans (h.values_on _ _ hs)

end LargeTables.Proof
