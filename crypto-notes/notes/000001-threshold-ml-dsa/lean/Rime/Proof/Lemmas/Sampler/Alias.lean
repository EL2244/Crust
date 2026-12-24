import Rime.Proof.Lemmas.Sampler.Stmt

open scoped BigOperators

namespace Rime.Lemmas.Sampler

theorem getD_set_eq {α : Type*} (l : List α) (k i : ℕ) (v d : α) (hk : k < l.length) :
    (l.set k v).getD i d = if i = k then v else l.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : k = i
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

theorem list_range_sum (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

def contrib (thr : List ℤ) (al : List ℕ) (i k : ℕ) : ℤ :=
  (if i = k then thr.getD i 0 else 0) + (if al.getD i 0 = k then C96 - thr.getD i 0 else 0)

theorem aliasMass_eq (thr : List ℤ) (al : List ℕ) (k : ℕ) :
    aliasMass thr al k = ∑ i ∈ Finset.range 256, contrib thr al i k := by
  unfold aliasMass contrib; rw [list_range_sum]

theorem sum_update (f g : ℕ → ℤ) (s : ℕ) (hs : s < 256) (h : ∀ i, i ≠ s → f i = g i) :
    ∑ i ∈ Finset.range 256, f i = ∑ i ∈ Finset.range 256, g i - g s + f s := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_range.2 hs),
    ← Finset.add_sum_erase (Finset.range 256) g (Finset.mem_range.2 hs),
    Finset.sum_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase hi))]
  ring

theorem sum_le_of_le (l : List ℕ) (f : ℕ → ℤ) (C : ℤ) (h : ∀ i ∈ l, f i ≤ C) :
    (l.map f).sum ≤ C * l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    push_cast; linarith

theorem ge_of_ge (l : List ℕ) (f : ℕ → ℤ) (C : ℤ) (h : ∀ i ∈ l, C ≤ f i) :
    C * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun i hi => h i (by simp [hi]))
    push_cast; linarith

theorem sum_lt_of_lt (l : List ℕ) (f : ℕ → ℤ) (C : ℤ) (hne : l ≠ []) (h : ∀ i ∈ l, f i < C) :
    (l.map f).sum < C * l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x t =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h x (by simp)
    have h2 := sum_le_of_le t f C (fun i hi => (h i (by simp [hi])).le)
    push_cast; linarith

theorem eq_of_sum_eq (l : List ℕ) (f : ℕ → ℤ) (C : ℤ) (hs : (l.map f).sum = C * l.length)
    (h : ∀ i ∈ l, C ≤ f i) : ∀ i ∈ l, f i = C := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hs
    have h1 := h x (by simp)
    have h2 := ge_of_ge t f C (fun i hi => h i (by simp [hi]))
    have hx : f x = C := by push_cast at hs; linarith
    have ht : (t.map f).sum = C * t.length := by push_cast at hs; linarith
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hx
    · exact ih ht (fun j hj => h j (by simp [hj])) i hi

structure Inv (n0 : List ℤ) (st : TState) : Prop where
  len_n : st.n.length = 256
  len_thr : st.thr.length = 256
  len_al : st.al.length = 256
  lt : ∀ i ∈ st.small ++ st.large, i < 256
  nodup : (st.small ++ st.large).Nodup
  small_lt : ∀ i ∈ st.small, 0 ≤ st.n.getD i 0 ∧ st.n.getD i 0 < C96
  large_ge : ∀ i ∈ st.large, C96 ≤ st.n.getD i 0
  sumU : ((st.small ++ st.large).map fun i => st.n.getD i 0).sum = C96 * (st.small ++ st.large).length
  mass : ∀ k < 256, aliasMass st.thr st.al k +
    (if k ∈ st.small ++ st.large then st.n.getD k 0 - C96 else 0) = n0.getD k 0
  unf : ∀ i ∈ st.small ++ st.large, st.thr.getD i 0 = 0 ∧ st.al.getD i 0 = i
  fin : ∀ i < 256, i ∉ st.small ++ st.large → 0 ≤ st.thr.getD i 0 ∧ st.thr.getD i 0 < C96 ∧
    st.al.getD i 0 < 256 ∧ (0 < st.thr.getD i 0 → 0 < n0.getD i 0) ∧ 0 < n0.getD (st.al.getD i 0) 0
  le_n0 : ∀ i < 256, st.n.getD i 0 ≤ n0.getD i 0

theorem C96_pos : (0 : ℤ) < C96 := by unfold C96; norm_num

theorem inv_step {n0 : List ℤ} {st : TState} {s k : ℕ} {small' large' : List ℕ}
    (hI : Inv n0 st) (hs : st.small = s :: small') (hk : st.large = k :: large')
    (small1 large1 : List ℕ)
    (hcase : (small1 = k :: small' ∧ large1 = large' ∧
        st.n.getD k 0 - (C96 - st.n.getD s 0) < C96) ∨
      (small1 = small' ∧ large1 = k :: large' ∧ ¬ st.n.getD k 0 - (C96 - st.n.getD s 0) < C96)) :
    Inv n0 ⟨st.n.set k (st.n.getD k 0 - (C96 - st.n.getD s 0)), st.thr.set s (st.n.getD s 0),
      st.al.set s k, small1, large1⟩ := by
  have hU : st.small ++ st.large = s :: (small' ++ k :: large') := by rw [hs, hk]; rfl
  have hnd := hI.nodup
  rw [hU] at hnd
  obtain ⟨hs_notin, hnd2⟩ := List.nodup_cons.1 hnd
  have hnd3 : (k :: (small' ++ large')).Nodup := (List.perm_middle).nodup_iff.1 hnd2
  obtain ⟨hk_notin, hnd4⟩ := List.nodup_cons.1 hnd3
  have hsS : s ∉ small' := fun h => hs_notin (by simp [h])
  have hsL : s ∉ large' := fun h => hs_notin (by simp [h])
  have hsk : s ≠ k := fun h => hs_notin (by simp [h])
  have hkS : k ∉ small' := fun h => hk_notin (by simp [h])
  have hkL : k ∉ large' := fun h => hk_notin (by simp [h])
  have hperm1 : List.Perm (small1 ++ large1) (k :: (small' ++ large')) := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact List.Perm.refl _
    · exact List.perm_middle
  have hmem1 : ∀ i, i ∈ small1 ++ large1 ↔ i = k ∨ i ∈ small' ∨ i ∈ large' := by
    intro i; rw [hperm1.mem_iff]; simp
  have hmemU : ∀ i, i ∈ st.small ++ st.large ↔ i = s ∨ i = k ∨ i ∈ small' ∨ i ∈ large' := by
    intro i; rw [hU]; simp; tauto
  have hs256 : s < 256 := hI.lt s ((hmemU s).2 (Or.inl rfl))
  have hk256 : k < 256 := hI.lt k ((hmemU k).2 (Or.inr (Or.inl rfl)))
  have hsm := hI.small_lt s (by rw [hs]; simp)
  have hkl := hI.large_ge k (by rw [hk]; simp)
  have hunf := hI.unf s ((hmemU s).2 (Or.inl rfl))
  have gn : ∀ i, (st.n.set k (st.n.getD k 0 - (C96 - st.n.getD s 0))).getD i 0 =
      if i = k then st.n.getD k 0 - (C96 - st.n.getD s 0) else st.n.getD i 0 :=
    fun i => getD_set_eq _ _ _ _ _ (by rw [hI.len_n]; exact hk256)
  have gt : ∀ i, (st.thr.set s (st.n.getD s 0)).getD i 0 =
      if i = s then st.n.getD s 0 else st.thr.getD i 0 :=
    fun i => getD_set_eq _ _ _ _ _ (by rw [hI.len_thr]; exact hs256)
  have ga : ∀ i, (st.al.set s k).getD i 0 = if i = s then k else st.al.getD i 0 :=
    fun i => getD_set_eq _ _ _ _ _ (by rw [hI.len_al]; exact hs256)
  have hC := C96_pos
  refine
    { len_n := by simp [hI.len_n]
      len_thr := by simp [hI.len_thr]
      len_al := by simp [hI.len_al]
      lt := ?_, nodup := ?_, small_lt := ?_, large_ge := ?_, sumU := ?_, mass := ?_, unf := ?_,
      fin := ?_, le_n0 := ?_ }
  · intro i hi
    rcases (hmem1 i).1 hi with h | h | h
    · rw [h]; exact hk256
    · exact hI.lt i ((hmemU i).2 (by tauto))
    · exact hI.lt i ((hmemU i).2 (by tauto))
  · exact hperm1.nodup_iff.2 hnd3
  · intro i hi
    show 0 ≤ (st.n.set k _).getD i 0 ∧ (st.n.set k _).getD i 0 < C96
    rw [gn]
    rcases hcase with ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩
    · rcases List.mem_cons.1 hi with h | h
      · rw [if_pos h]; exact ⟨by linarith [hsm.1], hc⟩
      · have : i ≠ k := fun e => hkS (e ▸ h)
        rw [if_neg this]; exact hI.small_lt i (by rw [hs]; simp [h])
    · have : i ≠ k := fun e => hkS (e ▸ hi)
      rw [if_neg this]; exact hI.small_lt i (by rw [hs]; simp [hi])
  · intro i hi
    show C96 ≤ (st.n.set k _).getD i 0
    rw [gn]
    rcases hcase with ⟨rfl, rfl, hc⟩ | ⟨rfl, rfl, hc⟩
    · have : i ≠ k := fun e => hkL (e ▸ hi)
      rw [if_neg this]; exact hI.large_ge i (by rw [hk]; simp [hi])
    · rcases List.mem_cons.1 hi with h | h
      · rw [if_pos h]; exact not_lt.1 hc
      · have : i ≠ k := fun e => hkL (e ▸ h)
        rw [if_neg this]; exact hI.large_ge i (by rw [hk]; simp [h])
  · show ((small1 ++ large1).map fun i => (st.n.set k _).getD i 0).sum = C96 * (small1 ++ large1).length
    rw [(hperm1.map _).sum_eq, hperm1.length_eq]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [gn k, if_pos rfl]
    have hmap : ((small' ++ large').map fun i => (st.n.set k (st.n.getD k 0 - (C96 - st.n.getD s 0))).getD i 0)
        = (small' ++ large').map fun i => st.n.getD i 0 := by
      apply List.map_congr_left
      intro i hi
      have : i ≠ k := fun e => hk_notin (e ▸ hi)
      rw [gn, if_neg this]
    rw [hmap]
    have hold := hI.sumU
    rw [hU] at hold
    simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.length_cons,
      List.length_append] at hold ⊢
    push_cast at hold ⊢
    linarith
  · intro x hx
    show aliasMass (st.thr.set s _) (st.al.set s k) x +
      (if x ∈ small1 ++ large1 then (st.n.set k _).getD x 0 - C96 else 0) = n0.getD x 0
    have hA : aliasMass (st.thr.set s (st.n.getD s 0)) (st.al.set s k) x =
        aliasMass st.thr st.al x - contrib st.thr st.al s x +
          contrib (st.thr.set s (st.n.getD s 0)) (st.al.set s k) s x := by
      rw [aliasMass_eq, aliasMass_eq]
      exact sum_update _ _ s hs256 (fun i hi => by unfold contrib; rw [gt, ga, if_neg hi, if_neg hi])
    have c_old : contrib st.thr st.al s x = if s = x then C96 else 0 := by
      unfold contrib; rw [hunf.1, hunf.2]; split_ifs <;> simp
    have c_new : contrib (st.thr.set s (st.n.getD s 0)) (st.al.set s k) s x =
        (if s = x then st.n.getD s 0 else 0) + (if k = x then C96 - st.n.getD s 0 else 0) := by
      unfold contrib; rw [gt, ga]; simp
    have old := hI.mass x hx
    rw [hA, c_old, c_new, gn]
    by_cases hxs : x = s
    · have hn1 : x ∉ small1 ++ large1 := by
        rw [hmem1, hxs]; rintro (h | h | h); exact hsk h; exact hsS h; exact hsL h
      have ho : x ∈ st.small ++ st.large := (hmemU x).2 (Or.inl hxs)
      rw [if_neg hn1, if_pos ho] at *
      rw [if_pos hxs.symm, if_pos hxs.symm, if_neg (fun h => hsk (h.trans hxs).symm)]
      rw [hxs] at old ⊢
      linarith
    · by_cases hxk : x = k
      · have hn1 : x ∈ small1 ++ large1 := (hmem1 x).2 (Or.inl hxk)
        have ho : x ∈ st.small ++ st.large := (hmemU x).2 (Or.inr (Or.inl hxk))
        rw [if_pos hn1, if_pos hxk, if_pos hxk.symm, if_neg (Ne.symm hxs), if_neg (Ne.symm hxs)]
        rw [if_pos ho] at old
        rw [hxk] at old ⊢
        linarith
      · have hiff : (x ∈ small1 ++ large1) ↔ (x ∈ st.small ++ st.large) := by
          rw [hmem1, hmemU]; constructor
          · rintro (h | h | h); exact absurd h hxk; tauto; tauto
          · rintro (h | h | h | h); exact absurd h hxs; exact absurd h hxk; tauto; tauto
        rw [if_neg hxk, if_neg (Ne.symm hxs), if_neg (Ne.symm hxs), if_neg (Ne.symm hxk)]
        by_cases hm : x ∈ st.small ++ st.large
        · rw [if_pos (hiff.2 hm)]; rw [if_pos hm] at old; linarith
        · rw [if_neg (fun h => hm (hiff.1 h))]; rw [if_neg hm] at old; linarith
  · intro i hi
    have his : i ≠ s := by
      rcases (hmem1 i).1 hi with h | h | h
      · rw [h]; exact Ne.symm hsk
      · exact fun e => hsS (e ▸ h)
      · exact fun e => hsL (e ▸ h)
    show (st.thr.set s _).getD i 0 = 0 ∧ (st.al.set s k).getD i 0 = i
    rw [gt, ga, if_neg his, if_neg his]
    exact hI.unf i ((hmemU i).2 (by rcases (hmem1 i).1 hi with h | h | h <;> tauto))
  · intro i hi hni
    show 0 ≤ (st.thr.set s _).getD i 0 ∧ (st.thr.set s _).getD i 0 < C96 ∧ (st.al.set s k).getD i 0 < 256 ∧
      (0 < (st.thr.set s _).getD i 0 → 0 < n0.getD i 0) ∧ 0 < n0.getD ((st.al.set s k).getD i 0) 0
    rw [gt, ga]
    by_cases his : i = s
    · rw [if_pos his, if_pos his, his]
      refine ⟨hsm.1, hsm.2, hk256, fun h => lt_of_lt_of_le h (hI.le_n0 s hs256), ?_⟩
      exact lt_of_lt_of_le (lt_of_lt_of_le hC hkl) (hI.le_n0 k hk256)
    · rw [if_neg his, if_neg his]
      have : i ∉ st.small ++ st.large := by
        rw [hmemU]; rintro (h | h | h | h)
        · exact his h
        · exact hni ((hmem1 i).2 (Or.inl h))
        · exact hni ((hmem1 i).2 (Or.inr (Or.inl h)))
        · exact hni ((hmem1 i).2 (Or.inr (Or.inr h)))
      exact hI.fin i hi this
  · intro i hi
    show (st.n.set k _).getD i 0 ≤ n0.getD i 0
    rw [gn]
    split_ifs with h
    · rw [h]; have := hI.le_n0 k hk256; linarith [hsm.2]
    · exact hI.le_n0 i hi

theorem tableLoop_done {st : TState} (hs : st.small = []) : tableLoop st = some st := by
  obtain ⟨n, thr, al, small, large⟩ := st
  obtain rfl : small = [] := hs
  rw [tableLoop]

theorem tableLoop_pass {st : TState} {s k : ℕ} {small large : List ℕ} (hs : st.small = s :: small) (hk : st.large = k :: large) :
    tableLoop st =
      if st.n.getD k 0 - (C96 - st.n.getD s 0) < C96 then
        tableLoop ⟨st.n.set k (st.n.getD k 0 - (C96 - st.n.getD s 0)), st.thr.set s (st.n.getD s 0), st.al.set s k, k :: small, large⟩
      else
        tableLoop ⟨st.n.set k (st.n.getD k 0 - (C96 - st.n.getD s 0)), st.thr.set s (st.n.getD s 0), st.al.set s k, small, k :: large⟩ := by
  obtain ⟨n, thr, al, sm, la⟩ := st
  obtain rfl : sm = s :: small := hs
  obtain rfl : la = k :: large := hk
  rw [tableLoop]

theorem loop_spec (n0 : List ℤ) (st : TState) (hI : Inv n0 st) :
    ∃ st', tableLoop st = some st' ∧ Inv n0 st' ∧ st'.small = [] := by
  induction hm : st.small.length + st.large.length using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    rcases hs : st.small with _ | ⟨s, small'⟩
    · exact ⟨st, tableLoop_done hs, hI, hs⟩
    · rcases hk : st.large with _ | ⟨k, large'⟩
      · exfalso
        have h1 := hI.sumU
        rw [hs, hk, List.append_nil] at h1
        have h2 := sum_lt_of_lt (s :: small') (fun i => st.n.getD i 0) C96 (by simp)
          (fun i hi => (hI.small_lt i (by rw [hs]; exact hi)).2)
        linarith
      · rw [hs, hk, List.length_cons, List.length_cons] at hm
        rw [tableLoop_pass hs hk]
        by_cases hc : st.n.getD k 0 - (C96 - st.n.getD s 0) < C96
        · rw [if_pos hc]
          exact ih _ (by show (k :: small').length + large'.length < m; rw [List.length_cons]; omega) _
            (inv_step hI hs hk (k :: small') large' (Or.inl ⟨rfl, rfl, hc⟩)) rfl
        · rw [if_neg hc]
          exact ih _ (by show small'.length + (k :: large').length < m; rw [List.length_cons]; omega) _
            (inv_step hI hs hk small' (k :: large') (Or.inr ⟨rfl, rfl, hc⟩)) rfl

theorem getD_replicate_zero (n i : ℕ) : (List.replicate n (0 : ℤ)).getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split_ifs <;> rfl

theorem getD_range_self (n i : ℕ) (h : i < n) : (List.range n).getD i 0 = i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_range h]; rfl

theorem map_getD_range (l : List ℤ) : (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]; rfl

theorem inv_init (n0 : List ℤ) (h : WeightsOK n0) : Inv n0 (initState n0) := by
  obtain ⟨hlen, hnn, hsum⟩ := h
  dsimp only [initState]
  have hperm : List.Perm
      (((List.range 256).filter fun i => decide (n0.getD i 0 < C96)).reverse ++
        ((List.range 256).filter fun i => !decide (n0.getD i 0 < C96)).reverse) (List.range 256) :=
    ((List.reverse_perm _).append (List.reverse_perm _)).trans
      (List.filter_append_perm (fun i => decide (n0.getD i 0 < C96)) _)
  have hmem : ∀ i, i ∈ ((List.range 256).filter fun i => decide (n0.getD i 0 < C96)).reverse ++
        ((List.range 256).filter fun i => !decide (n0.getD i 0 < C96)).reverse ↔ i < 256 := by
    intro i; rw [hperm.mem_iff]; simp
  have hC := C96_pos
  refine
    { len_n := hlen
      len_thr := by dsimp only; exact List.length_replicate
      len_al := by dsimp only; exact List.length_range
      lt := fun i hi => (hmem i).1 hi
      nodup := hperm.nodup_iff.2 List.nodup_range
      small_lt := ?_, large_ge := ?_, sumU := ?_, mass := ?_, unf := ?_, fin := ?_
      le_n0 := fun i _ => le_refl _ }
  · intro i hi
    have hi' := List.mem_reverse.1 hi
    rw [List.mem_filter] at hi'
    exact ⟨hnn i (List.mem_range.1 hi'.1), by simpa using hi'.2⟩
  · intro i hi
    have hi' := List.mem_reverse.1 hi
    rw [List.mem_filter] at hi'
    simpa using hi'.2
  · rw [(hperm.map _).sum_eq, hperm.length_eq]
    rw [← hlen, map_getD_range, hsum, hlen, List.length_range]; unfold C96; norm_num
  · intro k hk
    have hm : aliasMass (List.replicate 256 0) (List.range 256) k = C96 := by
      rw [aliasMass_eq, Finset.sum_eq_single k]
      · unfold contrib
        rw [getD_range_self _ _ hk, getD_replicate_zero]; simp
      · intro i hi hik
        unfold contrib
        rw [getD_range_self _ _ (Finset.mem_range.1 hi), getD_replicate_zero]; simp [hik]
      · intro h; exact absurd (Finset.mem_range.2 hk) h
    rw [hm, if_pos ((hmem k).2 hk)]
    ring
  · intro i hi
    dsimp only
    exact ⟨getD_replicate_zero _ _, getD_range_self _ _ ((hmem i).1 hi)⟩
  · intro i hi hni
    exact absurd ((hmem i).2 hi) hni

theorem alias_exact (n : List ℤ) (h : WeightsOK n) : AliasExact n := by
  have hI := inv_init n h
  obtain ⟨st, h1, h2, h3⟩ := loop_spec n (initState n) hI
  have hC := C96_pos
  have hU : st.small ++ st.large = st.large := by rw [h3]; rfl
  have heq : ∀ i ∈ st.large, st.n.getD i 0 = C96 := by
    have := h2.sumU; rw [hU] at this
    exact eq_of_sum_eq st.large _ C96 this h2.large_ge
  refine ⟨st.thr, st.al, by simp [tableOf, h1], h2.len_thr, h2.len_al, ?_, ?_, ?_⟩
  · intro i hi
    by_cases hm : i ∈ st.small ++ st.large
    · obtain ⟨e1, e2⟩ := h2.unf i hm
      rw [e1, e2]; exact ⟨le_refl _, hC, hi⟩
    · obtain ⟨a, b, c, -, -⟩ := h2.fin i hi hm; exact ⟨a, b, c⟩
  · intro k hk
    have := h2.mass k hk
    by_cases hm : k ∈ st.small ++ st.large
    · rw [if_pos hm, heq k (hU ▸ hm), sub_self, add_zero] at this; exact this
    · rw [if_neg hm, add_zero] at this; exact this
  · intro i hi
    by_cases hm : i ∈ st.small ++ st.large
    · obtain ⟨e1, e2⟩ := h2.unf i hm
      rw [e1, e2]
      refine ⟨fun h => absurd h (lt_irrefl 0), fun _ => ?_⟩
      have := h2.le_n0 i hi
      rw [heq i (hU ▸ hm)] at this
      linarith
    · obtain ⟨-, -, -, d, e⟩ := h2.fin i hi hm; exact ⟨d, fun _ => e⟩

theorem sum_split_threshold (t x y : ℤ) (h0 : 0 ≤ t) (h1 : t ≤ 2 ^ 96) :
    ∑ u ∈ Finset.range (2 ^ 96), (if (u : ℤ) < t then x else y) = x * t + y * (2 ^ 96 - t) := by
  obtain ⟨T, rfl⟩ : ∃ T : ℕ, t = T := ⟨t.toNat, (Int.toNat_of_nonneg h0).symm⟩
  have hT : T ≤ 2 ^ 96 := by exact_mod_cast h1
  rw [← Finset.sum_range_add_sum_Ico _ hT]
  have e1 : ∑ u ∈ Finset.range T, (if (u : ℤ) < T then x else y) = ∑ u ∈ Finset.range T, x :=
    Finset.sum_congr rfl (fun u hu => by rw [if_pos (by exact_mod_cast Finset.mem_range.1 hu)])
  have e2 : ∑ u ∈ Finset.Ico T (2 ^ 96), (if (u : ℤ) < T then x else y) = ∑ u ∈ Finset.Ico T (2 ^ 96), y :=
    Finset.sum_congr rfl (fun u hu => by
      rw [if_neg (by have := (Finset.mem_Ico.1 hu).1; exact_mod_cast not_lt.2 this)])
  rw [e1, e2, Finset.sum_const, Finset.sum_const, Finset.card_range, Nat.card_Ico, nsmul_eq_mul,
    nsmul_eq_mul, Nat.cast_sub hT]
  push_cast
  ring

theorem mag_law {n thr : List ℤ} {al : List ℕ} (h : WeightsOK n) (ht : tableOf n = some (thr, al))
    (B : Blk) (hB1 : B.thr = thr) (hB2 : B.al = al) : MagLaw B n := by
  obtain ⟨thr', al', ht', -, -, hb, hm, -⟩ := alias_exact n h
  rw [ht] at ht'
  obtain ⟨e1, e2⟩ : thr = thr' ∧ al = al' := by simpa using ht'
  subst e1 e2
  intro k hk
  rw [← hm k hk, aliasMass_eq, Finset.card_filter, Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [Nat.cast_sum]
  have hi' := Finset.mem_range.1 hi
  obtain ⟨t0, t1, -⟩ := hb i hi'
  have hmag : ∀ u, magOf B i (u / 2 ^ 60) (u % 2 ^ 60) =
      if (u : ℤ) < thr.getD i 0 then i else al.getD i 0 := by
    intro u; unfold magOf; rw [Nat.div_add_mod', hB1, hB2]
  have : ∀ u, (((if magOf B i (u / 2 ^ 60) (u % 2 ^ 60) = k then 1 else 0 : ℕ) : ℤ)) =
      if (u : ℤ) < thr.getD i 0 then (if i = k then 1 else 0) else (if al.getD i 0 = k then 1 else 0) := by
    intro u; rw [hmag]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl (fun u _ => this u),
    sum_split_threshold _ _ _ t0 (by unfold C96 at t1; exact t1.le)]
  unfold contrib C96
  split_ifs <;> ring

theorem mag_law_blk (num den : ℕ) (h : WeightsOK (weights num den)) :
    MagLaw (blk num den) (weights num den) := by
  obtain ⟨thr, al, ht, -⟩ := alias_exact _ h
  exact mag_law h ht (blk num den) (by unfold blk; dsimp only; rw [ht, Option.getD_some])
    (by unfold blk; dsimp only; rw [ht, Option.getD_some])

def weightsOKb (n : List ℤ) : Bool :=
  n.length == 256 && (List.range 256).all (fun i => decide (0 ≤ n.getD i 0)) && n.sum == 2 ^ 104

theorem weightsOK_of_b {n : List ℤ} (h : weightsOKb n = true) : WeightsOK n := by
  simp only [weightsOKb, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact ⟨h.1.1, fun i hi => h.1.2 i hi, h.2⟩

theorem weightsOK_4096 : WeightsOK (weights 4096 1) := weightsOK_of_b (by decide +kernel)

theorem weightsOK_64 : WeightsOK (weights 64 1) := weightsOK_of_b (by decide +kernel)

theorem aliasExact_nonneg {n : List ℤ} (h : AliasExact n) : ∀ k < 256, 0 ≤ n.getD k 0 := by
  obtain ⟨thr, al, -, -, -, hb, hm, -⟩ := h
  intro k hk
  rw [← hm k hk, aliasMass_eq]
  refine Finset.sum_nonneg (fun i hi => ?_)
  obtain ⟨t0, t1, -⟩ := hb i (Finset.mem_range.1 hi)
  unfold contrib
  split_ifs <;> linarith

theorem control_negative :
    ¬ AliasExact ((-1 : ℤ) :: (2 ^ 96 + 1) :: List.replicate 254 (2 ^ 96)) := by
  intro h
  have := aliasExact_nonneg h 0 (by norm_num)
  rw [List.getD_cons_zero] at this
  norm_num at this

theorem control_sum : tableOf (List.replicate 256 0) = none := by decide +kernel

theorem control_sum' : ¬ AliasExact (List.replicate 256 0) := by
  rintro ⟨thr, al, h, -⟩
  rw [control_sum] at h
  exact absurd h.symm (Option.some_ne_none _)

end Rime.Lemmas.Sampler
