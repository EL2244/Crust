import Refine.RangeKeys.Proof.Game.Decodes
import Refine.RangeKeys.Proof.Sort
/-! # Whom the coordinator names, and what the name of a session fixes -/
noncomputable section
namespace Refine.RangeKeys.Bridge
open Common Rust Spec Classical Function Polynomial

theorem get_mem' {α : Type} [Inhabited α] {l : List α} {j : ℕ} (h : j < l.length) : l[j]! ∈ l := by
  rw [getElem!_pos l j h]; exact List.getElem_mem h
theorem pick_filter {α : Type} [Inhabited α] (l : List α) (P : α → Bool) :
    pick l ((List.range l.length).filter fun k => P l[k]!) = l.filter P := by
  conv_rhs => rw [← List.map_id l, map_eq_range l id, List.filter_map]
  rfl
/-- Two polynomials of degree f that meet at f + 1 of the points are one. -/
theorem one_curve {x : Vals} (hd : x.Nodup) {f : ℕ} {L P : Fq[X]} (hL : L.natDegree ≤ f) (hP : P.natDegree ≤ f) {K : List ℕ}
    (nd : K.Sublist (List.range x.length)) (good : ℕ → Prop) [DecidablePred good] (h1 : 2 * f + 1 ≤ K.length)
    (h2 : ((List.range x.length).filter (¬ good ·)).length ≤ f) (h : ∀ j ∈ K, good j → L.eval x[j]! = P.eval x[j]!) : L = P := by
  have s := split_length K good
  have u := (nd.filter (¬ good ·)).length_le
  exact sub_eq_zero.1 (many_roots hd ((List.nodup_range.sublist nd).filter (good ·))
    (fun j hj => List.mem_range.1 (nd.subset (List.mem_of_mem_filter hj)))
    (((natDegree_sub_le _ _).trans (max_le hL hP)).trans_lt (by omega)) fun j hj => by
      rw [eval_sub, h j (List.mem_of_mem_filter hj) (of_decide_eq_true (List.mem_filter.1 hj).2), sub_self])
/-- With at most f points off p, the decoder finds the points on p or nothing. -/
theorem agreeing_only {x y : Vals} {f : ℕ} (hd : x.Nodup) {p : Fq[X]} (hp : p.natDegree ≤ f)
    (h2 : ((List.range x.length).filter fun j => ¬ p.eval x[j]! = y[j]!).length ≤ f) {S : List ℕ} (h : agreeing x y f = some S) :
    S = (List.range x.length).filter fun j => p.eval x[j]! = y[j]! := by
  have many := (agreeing_some h).2.2
  have n := (agreeing_sublist h).length_le
  rw [List.length_range] at n
  obtain ⟨L, hL, e⟩ : ∃ L : Fq[X], L.natDegree ≤ f ∧ S = (List.range x.length).filter fun j => L.eval x[j]! = y[j]! := by
    have a := off_roots x y f ((x.length - f - 1) / 2) hd
    simp only [agreeing] at h
    split_ifs at h <;> cases h
    · obtain ⟨L, l1, -, l3⟩ := onCurve_eq y hd (List.nodup_range.filter fun j =>
        evaluate (locator x y f ((x.length - f - 1) / 2)) x[j]! ≠ 0) (fun j hj => List.mem_range.1 (List.mem_of_mem_filter hj))
        (f := f) (by omega)
      exact ⟨L, l1, l3⟩
    · obtain ⟨L, l1, -, l3⟩ := onCurve_eq y hd (List.nodup_range (n := x.length)) (fun j => List.mem_range.1) (f := f) (by simp; omega)
      exact ⟨L, l1, l3⟩
  rw [e, one_curve hd hL hp (e ▸ List.filter_sublist) (fun j => p.eval x[j]! = y[j]!) many h2 fun j hj c =>
    (of_decide_eq_true (List.mem_filter.1 (e ▸ hj)).2).trans c.symm]
theorem sift_keeps {x : Vals} (hd : x.Nodup) {rows : List Vals} {f : ℕ} {w : Vals} {P : Fq[X]} (hP : P.natDegree ≤ f) {S K : List ℕ}
    (hS : S.Sublist (List.range x.length)) (good : ℕ → Prop) (hg : ∀ j < x.length, good j → P.eval x[j]! = Spec.inner rows[j]! w)
    (h2 : ((List.range x.length).filter (¬ good ·)).length ≤ f) (h : sift x rows f w S = some K) : ∀ j ∈ S, good j → j ∈ K := by
  obtain ⟨A, hA, rfl⟩ := Option.map_eq_some_iff.1 h
  have hin : ∀ j ∈ S, j < x.length := fun j hj => List.mem_range.1 (hS.subset hj)
  have at' : ∀ k < S.length, (P.eval (pick x S)[k]! = ((pick rows S).map (Spec.inner · w))[k]!) =
      (P.eval x[S[k]!]! = Spec.inner rows[S[k]!]! w) := fun k hk => by
    rw [pick_at _ _ hk, getElem!_pos (List.map _ _) k (by simpa using hk), List.getElem_map,
      ← getElem!_pos (pick rows S) k (by simpa using hk), pick_at _ _ hk]
  have few : ((List.range S.length).filter fun k => ¬ P.eval x[S[k]!]! = Spec.inner rows[S[k]!]! w).length ≤ f := by
    rw [← pick_length S, pick_filter S fun j => ¬ P.eval x[j]! = Spec.inner rows[j]! w]
    refine le_trans (List.Sublist.length_le ?_) h2
    refine .trans (List.monotone_filter_right (q := fun j => j < x.length → ¬ good j) _ fun j hj => ?_) ?_
    · exact decide_eq_true fun c k => of_decide_eq_true hj (hg j c k)
    · rw [List.filter_congr (q := fun j => ¬ good j) fun j hj => by simp [hin j hj]]
      exact hS.filter _
  have nd : (pick x S).Nodup := (List.nodup_range.sublist hS).map_on fun i hi j hj e => get_inj hd (hin i hi) (hin j hj) e
  rw [agreeing_only nd hP (by
      rw [pick_length, List.filter_congr (q := fun k => ¬ P.eval x[S[k]!]! = Spec.inner rows[S[k]!]! w) fun k hk =>
        decide_eq_decide.2 (by rw [at' k (List.mem_range.1 hk)])]
      exact few) hA, pick_length, List.filter_congr (q := fun k => P.eval x[S[k]!]! = Spec.inner rows[S[k]!]! w) fun k hk =>
      decide_eq_decide.2 (by rw [at' k (List.mem_range.1 hk)]),
    pick_filter S fun j => P.eval x[j]! = Spec.inner rows[j]! w]
  exact fun j hj c => List.mem_filter.2 ⟨hj, decide_eq_true (hg j (hin j hj) c)⟩

section
variable {x : List ℕ} {rows : List Vals} {f len : ℕ} {p : ℕ → Fq[X]} {good : ℕ → Prop} (hx : Refine.Nilas.Rising 128 x)
  (hp : ∀ k, (p k).natDegree ≤ f) (hg : ∀ j < x.length, good j → rows[j]! = valuesAt p len x[j]!)
  (few : ((List.range x.length).filter (¬ good ·)).length ≤ f)
theorem valuesAt_length (z : ℕ) : (valuesAt p len z).length = len := by simp [valuesAt]
include hx
theorem points_nodup : (points x).Nodup := small_nodup (hx.1.imp Nat.ne_of_lt) fun a ha => (hx.2 a ha).2
theorem picked_nodup {t : List ℕ} (ht : t.Sublist (List.range x.length)) : (pick (points x) t).Nodup :=
  (List.nodup_range.sublist ht).map_on fun i hi j hj e => get_inj (points_nodup hx)
    (by simpa [points] using ht.subset hi) (by simpa [points] using ht.subset hj) e
include hp hg
/-- True rows at f + 1 places give the true values at each point. -/
theorem blend_true {t : List ℕ} (ht : t.Sublist (List.range x.length)) (tl : t.length = f + 1) (h : ∀ j ∈ t, good j) (z : ℕ) :
    blend (pick rows t) (lagrange (pick (points x) t) z) 0 len = valuesAt p len z := by
  refine List.map_congr_left fun k hk => ?_
  rw [← lagrange_eval (picked_nodup hx ht) (n := f) (by rw [pick_length, tl]) (hp k), lagrange_length, pick_length, tl]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj := (Finset.mem_range.1 hj).trans_eq tl.symm
  have m : t[j]! ∈ t := get_mem' hj
  rw [pick_at _ _ hj, pick_at _ _ hj, hg _ (List.mem_range.1 (ht.subset m)) (h _ m), Nat.zero_add, valuesAt,
    range_map_get _ (List.mem_range.1 hk), points_get]
include few
/-- Decoding names no true sender, whatever the weights. -/
theorem robust_names {w v : Vals} {liars : List ℕ} (h : robust x rows f w = some (v, liars)) :
    ∀ j < x.length, good j → x[j]! ∉ liars := by
  have xl : (points x).length = x.length := by simp [points]
  let P (u : Vals) : Fq[X] := ∑ k ∈ Finset.range len, C u[k]! * p k
  have deg : ∀ u, (P u).natDegree ≤ f := fun u =>
    natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_C_mul_le ..).trans (hp k)
  have ev : ∀ u, ∀ j < (points x).length, good j → (P u).eval (points x)[j]! = Spec.inner rows[j]! u := fun u j hj c => by
    simp only [hg j (xl ▸ hj) c, P, eval_finsetSum, eval_mul, eval_C, Spec.inner, valuesAt, List.length_map, List.length_range,
      points_get]
    exact Finset.sum_congr rfl fun k hk => by rw [range_map_get _ (Finset.mem_range.1 hk), mul_comm]
  simp only [robust, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨K, h1, K', h2, -, rfl⟩ := h
  intro j hj c m
  have k1 := sift_keeps (points_nodup hx) (deg _) (by rw [xl]) good (ev _) (xl ▸ few) h1 j (List.mem_range.2 hj) c
  have k2 := sift_keeps (points_nodup hx) (deg _) (xl ▸ (sift_some h1).1) good (ev _) (xl ▸ few) h2 j k1 c
  obtain ⟨i, hi, e⟩ := List.mem_map.1 m
  rw [List.mem_filter, List.mem_range] at hi
  have := get_inj (points_nodup hx) (xl ▸ hi.1) (xl ▸ hj) (by rw [points_get, points_get, e])
  exact of_decide_eq_true hi.2 (this ▸ k2)
/-- Values that pass the test place by place are true. -/
theorem placewise_true {named : List ℕ} {v : Vals} (hl : ∀ j < x.length, rows[j]!.length = len) (lv : v.length = len)
    (h : Placewise x rows f named v) : v = valuesAt p len 0 := by
  obtain ⟨many, h0, h1⟩ := h
  generalize hK : (List.range x.length).filter (x[·]! ∉ named) = K at many h0 h1
  have sub : K.Sublist (List.range x.length) := hK ▸ List.filter_sublist
  have tl : (K.take (f + 1)).length = f + 1 := by rw [List.length_take]; omega
  have xl : (points x).length = x.length := by simp [points]
  refine list_ext! (by rw [lv, valuesAt_length]) fun k hk => ?_
  rw [lv] at hk
  obtain ⟨L, l1, l2, l3⟩ := interpolant (pick (points x) (K.take (f + 1)))
    ((List.range (f + 1)).map fun i => ((pick rows (K.take (f + 1)))[i]!)[k]!) (picked_nodup hx ((List.take_sublist ..).trans sub)) f
    (by rw [pick_length, tl])
  have onL : ∀ (z : Fq) (row : Vals), row.length = len →
      blend (pick rows (K.take (f + 1))) (lagrange (pick (points x) (K.take (f + 1))) z) 0 row.length = row → L.eval z = row[k]! :=
    fun z row n e => by
      rw [← e, n, blend_get _ _ _ hk, ← l3, Spec.inner, lagrange_length, pick_length, tl]
      exact Finset.sum_congr rfl fun i hi => by rw [range_map_get _ (Finset.mem_range.1 hi), Nat.zero_add]
  have : L = p k := one_curve (points_nodup hx) l1 (hp k) (xl ▸ sub) good many (xl ▸ few) fun j hj c => by
    have jx := List.mem_range.1 (sub.subset hj)
    have e : L.eval (points x)[j]! = (rows[j]!)[k]! := by
      rw [← List.take_append_drop (f + 1) K, List.mem_append] at hj
      rcases hj with hj | hj
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hj
        have := l2 i (tl ▸ hi)
        rwa [range_map_get _ (tl ▸ hi), pick_get _ _ hi, pick_get _ _ hi] at this
      · rw [points_get]; exact onL _ _ (hl j jx) (h1 j hj)
    rw [e, hg j jx c, valuesAt, range_map_get _ hk, points_get]
  rw [← onL _ v lv h0, this, valuesAt, range_map_get _ hk]
end

theorem vectors_facts {g : Group} (hg : g.Ok) (rs : List Bytes) (len : ℕ) : let v := vectors g rs len
    Refine.Nilas.Rising 128 v.1 ∧ v.2.length = v.1.length ∧ ∀ r ∈ v.2, r.length = len := by
  let F (l : ℕ) : Option (ℕ × Vals) := if l ≤ rs.length then (unpack rs[l - 1]! len).toOption.map (l, ·) else none
  have f : ∀ l, ∀ e ∈ F l, e.1 = l ∧ e.2.length = len := fun l e he => by
    simp only [F, Option.mem_def, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at he
    obtain ⟨-, r, hr, rfl⟩ := he
    unfold unpack at hr
    split at hr <;> cases hr
    exact ⟨rfl, by simp⟩
  have m : ∀ e ∈ g.parties.filterMap F, e.1 ∈ g.parties ∧ e.2.length = len := fun e he => by
    obtain ⟨l, hl, k⟩ := List.mem_filterMap.1 he
    exact ⟨(f l e k).1 ▸ hl, (f l e k).2⟩
  simp only [vectors, List.unzip_eq_map, List.length_map, List.forall_mem_map, true_and]
  refine ⟨⟨List.pairwise_map.2 ((List.pairwise_lt_range' 1).filterMap F fun a b h c hc d hd => ?_), fun a ha => ?_⟩,
    fun e he => (m e he).2⟩
  · rwa [(f a c hc).1, (f b d hd).1]
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    have := List.mem_range'_1.1 (m e he).1
    have := (group_sizes hg).2.1
    omega

/-- What decoding gives beside at most f false vectors. -/
theorem beside {g : Group} (hg : g.Ok) {rs : List Bytes} {len : ℕ} {p : ℕ → Fq[X]} {H : Set ℕ} (h : Beside g rs len p H) {w : Vals}
    (hw : w.length = 2 * len) : let v := vectors g rs len
    (∀ u liars, robust v.1 v.2 g.f w = some (u, liars) → (∀ l ∈ liars, l ∉ H) ∧ (Placewise v.1 v.2 g.f liars u → u = valuesAt p len 0)) ∧
    (Seen g rs len p H w → robust v.1 v.2 g.f w = some (valuesAt p len 0, v.1.filter (· ∉ H)) ∧
      Placewise v.1 v.2 g.f (v.1.filter (· ∉ H)) (valuesAt p len 0)) := by
  obtain ⟨hx, hl, hr⟩ := vectors_facts hg rs len
  obtain ⟨hp, h1, h2⟩ := h
  unfold Seen
  generalize vectors g rs len = v at *
  obtain ⟨x, rows⟩ := v
  dsimp only at *
  have zip : ∀ j < x.length, (x[j]!, rows[j]!) ∈ x.zip rows := fun j hj => by
    rw [getElem!_pos x j hj, getElem!_pos rows j (hl ▸ hj), ← List.getElem_zip (h := by simp [hl, hj])]
    exact List.getElem_mem _
  have hg' : ∀ j < x.length, x[j]! ∈ H → rows[j]! = valuesAt p len x[j]! := fun j hj => h1 _ (zip j hj)
  have out := pick_filter x (· ∉ H)
  have few : ((List.range x.length).filter (x[·]! ∉ H)).length ≤ g.f := by rwa [← pick_length x, out]
  refine ⟨fun u liars e => ⟨fun l hl' c => ?_, placewise_true hx hp hg' few (fun j hj => hr _ (get_mem' (hl ▸ hj))) ?_⟩,
    fun ⟨s1, s2⟩ => ?_⟩
  · have k := robust_names hx hp hg' few e
    simp only [robust, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨K, a, K', b, -, rfl⟩ := e
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (id hl')
    exact k j (List.mem_range.1 (List.mem_of_mem_filter hj)) c hl'
  · simp only [robust, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨K, a, K', b, rfl, -⟩ := e
    have k := (sift_some b).2
    have t : 0 < (K'.take (g.f + 1)).length := by rw [List.length_take]; omega
    rw [atZero, blend_length, pick_at _ _ t]
    exact hr _ (get_mem' (hl ▸ List.mem_range.1 ((sift_some a).1.subset ((sift_some b).1.subset (List.mem_of_mem_take (get_mem' t))))))
  let G := (List.range x.length).filter (x[·]! ∈ H)
  have lG : G.length = (x.filter (· ∈ H)).length := by rw [← pick_length x, pick_filter x (· ∈ H)]
  have mG : ∀ j, j ∈ G ↔ j < x.length ∧ x[j]! ∈ H := fun j => by simp [G]
  have cG : G.toFinset.card = G.length := List.toFinset_card_of_nodup (List.nodup_range.filter _)
  have sp := split_length x (· ∈ H)
  obtain ⟨u, liars, a, -, b⟩ := decodes x rows g.f len w p G.toFinset hx hl hr hw hp (fun j hj => ((mG j).1 (List.mem_toFinset.1 hj)).1)
    (by omega) (by omega) fun j hj => hg' j ((mG j).1 (List.mem_toFinset.1 hj)).1 ((mG j).1 (List.mem_toFinset.1 hj)).2
  obtain ⟨b1, b2⟩ := b fun j hj c => s2 _ (zip j hj) fun k => c (List.mem_toFinset.2 ((mG j).2 ⟨hj, k⟩))
  rw [List.filter_congr (q := (x[·]! ∉ H)) fun j hj => by simp [mG, List.mem_range.1 hj], out] at b2
  refine ⟨by rw [a, b1, b2, valuesAt, Nat.cast_zero], ?_⟩
  have e : (List.range x.length).filter (x[·]! ∉ x.filter (· ∉ H)) = G :=
    List.filter_congr fun j hj => decide_eq_decide.2 (by
      rw [List.mem_filter, and_iff_right (get_mem' (List.mem_range.1 hj)), decide_eq_true_eq, not_not])
  have bt := blend_true hx hp hg' ((List.take_sublist (g.f + 1) G).trans List.filter_sublist) (by rw [List.length_take]; omega)
    fun j hj => ((mG j).1 (List.mem_of_mem_take hj)).2
  simp only [Placewise, e]
  refine ⟨by omega, by rw [valuesAt_length, bt], fun j hj => ?_⟩
  obtain ⟨c, d⟩ := (mG j).1 (List.mem_of_mem_drop hj)
  rw [hg' j c d, valuesAt_length, bt]

variable {O : Oracles} {g : Group} (hg : g.Ok) (rs : List Bytes) (seed : Bytes)
include hg
/-- Below 2f + 1 vectors, all true, the first f + 1 give the shared values. -/
theorem calm {x : Spec.Counted} {lots : List (ℕ × ℕ)} {p : ℕ → Fq[X]} {H : Set ℕ} (h : Beside g rs (17 * (g.f + 1)) p H)
    (all : ∀ l ∈ (vectors g rs (17 * (g.f + 1))).1, l ∈ H) (n : g.f + 1 ≤ (vectors g rs (17 * (g.f + 1))).1.length)
    (c : ¬ 2 * g.f + 1 ≤ (vectors g rs (17 * (g.f + 1))).1.length)
    (ok : x.falseOpening O g lots (seedBytes (valuesAt p (17 * (g.f + 1)) 0)) = none) :
    x.openings O g lots rs seed = (.ok (seedBytes (valuesAt p (17 * (g.f + 1)) 0)), []) := by
  obtain ⟨hx, hl, hr⟩ := vectors_facts hg rs (17 * (g.f + 1))
  obtain ⟨hp, h1, -⟩ := h
  simp only [Counted.openings]
  generalize vectors g rs (17 * (g.f + 1)) = v at *
  obtain ⟨s, rows⟩ := v
  dsimp only at *
  have none' : robust s rows g.f (own O seed (2 * 17 * (g.f + 1))) = none := Option.eq_none_iff_forall_ne_some.2 fun y k => by
    simp only [robust, bind, Option.bind_eq_some_iff, pure] at k
    obtain ⟨K, a, -⟩ := k
    have := (sift_some a).2
    have := (sift_some a).1.length_le
    simp at this; omega
  have zip : ∀ j < s.length, (s[j]!, rows[j]!) ∈ s.zip rows := fun j hj => by
    rw [getElem!_pos s j hj, getElem!_pos rows j (hl ▸ hj), ← List.getElem_zip (h := by simp [hl, hj])]
    exact List.getElem_mem _
  have bt := blend_true (good := fun _ => True) hx hp (fun j hj _ => h1 _ (zip j hj) (all _ (get_mem' hj)))
    (t := List.range (g.f + 1)) (List.range_sublist.2 n) List.length_range (fun _ _ => trivial) 0
  have pk : pick (points s) (List.range (g.f + 1)) = (points s).take (g.f + 1) :=
    (take_eq_range _ (by simpa [points] using n)).symm
  have e : atZero (points s) rows (g.f + 1) = valuesAt p (17 * (g.f + 1)) 0 := by
    rw [← bt, pk, atZero, hr _ (get_mem' (by omega)), Nat.cast_zero]
    refine List.map_congr_left fun k _ => Finset.sum_congr rfl fun j hj => ?_
    rw [lagrange_length] at hj
    have hj : j < g.f + 1 := (Finset.mem_range.1 hj).trans_le (by simp)
    rw [pick_at _ _ (by simpa using hj)]
    simp [hj]
  simp only [none', Counted.quick, e, ok, n, and_self, if_true]

theorem openingsBlame (x : Spec.Counted) : OpeningsBlame O g x rs seed := fun lots p H => by
  intro len y S ops bad h
  obtain ⟨a, b⟩ := beside hg h (w := own O seed (2 * len)) (by simp [own, vals])
  have e : 2 * 17 * (g.f + 1) = 2 * len := by omega
  have seen : Seen g rs len p H (own O seed (2 * len)) → y = (bad.elim (.ok ops) (.error <| .badLot ·), S.filter (· ∉ H)) := fun s => by
    simp only [y, Counted.openings, e, show vectors g rs (17 * (g.f + 1)) = vectors g rs len from rfl, (b s).1, (b s).2, if_true]
    show (match bad with | none => _ | some i => _) = _
    cases bad <;> rfl
  refine ⟨?_, fun i => ?_, seen, fun all n ok => ?_⟩
  · simp only [y, Counted.openings, e]
    split
    · nofun
    · split <;> exact (a _ _ ‹_›).1
  · simp only [y, Counted.openings, e]
    split
    · unfold Counted.quick; dsimp only; split <;> nofun
    · rename_i u liars r
      split
      · nofun
      · rename_i k hk
        split
        · rintro ⟨⟩; rwa [(a _ _ r).2 ‹_›] at hk
        · nofun
  by_cases c : 2 * g.f + 1 ≤ S.length
  · rw [seen ⟨by rwa [List.filter_eq_self.2 fun l hl => decide_eq_true (all l hl)],
      fun z hz k => absurd (all _ (List.of_mem_zip hz).1) k⟩, ok, List.filter_eq_nil_iff.2 fun l hl => by simpa using all l hl]
    rfl
  · exact calm hg rs seed h all n c ok

theorem planBlames (x : Spec.Counted) : PlanBlames O g x rs seed := fun p H => by
  intro each len Good good bad r named _ h
  obtain ⟨a, b⟩ := beside hg h (w := (own O seed (2 * len + g.n)).take (2 * len)) (by simp [own, vals])
  have sure : ∀ u liars, robust (vectors g rs len).1 (vectors g rs len).2 g.f ((own O seed (2 * len + g.n)).take (2 * len)) =
      some (u, liars) → let fails := x.dealers.filter fun i => ¬ x.Passes O g i (cut u (each * x.dealers.idxOf i) each)
      ¬ (fails ≠ [] ∧ ¬ Placewise (vectors g rs len).1 (vectors g rs len).2 g.f liars u) →
      ∀ l ∈ liars ++ fails.filter (· ∉ liars), l ∉ H ∨ l ∈ bad := fun u liars e c l hl =>
    (List.mem_append.1 hl).imp ((a _ _ e).1 l) fun m => by
      replace m := List.mem_of_mem_filter m
      have k := (a _ _ e).2 (not_not.1 fun z => c ⟨List.ne_nil_of_mem m, z⟩)
      subst k; exact m
  refine ⟨?_, fun n e => ?_, fun s => ?_⟩
  · simp only [named, r, Counted.plan]
    split
    all_goals rename_i k
    all_goals split at k
    all_goals try cases k
    · split at k
      · cases k
      split at k <;> cases k
      exact sure _ _ ‹_› ‹_›
    · nofun
    · rename_i u liars e
      split at k
      · cases k; exact fun l hl => .inl ((a _ _ e).1 l hl)
      split at k <;> cases k
      exact sure _ _ e ‹_›
  · simp only [r, Counted.plan] at e
    split at e
    · cases e
    rename_i u ls k
    split at e
    · cases e
    rename_i c
    split at e
    swap
    · cases e
    rename_i few
    by_cases z : (x.dealers.filter fun i => ¬ x.Passes O g i (cut u (each * x.dealers.idxOf i) each)) = []
    · rw [List.filter_eq_self.2 fun i hi => by simpa using List.filter_eq_nil_iff.1 z i hi] at few
      exact (List.length_filter_le ..).trans_lt few
    · have k := (a _ _ k).2 (not_not.1 fun n => c ⟨z, n⟩)
      subst k; exact few
  · simp only [named, r, Counted.plan]
    rw [(b s).1]
    dsimp only
    rw [if_neg fun c => c.2 (b s).2]
    by_cases c : good.length < g.f + 1
    · rw [if_pos c]; exact ⟨rfl, rfl⟩
    · have pm := shuffled_perm good (fun j => ((own O seed (2 * len + g.n))[2 * len + j]!).val) le_rfl
      rw [if_neg c]
      exact ⟨rfl, not_lt.1 c, pm, fun i hi => pm.subset (List.mem_of_mem_take (of_decide_eq_true (List.mem_filter.1 hi).2))⟩

theorem combineBlames (x : Key) : CombineBlames O g x rs seed := fun t p H h => by
  obtain ⟨a, b⟩ := beside hg h (w := own O seed 2560) (by simp [own, vals])
  refine ⟨fun σ liars e => ?_, fun s h1 y h2 => ?_⟩
  · simp only [Key.combine] at e
    iterate 3 (split at e; · cases e)
    split at e
    · cases e; nofun
    split at e
    · cases e
    rename_i z ls r
    cases k : x.assemble _ z <;> rw [k] at e <;> cases e
    exact (a _ _ r).1
  have n : ¬ (vectors g rs 1280).1.length < g.f + 1 := by
    have := s.1.trans (List.length_filter_le ..)
    omega
  simp only [Key.combine, h1, show t.found = some y from h2, ne_eq, not_true_eq_false, if_false, if_neg n, (b s).1]
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl
omit hg

theorem blames : Blames := fun _ _ rs seed hg =>
  ⟨fun x => ⟨openingsBlame hg rs seed x, planBlames hg rs seed x⟩, combineBlames hg rs seed⟩

theorem flat_le {a b : List ℕ} (l : a.length = b.length) (ha : ∀ n ∈ a, n < 256 ^ 4) (hb : ∀ n ∈ b, n < 256 ^ 4) {x y : Bytes}
    (e : a.flatMap (le 4) ++ x = b.flatMap (le 4) ++ y) : a = b := by
  induction a generalizing b with
  | nil => exact (List.length_eq_zero_iff.1 l.symm).symm
  | cons n a ih =>
    obtain _ | ⟨m, b⟩ := b
    · cases l
    simp only [List.flatMap_cons, List.append_assoc] at e
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    have := congrArg number e1
    rw [number_le, number_le, Nat.mod_eq_of_lt (ha n (by simp)), Nat.mod_eq_of_lt (hb m (by simp))] at this
    rw [this, ih (Nat.succ.inj l) (fun k hk => ha k (by simp [hk])) (fun k hk => hb k (by simp [hk])) e2]
open Aeneas.Std Refine.Nilas in
theorem fixesRow : FixesRow := fun g g' x x' h h' e => by
  let part (u : Aeneas.Std.Array I32 6#usize) : List ℕ := (List.ofFn (weights u)).map fun x => (x % 2 ^ 32).toNat
  let all (g : Group) := part g.row.s1 ++ part g.row.s2 ++ part g.row.y1 ++ part g.row.y2 ++
    [g.b, g.row.radius.val, g.row.budget.val, 16, 49, 2402]
  have flat : ∀ g : Group, g.rule = 1 :: (all g).flatMap (le 4) := fun g => by
    simp only [Group.rule, all, part, List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.append_assoc, List.cons_append]
  have small : ∀ g : Group, ∀ n ∈ all g, n < 256 ^ 4 := fun g n hn => by
    simp only [all, part, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, Group.b] at hn
    rcases hn with (((⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) | ⟨z, -, rfl⟩) | ⟨z, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl <;> first | omega | scalar_tac
  have len : ∀ u, (part u).length = 6 := fun u => by simp [part]
  have back : ∀ u u', part u = part u' → u = u' := fun u u' k => by
    refine Aeneas.Std.Array.ext _ _ (list_ext! (u.property.trans u'.property.symm) fun m hm => IScalar.eq_of_val_eq ?_)
    have hm : m < 6 := hm.trans_eq u.property
    have := congrArg (·[m]!) k
    simp only [part, List.map_ofFn, ofFn_get _ ⟨m, hm⟩, Function.comp, weights] at this
    generalize u.val[m]! = a at this ⊢
    generalize u'.val[m]! = b at this ⊢
    have := a.hBounds; have := b.hBounds
    scalar_tac
  rw [flat, flat, List.append_assoc, List.append_assoc] at e
  have e := flat_le (by simp [all, len]) (small g) (small g')
    (List.cons.inj (List.append_inj e (by simp [Group.mark, h, h'])).2).2
  simp only [all, List.append_assoc] at e
  obtain ⟨e1, e⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨e2, e⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨e3, e⟩ := List.append_inj e (by rw [len, len])
  obtain ⟨e4, e⟩ := List.append_inj e (by rw [len, len])
  simp only [List.cons.injEq, and_true, Group.b] at e
  exact ⟨back _ _ e1, back _ _ e2, back _ _ e3, back _ _ e4, UScalar.eq_of_val_eq e.1, UScalar.eq_of_val_eq e.2.1,
    UScalar.eq_of_val_eq e.2.2⟩

end Refine.RangeKeys.Bridge
