import Digest.Proof.Plant
import Refine.Digest.Proof.Draws
import Refine.Digest.Proof.Ring

/-! # Matrices: sums, reading a stream and planting -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest


theorem matrix_zero_spec : matrix.KeyMatrix.zero ⦃ m => HoldsMatrix m 0 ⦄ := by
  refine (spec_ok _).2 fun t c => ?_
  have := number_lt t
  have := c.isLt
  rw [Array.repeat_val, getElem!_pos _ _ (by rw [List.length_replicate]; show _ < 36; omega), List.getElem_replicate]
  exact ⟨reduced_zero, poly_zero⟩

theorem matrix_add_spec (m m' : matrix.KeyMatrix) (G G' : KeyMatrix) (h : HoldsMatrix m G) (h' : HoldsMatrix m' G') :
    matrix.KeyMatrix.add m m' ⦃ s => HoldsMatrix s (G + G') ⦄ := by
  have red {m G} (h : HoldsMatrix m G) (i : ℕ) (hi : i < 36) : Reduced m.entries.val[i]! := by
    obtain ⟨t, c, u, e⟩ := exists_place (256 * i) (by omega)
    exact (show 2 * t.number + c.val = i by omega) ▸ (h t c).1
  refine Rust.index_loop _ (fun k (s : matrix.KeyMatrix) => ∀ j < 36, if j < k then Reduced s.entries.val[j]! ∧
      poly s.entries.val[j]! = poly m.entries.val[j]! + poly m'.entries.val[j]! else s.entries.val[j]! = m.entries.val[j]!)
    _ _ _ _ (by simp) (fun j _ => by simp) (fun i it it' s hi e hs => ?_) fun it it' s e hs => ?_
  · simp only [matrix.KeyMatrix.add_loop.body, e, bind_tc_ok]
    have hi' : i.val < 36 := hi
    have now := hs _ hi'
    rw [if_neg (lt_irrefl _)] at now
    step as ⟨a, back, ea, eb⟩
    rw [← getElem!_pos s.entries.val i.val, now] at ea
    step with read_spec as ⟨b, eb'⟩
    have := ea ▸ red h _ hi'
    have := eb' ▸ red h' _ hi'
    step as ⟨r, r0, r1⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [eb, set_get _ i r j hi]
    have old := hs j hj
    by_cases c : j = i.val
    · rw [if_pos (by omega), if_pos c, c, ← ea, ← eb']; exact ⟨r0, r1⟩
    · rw [if_neg c]
      split_ifs at old ⊢ <;> first | exact old | omega
  · simp only [matrix.KeyMatrix.add_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun t c => ?_⟩
    have := number_lt t
    have := c.isLt
    have now := hs (2 * t.number + c.val) (by omega)
    rw [if_pos (by show _ < 36; omega), (h t c).2, (h' t c).2] at now
    exact now

/-- Coefficient k of a matrix, in the order of the draws. -/
def coefAt (a : Array Words256 36#usize) (k : ℕ) : ℕ := a.val[k / 256]!.val[k % 256]!.val

theorem holds_iff (m : matrix.KeyMatrix) (G : KeyMatrix) :
    HoldsMatrix m G ↔ ∀ k < 9216, (coefficients G)[k]? = some (coefAt m.entries k) := by
  have at' (n : ℕ) (u : Fin 256) : coefAt m.entries (256 * n + u) = m.entries.val[n]!.val[u.val]!.val := by
    have := u.isLt
    rw [coefAt, show (256 * n + u.val) / 256 = n by omega, show (256 * n + u.val) % 256 = u.val by omega]
  refine ⟨fun h k hk => ?_, fun h t c => ?_⟩
  · obtain ⟨t, c, u, rfl⟩ := exists_place k hk
    rw [getElem?_coefficients, at', ← (h t c).2, poly_apply, fv, ZMod.val_natCast, Nat.mod_eq_of_lt ((h t c).1.at u.isLt)]
  · have e (u : Fin 256) : m.entries.val[2 * t.number + c.val]!.val[u.val]!.val = (G t c u).val := by
      have := h _ (place_lt t c u)
      rw [getElem?_coefficients, at'] at this
      exact (Option.some.inj this).symm
    exact ⟨(reduced_iff _).2 fun j hj => (e ⟨j, hj⟩).trans_lt (ZMod.val_lt _),
      by ext u; rw [poly_apply, fv, e, ZMod.natCast_zmod_val]⟩

theorem coefAt_set (a : Array Words256 36#usize) (i j : Usize) (v : U64) (k k' : ℕ) (hk : k < 9216)
    (hi : i.val = k / 256) (hj : j.val = k % 256) :
    coefAt (a.set i (Std.Array.set a.val[i.val]! j v)) k' = if k' = k then v.val else coefAt a k' := by
  rw [coefAt, set_get a i _ _ (by show _ < 36; omega)]
  by_cases c : k' / 256 = i.val
  · rw [if_pos c, set_get _ j v _ (by show _ < 256; omega), coefAt, c]
    split_ifs <;> first | rfl | omega
  · rw [if_neg c, if_neg (by rintro rfl; omega), coefAt]

/-- The first n draws of a stream. -/
def firstDraws (x : Bytes57936) (n : ℕ) : List ℕ := (List.range n).map (drawAt x)
theorem firstDraws_succ (x : Bytes57936) (n : ℕ) : firstDraws x (n + 1) = firstDraws x n ++ [drawAt x n] := by
  simp [firstDraws, List.range_succ]
theorem draws_eq (x : Bytes57936) : _root_.Digest.draws (draws x) = firstDraws x 9656 := by
  have (n : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ) (h : ∀ i, f i = g i) : List.ofFn f = (List.range n).map g :=
    List.ext_getElem (by simp) fun i _ _ => by simp [h]
  exact this _ _ _ (draws_val x)
theorem keptOf_concat (ds : List ℕ) (d : ℕ) :
    keptOf (ds ++ [d]) = if d % 2 ^ 46 < P then keptOf ds ++ [d % 2 ^ 46] else keptOf ds := by
  have : keptOf (ds ++ [d]) = keptOf ds ++ keptOf [d] := by simp only [keptOf, List.map_append, List.filter_append]
  rw [this, keptOf_cons]
  split_ifs <;> simp [keptOf]

@[step] theorem LOW_spec : matrix.LOW ⦃ r => r.val = 2 ^ 46 ⦄ := by
  unfold matrix.LOW
  step as ⟨r, er⟩
  rw [er]; simp [U64.size, U64.numBits]
theorem VALUES_val : matrix.VALUES.val = 9216 := by unfold matrix.VALUES; rfl
theorem DRAWS_val : matrix.DRAWS.val = 9656 := by unfold matrix.DRAWS; rfl

theorem min_succ {k n N : ℕ} (h : k = min n N) : (if k < N then k + 1 else k) = min (n + 1) N := by
  split_ifs <;> omega

theorem matrix_of_loop_spec (x : Bytes57936) (m : matrix.KeyMatrix) :
    matrix.matrix_of_loop ⟨0#usize, matrix.DRAWS⟩ x m 0#usize ⦃ r =>
      r.2.val = min (keptOf (firstDraws x 9656)).length 9216 ∧
        ∀ k < r.2.val, (keptOf (firstDraws x 9656))[k]? = some (coefAt r.1.entries k) ⦄ := by
  have hV := VALUES_val
  refine Rust.index_loop _ (fun n (s : matrix.KeyMatrix × Usize) =>
      s.2.val = min (keptOf (firstDraws x n)).length 9216 ∧
        ∀ k < s.2.val, (keptOf (firstDraws x n))[k]? = some (coefAt s.1.entries k))
    _ _ _ _ (by simp) ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩ ?_ ?_
  · rintro i it it' ⟨s, kept⟩ hi e ⟨h1, h2⟩
    simp only [matrix.matrix_of_loop.body, e, bind_tc_ok] at h1 h2 ⊢
    rw [DRAWS_val] at hi
    step as ⟨d, ed⟩
    step as ⟨low, el⟩
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    rw [ed, el] at ev
    rw [firstDraws_succ, keptOf_concat, ← ev]
    have grow (k : ℕ) (hk : k < kept.val) : (keptOf (firstDraws x i.val) ++ [v.val])[k]? = some (coefAt s.entries k) := by
      rw [List.getElem?_append_left (by omega), h2 k hk]
    split_ifs with c c' c'' c'' c''
    any_goals (exfalso; scalar_tac)
    · have hk' : kept.val < 9216 := hV ▸ c'
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨a, back, ea, eb⟩
      step as ⟨a1, e1⟩
      step as ⟨k1, ek⟩
      rw [← getElem!_pos s.entries.val i4.val] at ea
      refine ⟨_, rfl, by rw [List.length_append, List.length_singleton, ← min_succ h1, if_pos hk', ← ek], fun k hk => ?_⟩
      rw [eb, e1, ea, coefAt_set _ _ _ _ kept.val k hk' e4 e5]
      split_ifs with c
      · rw [c, show kept.val = (keptOf (firstDraws x i.val)).length by omega, List.getElem?_concat_length]
      · exact grow k (by dsimp only at hk; omega)
    · have hk' : ¬ kept.val < 9216 := hV ▸ c'
      exact (spec_ok _).2 ⟨_, rfl, by rw [List.length_append, List.length_singleton, ← min_succ h1, if_neg hk'], grow⟩
    · exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  · rintro it it' ⟨s, kept⟩ e h
    simp only [matrix.matrix_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, DRAWS_val ▸ h⟩

theorem matrix_of_spec (x : Bytes57936) : matrix.matrix_of x ⦃ r =>
    (r = none ∧ matrixOf (draws x) = none) ∨ ∃ m G, r = some m ∧ matrixOf (draws x) = some G ∧ HoldsMatrix m G ⦄ := by
  unfold matrix.matrix_of
  have hV := VALUES_val
  apply spec_bind matrix_zero_spec
  intro m _
  apply spec_bind (matrix_of_loop_spec x m)
  rintro ⟨s, kept⟩ ⟨h1, h2⟩
  rw [← draws_eq, ← kept_eq] at h1 h2
  simp only [Std.uncurry_apply_pair] at h1 h2 ⊢
  split_ifs with c
  · exact (spec_ok _).2 (.inl ⟨rfl, by rw [matrixOf, if_pos (by scalar_tac)]⟩)
  · obtain ⟨G, hG⟩ : ∃ G, matrixOf (draws x) = some G := ⟨_, by rw [matrixOf, if_neg (by scalar_tac)]⟩
    refine (spec_ok _).2 (.inr ⟨s, G, rfl, hG, (holds_iff s G).2 fun k hk => ?_⟩)
    rw [coefficients_matrixOf hG, List.getElem?_take_of_lt hk, h2 k (by scalar_tac)]

theorem firstDraws_get (x : Bytes57936) (n i : ℕ) (h : i < (firstDraws x n).length) : (firstDraws x n)[i] = drawAt x i := by
  simp only [firstDraws, List.getElem_map, List.getElem_range]
theorem overwrite_start (x : Bytes57936) (ds vs : List ℕ) {a b : ℕ} (ha : a = 0) (hb : b = 0) :
    firstDraws x a ++ overwrite (ds.drop a) (vs.drop b) = overwrite ds vs := by subst ha hb; rfl
theorem nil_overwrite (vs : List ℕ) : overwrite [] vs = [] := by cases vs <;> rfl
theorem overwrite_spec (x : Bytes57936) (m : matrix.KeyMatrix) (G : KeyMatrix) (h : HoldsMatrix m G) :
    matrix.overwrite x m ⦃ y => firstDraws y 9656 = overwrite (firstDraws x 9656) (coefficients G) ⦄ := by
  have hV := VALUES_val
  have hP := P_val
  have hlen := length_coefficients G
  have hall : (firstDraws x 9656).length = 9656 := by rw [firstDraws, List.length_map, List.length_range]
  refine Rust.index_loop _ (fun n (s : Bytes57936 × Usize) => (∀ j, n ≤ j → drawAt s.1 j = drawAt x j) ∧
      firstDraws s.1 n ++ overwrite ((firstDraws x 9656).drop n) ((coefficients G).drop s.2.val) =
        overwrite (firstDraws x 9656) (coefficients G)) _ _ _ _ (by simp) ⟨fun _ _ => rfl, overwrite_start _ _ _ rfl rfl⟩ ?_ ?_
  · rintro i it it' ⟨y, kept⟩ hi e ⟨h1, h2⟩
    simp only [matrix.overwrite_loop.body, e, bind_tc_ok] at h1 h2 ⊢
    rw [DRAWS_val] at hi
    step as ⟨d, ed⟩
    step as ⟨low, el⟩
    step as ⟨v, ev⟩
    step as ⟨p, ep⟩
    have next : (firstDraws x 9656).drop i.val = d.val :: (firstDraws x 9656).drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons (by omega), ed, h1 _ le_rfl, firstDraws_get]
    have hd := ed ▸ drawAt_lt y i.val
    rw [el] at ev
    rw [next] at h2
    have stay (hs : overwrite (d.val :: (firstDraws x 9656).drop (i.val + 1)) ((coefficients G).drop kept.val) =
        d.val :: overwrite ((firstDraws x 9656).drop (i.val + 1)) ((coefficients G).drop kept.val)) :
        firstDraws y (i.val + 1) ++ overwrite ((firstDraws x 9656).drop (i.val + 1)) ((coefficients G).drop kept.val) =
          overwrite (firstDraws x 9656) (coefficients G) := by
      rw [← h2, hs, firstDraws_succ, ← ed, List.append_assoc, List.singleton_append]
    split_ifs with c c'
    · have hk : kept.val < 9216 := by scalar_tac
      have now := (holds_iff m G).1 h _ hk
      have small : coefAt m.entries kept.val < P := coefficients_lt G _ (List.mem_of_getElem? now)
      step as ⟨l1, e1⟩
      step as ⟨q, eq⟩
      step as ⟨l2, e2⟩
      rw [e1] at eq
      have : q.val * l2.val ≤ U64.max := by rw [e2, U64.max_eq]; omega
      step with U64.mul_spec as ⟨top, et⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step with read_spec as ⟨a, ea⟩
      step with read_spec as ⟨w, ew⟩
      have vw : w.val = coefAt m.entries kept.val := by rw [ew, ea, e8, e9, coefAt]
      rw [eq, e2] at et
      step as ⟨z, ez⟩
      step as ⟨y1, y0, y2⟩
      step as ⟨k1, ek⟩
      refine ⟨_, rfl, fun j hj => (y2 j (by omega)).trans (h1 j (by omega)), ?_⟩
      have same : firstDraws y1 i.val = firstDraws y i.val :=
        List.map_congr_left fun j hj => y2 j (List.mem_range.1 hj).ne
      rw [← h2, List.drop_eq_getElem_cons (l := coefficients G) (i := kept.val) (by omega), overwrite,
        if_pos (by scalar_tac), firstDraws_succ, same, y0, ez, et, vw, ek, List.append_assoc, List.singleton_append,
        (List.getElem?_eq_some_iff.1 now).2]
    · refine (spec_ok _).2 ⟨_, rfl, fun j hj => h1 j (by omega), stay ?_⟩
      rw [List.drop_of_length_le (l := coefficients G) (by scalar_tac), overwrite_nil, overwrite_nil]
    · refine (spec_ok _).2 ⟨_, rfl, fun j hj => h1 j (by omega), stay ?_⟩
      cases (coefficients G).drop kept.val with
      | nil => rw [overwrite_nil, overwrite_nil]
      | cons w ws => rw [overwrite, if_neg (by scalar_tac)]
  · rintro it it' ⟨y, kept⟩ e ⟨-, h2⟩
    simp only [matrix.overwrite_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← h2, DRAWS_val, List.drop_of_length_le hall.le, nil_overwrite, List.append_nil]

theorem plant_spec (x : Bytes57936) (m : matrix.KeyMatrix) (G : KeyMatrix) (h : HoldsMatrix m G) :
    matrix.plant x m ⦃ y => draws y = plant (draws x) G ⦄ := by
  unfold matrix.plant
  apply spec_bind (matrix_of_spec x)
  rintro _ (⟨rfl, h0⟩ | ⟨m', G', rfl, h0, -⟩)
  · refine (spec_ok _).2 ?_
    rw [plant, if_pos]
    by_contra c
    rw [matrixOf, if_neg c] at h0
    exact Option.some_ne_none _ h0
  · refine spec_mono (overwrite_spec x m G h) fun y hy => draws_injective ?_
    rw [draws_plant, draws_eq, draws_eq, hy]
    intro c
    rw [matrixOf, if_pos c] at h0
    exact Option.some_ne_none _ h0.symm

theorem matrices : Matrices := by
  refine ⟨matrix_zero_spec, matrix_add_spec, fun x => spec_mono (matrix_of_spec x) ?_, plant_spec⟩
  generalize matrixOf (draws x) = o
  rintro _ (⟨rfl, rfl⟩ | ⟨m, G, rfl, rfl, hm⟩)
  exacts [trivial, hm]

end Refine.Digest
