import LedgerRules.SigWordsDigitSum
/-! One layer: rows that vanish give openings of the chain ends. -/
set_option linter.unusedSimpArgs false
namespace WordSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
open ChainSigSet (Van VB xs dots band v_xs v_dot v_dots v_band v_pick xl xc)
variable {ρ : Env}
theorem v_c0 (r : Rw) (l) : (cOf (r :: l)).v ρ = bitK (r.s.n ρ = 15) := (v_pick r.s (fun _ => cs 0) (cs 0)).2.2 []
theorem n_lt (r : Rw) : r.s.n ρ < 16 := (v_pick r.s (fun _ => cs 0) (cs 0)).2.1
theorem bt_tg {i} (h : i < 128) (j) : bt (tg i).1 (tg i).2 j = decide (i = j) := by
  unfold bt tg; rw [Bool.eq_iff_iff]; split <;> split <;> simp [BitVec.getLsbD_twoPow] <;> omega
theorem bt_xor (a b c d : K) (i) : bt (a ^^^ b) (c ^^^ d) i = (bt a c i ^^ bt b d i) := by unfold bt; split <;> simp
theorem bt_and (a b c d : K) (i) : bt (a &&& b) (c &&& d) i = (bt a c i && bt b d i) := by unfold bt; split <;> simp
theorem bt_zero (i) : bt 0 0 i = false := by unfold bt; split <;> simp
variable (ρ) (g : Bool → Bool → K × K → L K → L K) (e : List (L K))
def Opens (i p : Nat) (v : L K) : Prop := i < 128 ∧ run (g · · (tg i)) p v = e.getD i (0, 0, 0)
def Good : List Rw → Prop
  | [] => True
  | r :: l => (∃ i, VP ρ r.tag = tg i ∧ Opens g e i (pos ρ (r :: l) + 1) (VL ρ r.x)) ∧ Good l
variable {ρ g e}
theorem v_getD (e : List (L Tm)) (i) : (e.map (VL ρ)).getD i (0, 0, 0) = VL ρ (e.getD i (cs 0, cs 0, cs 0)) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases e[i]? <;> rfl
theorem rows_good {f v d} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (VP ρ c) (VL ρ x)) (hv : v ≤ 80) :
    ∀ l j, Van ρ (rows f v d e j l) → Good ρ g (e.map (VL ρ)) l := by
  intro l; induction l with
  | nil => intros; trivial
  | cons r l ih =>
    intro j h
    simp only [rows, Van, List.forall_mem_cons, (v_pick r.s _ _).1, v_pickC, BitVec.ofNat_eq_ofNat, BitVec.xor_eq_zero_iff] at h
    obtain ⟨-, h0, h1, h2, h3, h4, h5, h6⟩ := h
    have ih := ih _ h6
    have n := n_lt (ρ := ρ) r; have c := v_c0 (ρ := ρ) r
    have y := hf (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x
    refine ⟨?_, ih⟩
    by_cases q : r.s.n ρ = 15
    · cases l with
      | nil => simp [tOf, c, q, bitK] at h0
      | cons s l =>
        obtain ⟨i, t, b, o⟩ := ih.1
        simp only [q, ite_true, List.headD_cons] at h1 h2 h3 h4 h5
        have t0 : (tOf (s :: l)).v ρ = 0#64 := by simpa [c, q, bitK] using h0
        have c' := v_c0 (ρ := ρ) s l
        have u : VP ρ r.tag = tg i := (Prod.ext h4 h5 : VP ρ r.tag = VP ρ s.tag).trans t
        refine ⟨i, u, b, ?_⟩
        rw [VL, h1, h2, h3, u] at y
        rw [← o, show VL ρ s.x = _ from y]
        simp only [pos, VB, t0, v_x2]
        rw [tOf, v_gt, c, c', q]
        cases decide (s.s.n ρ = 15) <;> rfl
    · simp only [q, ite_false, v_cs] at h1 h2 h3 h4 h5
      have u : VP ρ r.tag = tg _ := Prod.ext h4 h5
      refine ⟨_, u, by unfold base; omega, ?_⟩
      rw [VL, h1, h2, h3, u] at y
      rw [v_getD, show VL ρ (e.getD _ (cs 0, cs 0, cs 0)) = _ from y]
      simp [pos, VB, tOf, c, q, bitK, run]
/-- xor of the tags of the rows at position p -/
def tags (ρ : Env) (t : Rw → Tm) (p : Nat) : List Rw → K
  | [] => 0
  | r :: l => (if pos ρ (r :: l) = p then (t r).v ρ else 0) ^^^ tags ρ t p l
theorem tags_opens {p i} : ∀ l, Good ρ g e l → bt (tags ρ (·.tag.1) p l) (tags ρ (·.tag.2) p l) i → ∃ v, find ρ p (tg i) l = some v ∧ Opens g e i (p + 1) v
  | [], _, h => by simp [tags, show bt 0#64 0#64 i = false from bt_zero i] at h
  | r :: l, ⟨⟨j, t, o⟩, k⟩, h => by
    have a := o.1; have b := bt_tg a; rw [← t] at b
    rw [find]; split
    · rename_i q
      have i1 : i < 128 := Nat.lt_of_not_le fun z => by simp [bt, show ¬i < 64 by omega, BitVec.getLsbD_of_ge _ _ (show 64 ≤ i - 64 by omega)] at h
      obtain rfl : j = i := by have := b i; rw [q.2, bt_tg i1] at this; simpa using this
      exact ⟨_, rfl, q.1 ▸ o⟩
    · rename_i q
      refine tags_opens l k ?_
      rw [tags, tags, bt_xor] at h
      split at h
      · have : j ≠ i := fun z => q ⟨‹_›, z ▸ t⟩
        simpa [b i, this] using h
      · simpa [show bt 0#64 0#64 i = false from bt_zero i] using h
theorem prs_len (t f) : ∀ l, (prs t f l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp [prs, prs_len t f l]; omega
theorem v_cov (t l) : (cov t tOf l).v ρ = tags ρ t 2 l ∧ (cov t cOf l).v ρ = tags ρ t 1 l ^^^ tags ρ t 2 l ∧
    ((l.map t).map (·.v ρ)).foldr (· ^^^ ·) 0 = tags ρ t 0 l ^^^ (tags ρ t 1 l ^^^ tags ρ t 2 l) := by
  rw [cov, cov, v_dots _ _ (by rw [prs_len]; omega), v_dots _ _ (by rw [prs_len]; omega)]
  induction l with
  | nil => simp [prs, dotK, tags]
  | cons r l ih =>
    have c := v_c0 (ρ := ρ) r l
    obtain ⟨b, c'⟩ : ∃ b, (cOf l).v ρ = bitK b := by
      cases l with
      | nil => exact ⟨true, rfl⟩
      | cons s l => exact ⟨_, v_c0 s l⟩
    simp only [prs, List.map_cons, dotK, List.foldr_cons, ih, tags, pos, VB, tOf, v_gt, c, c']
    cases b <;> cases decide (r.s.n ρ = 15) <;> simp [bitK, BitVec.xor_assoc, xl _ (Tm.v ρ (t r))]
/-- what the three rows say -/
theorem van_cover {s t x y l} : Van ρ (cover s t x y l) ↔ tags ρ t 0 l = x.v ρ ^^^ y.v ρ ^^^ (x.v ρ &&& y.v ρ) ∧ tags ρ t 1 l = y.v ρ ∧ tags ρ t 2 l = x.v ρ &&& y.v ρ := by
  obtain ⟨c2, c1, c0⟩ := v_cov (ρ := ρ) t l
  simp only [cover, Van, List.forall_mem_cons, v_xs, v_x2, List.map_cons, List.foldr_cons, List.map_nil, List.foldr_nil, c0, c1, c2, v_band, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  have : ∀ a b : K, a ^^^ b = 0 ↔ b = a := fun a b => BitVec.xor_eq_zero_iff.trans eq_comm
  rw [xl _ (tags ρ t 0 l), BitVec.xor_self, ← BitVec.xor_assoc, ← BitVec.xor_assoc, this, this, this]; simp [BitVec.xor_assoc]
theorem layer_ok {f v d y l} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (VP ρ c) (VL ρ x)) (hd : d < 2 ^ 64) (hv : v ≤ 80) (hy : Low 16 (V4 ρ y))
    (h : Van ρ (layer f v d y e l)) : sumOk d (V4 ρ y) ∧ ends g (V4 ρ y) (opens ρ (V4 ρ y) (e.map (VL ρ)) l) = e.map (VL ρ) := by
  simp only [layer, Van, List.forall_mem_cons, List.forall_mem_append] at h
  obtain ⟨h0, h1, h2, h4⟩ := h
  have k := rows_good hf hv _ _ h4
  have h1 := van_cover.1 h1; have h2 := van_cover.1 h2
  have o : ∀ i, digit (V4 ρ y) i = 0 ∨ ∃ v, find ρ (digit (V4 ρ y) i - 1) (tg i) l = some v ∧ Opens g (e.map (VL ρ)) i (digit (V4 ρ y) i) v := fun i => by
    have t := fun p => tags_opens (p := p) (i := i) l k
    have t0 := t 0; have t1 := t 1; have t2 := t 2
    simp only [h1, h2, bt_xor, bt_and, digit, mapD] at t0 t1 t2 ⊢
    revert t0 t1 t2
    cases bt (y.a.v ρ) (y.c.v ρ) i <;> cases bt (y.b.v ρ) (y.d.v ρ) i
    exacts [fun _ _ _ => .inl rfl, fun _ t _ => .inr (t rfl), fun t _ _ => .inr (t rfl), fun _ _ t => .inr (t rfl)]
  refine ⟨(v_sum _ _ hd hy).1 h0, List.ext_getElem (by simp [ends, opens]) fun i a b => ?_⟩
  generalize e.map (VL ρ) = u at *
  simp only [ends, opens, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  split
  · rename_i z; rw [z]; rfl
  · obtain ⟨v, z, -, q⟩ := (o i).resolve_left ‹_›
    rw [z, Option.getD_some, q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]; rfl
end WordSigSet
