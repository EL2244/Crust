import LedgerRules.SigDigitSum
/-! One layer: rows that vanish give openings of the chain ends. -/
set_option linter.unusedSimpArgs false
namespace ByteSigSet
open TowerField RowChecker Leaf CompiledCircuits LedgerRules.ChainCircuits
variable {ρ : Env}
abbrev Van (ρ : Env) (l : List (String × Tm)) : Prop := ∀ z ∈ l, z.2.v ρ = 0
theorem v_xs (l) : (xs l).v ρ = (l.map (·.v ρ)).foldr (· ^^^ ·) 0 := by simp [xs, v_ap, sem]
theorem v_dot (l) : (ap .dot l).v ρ = dotK (l.map (·.v ρ)) := by simp [v_ap, sem]
theorem v_b (r : Rw) (j) : (r.b j).v ρ = bitK (ρ.v (r.i + j) = 1) := rfl
def Rw.n (ρ : Env) (r : Rw) : Nat := ofBits [ρ.v (r.i + 0) = 1, ρ.v (r.i + 1) = 1, ρ.v (r.i + 2) = 1, ρ.v (r.i + 3) = 1]
theorem xl (a b c : K) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by rw [← BitVec.xor_assoc, BitVec.xor_comm a, BitVec.xor_assoc]
theorem xc (a b : K) : a ^^^ (a ^^^ b) = b := by rw [← BitVec.xor_assoc]; simp
theorem half : kmul 2#64 0x800000000000000d#64 = 1#64 := by decide +kernel
theorem v_co (r : Rw) : (Tm.out 1 r.al).v ρ = 0 := by
  simp only [Rw.al, alu, v_out, sem, List.map_cons, List.getD_cons_succ, List.getD_cons_zero, v_b]
  by_cases a : ρ.v r.i = 1#64 <;> by_cases b : ρ.v (r.i + 1) = 1#64 <;> by_cases c : ρ.v (r.i + 2) = 1#64 <;> simp [a, b, c, bitK]
theorem v_pick (r : Rw) (o y) : (pick r o y).v ρ = y.v ρ ^^^ (o (r.n ρ)).v ρ ∧ r.n ρ < 16 ∧ ∀ l, (cOf (r :: l)).v ρ = bitK (r.n ρ = 15) := by
  simp only [pick, v_xs, v_dot, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_nil, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, dotK, v_x2, v_gt, Rw.m7, v_b, v_cs, Rw.n, cOf, v_sc, Rw.al, alu, v_out, sem, List.getD_cons_succ, List.getD_cons_zero]
  by_cases a : ρ.v r.i = 1#64 <;> by_cases b : ρ.v (r.i + 1) = 1#64 <;> by_cases c : ρ.v (r.i + 2) = 1#64 <;> by_cases d : ρ.v (r.i + 3) = 1#64 <;> simp [a, b, c, d, half, bitK, ofBits, BitVec.xor_assoc, xc, xl _ (Tm.v ρ (o 0)), BitVec.xor_comm _ (Tm.v ρ (o 0))]
variable (ρ) (g : Bool → Bool → K → L K → L K) (e : List (L K))
def Opens (i p : Nat) (v : L K) : Prop := i < 63 ∧ run (g · · (.twoPow 64 i)) p v = e.getD i (0, 0)
def Good : List Rw → Prop
  | [] => True
  | r :: l => (∃ i, r.tag.v ρ = .twoPow 64 i ∧ Opens g e i (pos ρ (r :: l) + 1) (VL ρ r.x)) ∧ Good l
variable {ρ g e}
theorem rows_good {f d} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (c.v ρ) (VL ρ x)) :
    ∀ l j, Van ρ (rows f d e j l) → Good ρ g (e.map (VL ρ)) l := by
  intro l; induction l with
  | nil => intros; trivial
  | cons r l ih =>
    intro j h
    simp only [rows, Van, List.forall_mem_cons, (v_pick r _ _).1, BitVec.ofNat_eq_ofNat, BitVec.xor_eq_zero_iff] at h
    obtain ⟨-, h0, h1, h2, h3, h4⟩ := h
    have ih := ih _ h4
    obtain ⟨-, n, c⟩ := v_pick (ρ := ρ) r (fun _ => r.tag) r.tag
    have y := hf (x2 (cOf (r :: l)) (tOf (r :: l))) (tOf (r :: l)) r.tag r.x
    refine ⟨?_, ih⟩
    by_cases q : r.n ρ = 15
    · cases l with
      | nil => simp [tOf, c, q, bitK] at h0
      | cons s l =>
        obtain ⟨i, t, b, o⟩ := ih.1
        simp only [q, ite_true, List.headD_cons] at h1 h2 h3
        have t0 : (tOf (s :: l)).v ρ = 0#64 := by simpa [c, q, bitK] using h0
        have c' := (v_pick (ρ := ρ) s (fun _ => r.tag) r.tag).2.2 l
        refine ⟨i, h3.trans t, b, ?_⟩
        rw [VL, h1, h2, h3, t] at y
        rw [← o, show VL ρ s.x = _ from y]
        simp only [pos, VB, t0, v_x2]
        rw [tOf, v_gt, c, c', q]
        cases decide (s.n ρ = 15) <;> rfl
    · simp only [q, ite_false, v_cs] at h1 h2 h3
      refine ⟨_, h3, by unfold base; omega, ?_⟩
      rw [VL, h1, h2, h3] at y
      have : (e.map (VL ρ)).getD (base d j + r.n ρ) (0, 0) = VL ρ (e.getD (base d j + r.n ρ) (cs 0, cs 0)) := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases e[base d j + r.n ρ]? <;> rfl
      rw [this, show VL ρ (e.getD _ (cs 0, cs 0)) = _ from y]
      simp [pos, VB, tOf, c, q, bitK, run]
/-- xor of the tags of the rows at position p -/
def tags (ρ : Env) (p : Nat) : List Rw → K
  | [] => 0
  | r :: l => (if pos ρ (r :: l) = p then r.tag.v ρ else 0) ^^^ tags ρ p l
theorem tags_opens {p i} : ∀ l, Good ρ g e l → (tags ρ p l).getLsbD i → ∃ v, find ρ p (.twoPow 64 i) l = some v ∧ Opens g e i (p + 1) v
  | [], _, h => by simp [tags] at h
  | r :: l, ⟨⟨j, t, o⟩, k⟩, h => by
    have a := o.1
    rw [find]; split
    · rename_i q
      have := congrArg (·.getLsbD j) (t.symm.trans q.2)
      obtain rfl : i = j := by simp [show j < 64 by omega] at this; exact this.symm
      exact ⟨_, rfl, q.1 ▸ o⟩
    · rename_i q
      refine tags_opens l k ?_
      rw [tags, BitVec.getLsbD_xor] at h
      split at h
      · have : j ≠ i := fun z => q ⟨‹_›, z ▸ t⟩
        simpa [t, this] using h
      · simpa using h
theorem dot_split : ∀ n (l : List K), dotK (l.take (2 * n)) ^^^ dotK (l.drop (2 * n)) = dotK l
  | 0, l => by simp [dotK]
  | _ + 1, [] => by simp [dotK]
  | _ + 1, [a] => by simp [dotK, Nat.mul_succ]
  | n + 1, a :: b :: l => by simp only [Nat.mul_succ, List.take_succ_cons, List.drop_succ_cons, dotK, BitVec.xor_assoc, dot_split n l]
theorem v_dots : ∀ n (l : List Tm), l.length ≤ 16 * n → (xs (dots n l)).v ρ = dotK (l.map (·.v ρ))
  | 0, l, h => by obtain rfl : l = [] := by simpa using h
                  rfl
  | n + 1, l, h => by
    have := v_dots n (l.drop 16) (by simp; omega)
    rw [v_xs] at *
    rw [dots, List.map_cons, List.foldr_cons, this, v_dot, List.map_take, List.map_drop]; exact dot_split 8 _
theorem prs_len (f) : ∀ l, (prs f l).length = 2 * l.length
  | [] => rfl
  | _ :: l => by simp [prs, prs_len f l]; omega
theorem v_cov (l) : (cov tOf l).v ρ = tags ρ 2 l ∧ (cov cOf l).v ρ = tags ρ 1 l ^^^ tags ρ 2 l ∧
    ((l.map (·.tag)).map (·.v ρ)).foldr (· ^^^ ·) 0 = tags ρ 0 l ^^^ (tags ρ 1 l ^^^ tags ρ 2 l) := by
  rw [cov, cov, v_dots _ _ (by rw [prs_len]; omega), v_dots _ _ (by rw [prs_len]; omega)]
  induction l with
  | nil => simp [prs, dotK, tags]
  | cons r l ih =>
    have c := (v_pick (ρ := ρ) r (fun _ => r.tag) r.tag).2.2 l
    obtain ⟨b, c'⟩ : ∃ b, (cOf l).v ρ = bitK b := by
      cases l with
      | nil => exact ⟨true, rfl⟩
      | cons s l => exact ⟨_, (v_pick s (fun _ => r.tag) r.tag).2.2 l⟩
    simp only [prs, List.map_cons, dotK, List.foldr_cons, ih, tags, pos, VB, tOf, v_gt, c, c']
    cases b <;> cases decide (r.n ρ = 15) <;> simp [bitK, BitVec.xor_assoc, xl _ (Tm.v ρ r.tag)]
theorem layer_ok {f d y l} {e : List (L Tm)} (hf : ∀ u t c x, VL ρ (f u t c x) = g (VB ρ u) (VB ρ t) (c.v ρ) (VL ρ x)) (hd : d < 2 ^ 64)
    (h : Van ρ (layer f d y e l)) : sumOk d (VL ρ y) ∧ ends g (VL ρ y) (opens ρ (VL ρ y) (e.map (VL ρ)) l) = e.map (VL ρ) := by
  simp only [layer, Van, List.forall_mem_cons] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have k := rows_good hf _ _ h4
  obtain ⟨c2, c1, c0⟩ := v_cov (ρ := ρ) l
  simp only [v_xs, v_x2, List.map_cons, List.foldr_cons, List.map_nil, List.foldr_nil, c0, c1, c2, v_band] at h1 h2 h3
  have o : ∀ i, digit (VL ρ y) i = 0 ∨ ∃ v, find ρ (digit (VL ρ y) i - 1) (.twoPow 64 i) l = some v ∧ Opens g (e.map (VL ρ)) i (digit (VL ρ y) i) v := fun i => by
    have a1 := congrArg (·.getLsbD i) h1; have a2 := congrArg (·.getLsbD i) h2; have a3 := congrArg (·.getLsbD i) h3
    have t := fun p => tags_opens (p := p) (i := i) l k
    have t0 := t 0; have t1 := t 1; have t2 := t 2
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, digit, BitVec.ofNat_eq_ofNat, BitVec.getLsbD_zero] at *
    revert a1 a2 a3 t0 t1 t2
    cases (y.1.v ρ).getLsbD i <;> cases (y.2.v ρ).getLsbD i <;> cases (tags ρ 0 l).getLsbD i <;> cases (tags ρ 1 l).getLsbD i <;> cases (tags ρ 2 l).getLsbD i <;> simp <;> intros <;> exact ⟨_, _, ‹_›, ‹_›⟩
  refine ⟨?_, List.ext_getElem (by simp [ends, opens]) fun i a b => ?_⟩
  · simp only [sumOk, Bool.and_eq_true, beq_iff_eq]
    exact ⟨(o 63).elim id fun ⟨_, z⟩ => absurd z.2.1 (by decide), v_sum _ _ _ hd h0⟩
  · generalize e.map (VL ρ) = u at *
    simp only [ends, opens, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    split
    · rename_i z; rw [z]; rfl
    · obtain ⟨v, z, -, q⟩ := (o i).resolve_left ‹_›
      rw [z, Option.getD_some, q, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem b]; rfl
end ByteSigSet
