import Refine.RimeEarned.Proof.Admit.Matrix
/-! # The factors of the scored rows -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Adm
open Chol
theorem filter_window {α : Type} [Inhabited α] (l : List α) (p : α → Bool) (a m : ℕ)
    (h : ∀ i < l.length, p l[i]! = true ↔ a ≤ i ∧ i < a + m) : l.filter p = (l.drop a).take m := by
  have get : ∀ i (hi : i < l.length), p l[i] = true ↔ a ≤ i ∧ i < a + m := fun i hi => by rw [← h i hi, getElem!_pos l i hi]
  conv_lhs => rw [← List.take_append_drop a l, ← List.take_append_drop m (l.drop a)]
  rw [List.filter_append, List.filter_append, List.filter_eq_nil_iff.2, List.filter_eq_self.2, List.filter_eq_nil_iff.2]
  · simp
  all_goals
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    simp only [List.length_take, List.length_drop] at hi
    simp only [List.getElem_take, List.getElem_drop, get]
    omega
/-- I lists m places in each of n rows from row 1 on, in increasing order, and u holds them. -/
def Placed (n m : ℕ) (u : params.Places) (I : List ℕ) : Prop := u.m.val = m ∧ nats u.at.val = I.map (· % 256) ∧
  I.length = m * n ∧ I.Pairwise (· < ·) ∧ ∀ i < m * n, I[i]! / 256 = 1 + i / m
theorem placed {u I} (h : IsPlaces ρ u I) : Placed (ρ.k - 1) ρ.m u I := by
  rw [Placed, Nat.mul_comm]; exact h
theorem inRow_at {n m u I} (h : Placed n m u I) {r a : ℕ} (hr : r < n) (ha : a < m) : (inRow I (r + 1))[a]! = I[m * r + a]! % 256 := by
  obtain ⟨-, -, hl, -, hd⟩ := h
  have b := pos_lt (m := m) hr ha
  rw [inRow, filter_window I _ (m * r) m fun i hi => ?_]
  · have : m * r + a < I.length := by omega
    simp [List.getElem!_eq_getElem?_getD, ha, this]
  · rw [decide_eq_true_eq, hd i (hl ▸ hi), Nat.add_comm 1, Nat.add_right_cancel_iff, Nat.div_eq_iff (by omega), Nat.mul_comm r m]; omega
theorem inRow_mono {n m u I} (h : Placed n m u I) {r : ℕ} (hr : r < n) :
    ∀ i < m, ∀ j ≤ i, (inRow I (r + 1))[j]! ≤ (inRow I (r + 1))[i]! := by
  intro i hi j hj
  rw [inRow_at h hr hi, inRow_at h hr (by omega)]
  obtain ⟨-, -, hl, hs, hd⟩ := h
  have b := pos_lt (m := m) hr hi
  have e : ∀ k < m, I[m * r + k]! / 256 = 1 + r := fun k hk => by
    rw [hd _ (by have := pos_lt (m := m) hr hk; omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have e1 := e i hi
  have e2 := e j (by omega)
  rcases Nat.lt_or_eq_of_le hj with c | rfl
  · have := List.pairwise_iff_getElem.1 hs (m * r + j) (m * r + i) (by omega) (by omega) (by omega)
    rw [← getElem!_pos I _ (by omega), ← getElem!_pos I _ (by omega)] at this
    omega
  · exact le_rfl
theorem IsProduct.mono {p P b b'} (h : IsProduct p P b) (hb : b ≤ b') : IsProduct p P b' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (by exact_mod_cast hb)⟩
/-- The matrix of row r. -/
def entry (γ : ℕ → ℕ) (m : ℕ) (I : List ℕ) (r a b : ℕ) : ℤ :=
  (if a = b then (2 ^ 60 - m * 2 ^ 36 : ℤ) else 0) - kr γ (Nat.dist (inRow I r)[a]! (inRow I r)[b]!)
theorem row_factor_spec (k : Array I64 256#usize) {γ} (hγ : ∑ t ∈ range 128, γ t < 2 ^ 31) (hk : ∀ j < 256, (k.val[j]!).val = kr γ j)
    {n m u I} (h : Placed n m u I) (hm : m ≤ 41) {r : ℕ} (hr : r < n) (s : Slice U8) (hs : s.val = List.slice (m * r) (m * (r + 1)) u.at.val) :
    (do let v ← admit.matrix k s; cholesky.factor (alloc.vec.Vec.deref v) u.m) ⦃ o => o.map (nats ·.val) = factor (entry γ m I (r + 1)) m ∧
      ∀ d ∈ o, d.length = m ∧ ∀ e ∈ nats d.val, 0 < e ⦄ := by
  have la : u.at.val.length = m * n := by have := congrArg List.length h.2.1; simpa [h.2.2.1] using this
  have b : m * (r + 1) ≤ m * n := Nat.mul_le_mul_left _ hr
  have b' : m * (r + 1) = m * r + m := by ring
  have ls : s.length = m := by show s.val.length = m; rw [hs]; simp [List.slice]; omega
  have hf : ∀ j < m, (s.val[j]!).val = (inRow I (r + 1))[j]! := fun j hj => by
    have e := congrArg (·[m * r + j]!) h.2.1
    have l1 : m * r + j < u.at.val.length := by omega
    have l2 : m * r + j < I.length := by rw [h.2.2.1]; omega
    rw [hs, slice_at _ _ _ _ (by omega), inRow_at h hr hj]
    simpa [nats, l1, l2] using e
  have mono := inRow_mono h hr
  refine spec_bind (matrix_spec k s m (kr γ) ((inRow I (r + 1))[·]!) (fun j hj => ⟨hk j hj, kr_le hγ j⟩) ⟨ls, hm⟩ hf mono) fun v ⟨lv, hv⟩ => ?_
  have em := h.1
  have top : ∀ i < m, -2 ^ 61 ≤ entry γ m I (r + 1) i i ∧ entry γ m I (r + 1) i i ≤ 2 ^ 60 := fun i hi => by
    have := abs_le.1 (kr_le hγ 0)
    have := kr_zero γ
    rw [entry, if_pos rfl, Nat.dist_self]; omega
  refine spec_mono (factor_spec _ u.m (entry γ m I (r + 1)) (by omega) (by rw [em]; simpa using lv) (fun i hi j hj => ?_)
    fun i hi => ⟨fun j hj => ?_, top i (em ▸ hi)⟩) fun o ho => ?_
  · rw [em] at hi ⊢
    rw [deref_val, hv i hi j hj, entry, Nat.dist_eq_sub_of_le_right (mono i hi j hj)]
  · rw [entry, if_neg (by omega), zero_sub, abs_neg]; exact kr_le hγ _
  · rw [em] at ho
    refine ⟨ho, fun d hd => ?_⟩
    rw [Option.mem_def.1 hd] at ho
    obtain ⟨l1, l2⟩ := factor_range ho.symm fun i hi => (top i hi).2
    exact ⟨by simpa using l1, fun e he => (l2 e he).1⟩
theorem rows_spec {p P b} (hp : IsProduct p P b) (hb : b ≤ 2 ^ 20) (k : Array I64 256#usize) {γ} (hγ : ∑ t ∈ range 128, γ t < 2 ^ 31)
    (hk : ∀ j < 256, (k.val[j]!).val = kr γ j) {n m u I} (h : Placed n m u I) (hm : m ≤ 41) (m0 : 0 < m) (hn : n ≤ 7) :
    admit.rows p k u ⦃ r => Option.Rel (fun p' dg => IsProduct p' (((List.range n).flatMap dg).foldl timesStep P) (2 ^ 21)) r
      (every n fun r => factor (entry γ m I (r + 1)) m) ⦄ := by
  unfold admit.rows admit.rows_loop
  have la : u.at.val.length = m * n := by have := congrArg List.length h.2.1; simpa [h.2.2.1] using this
  have em := h.1
  have := @usize_big
  have mn : m * n ≤ 41 * 7 := Nat.mul_le_mul hm hn
  step as ⟨e, he⟩
  have he : e.val = n := by rw [he, em, alloc.vec.Vec.len_val, alloc.vec.Vec.length, la, Nat.mul_div_cancel_left _ m0]
  let J (r : ℕ) (x : admit.Product × Bool) : Prop := if x.2 then (∀ i < r, (factor (entry γ m I (i + 1)) m).isSome) ∧
    IsProduct x.1 (((List.range r).flatMap fun i => (factor (entry γ m I (i + 1)) m).getD default).foldl timesStep P) (b + 2624 * r)
    else ∃ i < r, factor (entry γ m I (i + 1)) m = none
  refine spec_bind (index_loop _ J (J n) _ _ _ (by simp) (by simpa [J] using hp) ?_ ?_) ?_
  · rintro i it it' ⟨y, fine⟩ hi en hJ
    have hi : i.val < n := he ▸ hi
    simp only [admit.rows_loop.body, en, bind_tc_ok]
    cases fine with
    | false =>
      obtain ⟨j, hj, e⟩ : ∃ j < i.val, factor (entry γ m I (j + 1)) m = none := by simpa [J] using hJ
      simp only [Bool.false_eq_true, if_false]
      exact ⟨_, rfl, by simp only [J, Bool.false_eq_true, if_false]; exact ⟨j, by omega, e⟩⟩
    | true =>
      simp only [J, if_true] at hJ ⊢
      have c : m * (i.val + 1) ≤ m * n := Nat.mul_le_mul_left _ hi
      have c' : m * (i.val + 1) = m * i.val + m := by ring
      refine spec_bind (Usize.mul_spec (by rw [em]; omega)) fun i0 h0 => ?_
      refine spec_bind (Usize.add_spec (by show i.val + 1 ≤ _; omega)) fun i1 h1 => ?_
      have h1 : i1.val = i.val + 1 := h1
      refine spec_bind (Usize.mul_spec (by rw [em, h1]; omega)) fun i2 h2 => ?_
      rw [em] at h0
      rw [em, h1] at h2
      step as ⟨s, hs, _⟩
      rw [← bind_assoc]
      refine spec_bind (row_factor_spec k hγ hk h hm hi s (by rw [hs, h0, h2])) fun o ⟨ho, hd⟩ => ?_
      cases o with
      | none =>
        rw [spec_ok]
        exact ⟨_, rfl, by simp only [Bool.false_eq_true, if_false]; exact ⟨_, by omega, ho.symm⟩⟩
      | some d =>
        obtain ⟨ld, pos⟩ := hd d rfl
        have ld' : (alloc.vec.Vec.deref d).length = m := by simpa using ld
        refine spec_bind (times_all_spec hJ.2 _ (by omega) (by simpa using pos)) fun p1 hp1 => ?_
        rw [spec_ok]
        refine ⟨_, rfl, ?_⟩
        simp only [if_true]
        refine ⟨fun j hj => ?_, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with g | rfl
          exacts [hJ.1 j g, by rw [← ho]; rfl]
        · rw [List.range_succ, List.flatMap_append, List.foldl_append, List.flatMap_singleton, ← ho]
          rw [deref_val] at hp1
          exact hp1.mono (by omega)
  · rintro it it' ⟨y, fine⟩ en hJ
    simp only [admit.rows_loop.body, en, bind_tc_ok]
    exact ⟨_, rfl, he ▸ hJ⟩
  · rintro ⟨y, fine⟩ hJ
    simp only [uncurry_apply_pair]
    cases fine with
    | false =>
      obtain ⟨j, hj, e⟩ : ∃ j < n, factor (entry γ m I (j + 1)) m = none := by simpa [J] using hJ
      rw [if_neg Bool.false_ne_true, spec_ok, every, if_neg fun c => by simpa [e] using c j hj]
      exact .none
    | true =>
      simp only [J, if_true] at hJ ⊢
      rw [every, if_pos hJ.1, spec_ok]
      exact .some (hJ.2.mono (by omega))
end Adm
end Refine.RimeEarned
