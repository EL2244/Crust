import Aggregate.Circuit.Statement.Fidelity.GadgetMeaning

open Finset

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem ev_cst (h : σ (stmt 0) = 1) (e : R) : ev σ (cst X.O e) = e := by
  unfold cst; split_ifs with h0
  · exact (X.zero _ h0).symm
  · simp [h]

theorem ev_one (h : σ (stmt 0) = 1) : ev σ (one X.O) = 1 := by rw [one, ev_const h, X.one, map_one]

theorem ev_compl (h : σ (stmt 0) = 1) (a : Lc R) : ev σ (compl X.O a) = 1 + ev σ a := by
  rw [compl, ev_add, ev_one h, add_comm]

theorem ev_eq1 (h : σ (stmt 0) = 1) (a b : Lc R) : ev σ (eq1 X.O a b) = ev σ a + ev σ b + 1 := by
  rw [eq1, ev_add, ev_add, ev_one h]

theorem ev_pairUp (l : List (Lc R)) : ((pairUp X.O l).map (ev σ)).sum = (l.map (ev σ)).sum := by
  fun_induction pairUp X.O l with
  | case1 a b l ih => simp [ev_add, ih, add_assoc]
  | case2 => rfl

theorem ev_foldl (l : List (Lc R)) (s : Lc R) :
    ev σ (l.foldl (add X.O) s) = ev σ s + (l.map (ev σ)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih => simp [ih, ev_add, add_assoc]

theorem ev_sum (xs : List (Lc R)) : ev σ (sum X.O xs) = (xs.map (ev σ)).sum := by
  fun_induction sum X.O xs with
  | case1 => simp
  | case2 => simp
  | case3 a b l ih => rw [ih, ev_pairUp]

theorem ev_lincombK (xs : List (Lc R)) (ks : List ℕ) : ev σ (lincombK X.O xs ks) = comb X σ xs ks := by
  simp only [lincombK, ev_sum, comb, List.map_zipWith, ev_scale, X.ck]

theorem Laws.limb_eq (L : Laws X lb) {c : R} {f : ℕ → K}
    (h : c = ∑ l ∈ range 4, algebraMap K R (f l) * X.O.y l) : ∀ l < 4, lb c l = algebraMap K R (f l) := by
  have hk : ∀ l, ∃ k, l < 4 → lb c l = algebraMap K R k := fun l => by
    by_cases hl : l < 4
    · obtain ⟨k, hk⟩ := L.limbK c l hl; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun h => absurd h hl⟩
  choose g hg using hk
  have := X.free (fun p => g p - f p) (by
    simp only [map_sub, sub_mul, sum_sub_distrib]
    rw [← h, sub_eq_zero]
    exact (sum_congr rfl fun p hp => by rw [hg p (mem_range.1 hp)]).trans (L.limbSum c))
  intro l hl
  rw [hg l hl, sub_eq_zero.1 (this l hl)]

theorem ev_filter (a : Lc R) : ev σ (a.filter fun t => !X.O.isZero t.2) = ev σ a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    rw [List.filter_cons]
    split_ifs with h
    · simp [ih]
    · rw [ih, ev_cons, X.zero t.2 (by simpa using h)]; simp

theorem ev_limbs (L : Laws X lb) (a : Lc R) : Tab σ (limbsOf X.O lb a) 4 (lb (ev σ a)) := by
  have key : ∃ f : ℕ → K, (∀ l < 4, ev σ (a.map fun t => (t.1, lb t.2 l)) = algebraMap K R (f l)) ∧
      ev σ a = ∑ l ∈ range 4, algebraMap K R (f l) * X.O.y l := by
    induction a with
    | nil => exact ⟨0, by simp, by simp⟩
    | cons t a ih =>
      obtain ⟨f, h1, h2⟩ := ih
      have hk : ∀ l, ∃ k, l < 4 → lb t.2 l = algebraMap K R k := fun l => by
        by_cases hl : l < 4
        · obtain ⟨k, hk⟩ := L.limbK t.2 l hl; exact ⟨k, fun _ => hk⟩
        · exact ⟨0, fun h => absurd h hl⟩
      choose g hg using hk
      refine ⟨fun l => g l * σ t.1 + f l, fun l hl => by simp [h1 l hl, hg l hl], ?_⟩
      rw [ev_cons, h2, ← L.limbSum t.2, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun p hp => by rw [hg p (mem_range.1 hp)]; simp; ring
  obtain ⟨f, h1, h2⟩ := key
  refine ⟨by simp [limbsOf], fun i hi => ?_⟩
  rw [L.limb_eq h2 i hi, ← h1 i hi, evs, limbsOf, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp only [List.getElem_map, List.getElem_range]
  exact ev_filter _

theorem spec_need (ok : Bool) : Spec X σ (need ok) fun _ => ok = true :=
  fun _ g => ⟨⟨(Bool.or_eq_false_iff.1 g.ok).1, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩,
    by simpa using (Bool.or_eq_false_iff.1 g.ok).2⟩

theorem spec_needK (l : List (Lc R)) : Spec X σ (needK X.O l) fun _ => ∀ a ∈ l, InK σ a :=
  (spec_need _).mono fun _ _ h a ha => ev_kv a (List.all_eq_true.1 h a ha)

theorem spec_join (w : List (Lc R)) : Spec X σ (join X.O w) fun v => w.length ≤ 4 ∧
    (∀ a ∈ w, InK σ a) ∧ ev σ v = ∑ p ∈ range 4, evs σ w p * X.O.y p := by
  refine (spec_need _).bind fun _ => .pure fun _ h => ?_
  obtain ⟨f, hf, hw⟩ := fits_vals (σ := σ) _ h
  simp only [fits, Bool.and_eq_true, decide_eq_true_eq, List.length_map, List.all_eq_true] at h
  refine ⟨h.1, fun a ha => ev_kv a (by simpa using h.2 _ (List.mem_map_of_mem ha)), ?_⟩
  rw [hw]
  refine sum_congr rfl fun p _ => ?_
  rw [← hf, at', evs]
  rcases hp : w[p]? with _ | a <;> simp [hp]

theorem spec_combK (xs : List (Lc R)) (ks : List ℕ) : Spec X σ (combK X.O xs ks) fun v =>
    (∀ a ∈ xs, InK σ a) ∧ ev σ v = comb X σ xs ks :=
  (spec_needK _).bind fun _ => .pure fun _ h => ⟨h, ev_lincombK _ _⟩

theorem spec_turns {ι α : Type} (f : α → ι → M R α) (I : List ι → α → Prop) (L : List ι)
    (h : ∀ done i rest b, L = done ++ i :: rest →
      Spec X σ (f b i) fun c => I done b → I (done ++ [i]) c) (l done : List ι) (a : α)
    (e : L = done ++ l) : Spec X σ (turns f l a) fun r => I done a → I L r := by
  induction l generalizing done a with
  | nil => exact .pure fun _ h => by simpa [e] using h
  | cons i l ih =>
    exact (h done i l a e).bind fun b =>
      (ih (done ++ [i]) b (by simp [e])).mono fun _ _ h2 h1 h0 => h2 (h1 h0)

theorem spec_eachFold {ι α : Type} (f : α → ι → M R α) (I : List ι → α → Prop) (l : List ι) (a : α)
    (h : ∀ done i rest b, l = done ++ i :: rest →
      Spec X σ (f b i) fun c => I done b → I (done ++ [i]) c) :
    Spec X σ (eachFold X.O l a f) fun r => I [] a → I l r :=
  (spec_turns _ I l (fun d i r b e => spec_flush.bind fun _ => (h d i r b e).mono fun _ _ h _ => h)
    l [] a rfl).bind fun _ => spec_flush.bind fun _ => .pure fun _ _ h => h

theorem spec_turns_val {ι α β : Type} (v : α → β) (F : β → ι → β) (f : α → ι → M R α) (l : List ι)
    (a : α) (h : ∀ b, ∀ i ∈ l, Spec X σ (f b i) fun c => v c = F (v b) i) :
    Spec X σ (turns f l a) fun r => v r = l.foldl F (v a) :=
  (spec_turns f (fun d b => v b = d.foldl F (v a)) l
    (fun _ i _ b e => (h b i (by simp [e])).mono fun _ _ h1 h0 => by simp [h1, h0]) l [] a rfl).mono
    fun _ _ h => h rfl

theorem spec_eachFold_val {ι α β : Type} (v : α → β) (F : β → ι → β) (f : α → ι → M R α) (l : List ι)
    (a : α) (h : ∀ b, ∀ i ∈ l, Spec X σ (f b i) fun c => v c = F (v b) i) :
    Spec X σ (eachFold X.O l a f) fun r => v r = l.foldl F (v a) :=
  (spec_eachFold f (fun d b => v b = d.foldl F (v a)) l a
    fun _ i _ b e => (h b i (by simp [e])).mono fun _ _ h1 h0 => by simp [h1, h0]).mono
    fun _ _ h => h rfl

theorem spec_scope {α : Type} {p : M R α} {Φ : α → Prop} (h : Spec X σ p Φ) :
    Spec X σ (scope X.O p) Φ :=
  spec_flush.bind fun _ => h.bind fun _ => spec_flush.bind fun _ => .pure fun _ _ h _ => h

theorem spec_hintE : Spec X σ (hintE X.O) fun _ => True :=
  fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, g.lin, g.pend, g.ran, g.ands⟩, trivial⟩

theorem spec_assertZero (a : Lc R) : Spec X σ (assertZero a) fun _ => ev σ a = 0 :=
  fun _ g => ⟨⟨g.ok, g.one, g.plain, g.grp, fun r hr => g.lin r (List.mem_cons_of_mem _ hr), g.pend,
    g.ran, g.ands⟩, g.lin _ List.mem_cons_self⟩

theorem spec_assertEq (a b : Lc R) : Spec X σ (assertEq X.O a b) fun _ => ev σ a = ev σ b :=
  (spec_assertZero _).mono fun _ _ h => by
    rw [ev_add] at h; linear_combination h - ev σ b * X.two

theorem spec_assertMulKE (a b c : Lc R) : Spec X σ (assertMulKE X.O a b c) fun _ =>
    InK σ a ∧ ev σ a * ev σ b = ev σ c :=
  (spec_needK _).bind fun _ => (spec_assertMul a b c).mono fun _ _ h hk => ⟨hk a (by simp), h⟩

theorem and_lt {m : ℕ} (n : ℕ) (h : m < 2 ^ 64) : m &&& n < 2 ^ 64 := Nat.and_le_left.trans_lt h

theorem spec_andWires (L : Laws X lb) (a b : Lc R) : Spec X σ (andWires X.O a b) fun w =>
    ∃ m n, Holds X σ a m ∧ Holds X σ b n ∧ Holds X σ w.1 m ∧ Holds X σ w.2.1 n ∧
      Holds X σ w.2.2 (m &&& n) :=
  spec_andSlot.bind fun s => (spec_eqK _ _).bind fun _ => (spec_eqK _ _).bind fun _ =>
    .pure fun _ h2 h1 h => by
      obtain ⟨m, hm, em⟩ := L.wdOnto (σ (andCol s 0))
      obtain ⟨n, hn, en⟩ := L.wdOnto (σ (andCol s 1))
      exact ⟨m, n, ⟨hm, by rw [← h1, ev_var, em]⟩, ⟨hn, by rw [← h2, ev_var, en]⟩,
        ⟨hm, by rw [ev_var, em]⟩, ⟨hn, by rw [ev_var, en]⟩,
        and_lt n hm, by rw [ev_var, h, ← em, ← en, L.band m hm n hn]⟩

theorem spec_and (L : Laws X lb) (a b : Lc R) : Spec X σ (and X.O a b) fun w =>
    ∃ m n, Holds X σ a m ∧ Holds X σ b n ∧ Holds X σ w (m &&& n) := fun s g =>
  have h := spec_andWires (σ := σ) L a b s g
  ⟨h.1, by obtain ⟨m, n, h1, h2, _, _, h3⟩ := h.2; exact ⟨m, n, h1, h2, h3⟩⟩

theorem spec_mul (a b : Lc R) : Spec X σ (mul X.O a b) fun c => ev σ c = ev σ a * ev σ b :=
  spec_hintE.bind fun c => (spec_assertMul a b c).bind fun _ => .pure fun _ h _ => h.symm

theorem spec_sq (a : Lc R) : Spec X σ (sq X.O a) fun c => ev σ c = ev σ a ^ 2 :=
  (spec_mul a a).mono fun _ _ h => by rw [h, pow_two]

theorem spec_mulAdd (a b d : Lc R) :
    Spec X σ (mulAdd X.O a b d) fun c => ev σ c = ev σ a * ev σ b + ev σ d :=
  spec_hintE.bind fun c => (spec_assertMul a b _).bind fun _ => .pure fun _ h _ => by
    rw [ev_add] at h; linear_combination -h - ev σ d * X.two

theorem spec_chainFrom (c : Lc R) (ab : List (Lc R × Lc R)) (prev : Lc R) :
    Spec X σ (chainFrom X.O c ab prev) fun _ =>
      (ab.map fun p => ev σ p.1 * ev σ p.2).sum + ev σ prev = ev σ c := by
  have last : ∀ ab prev, Spec X σ (group ab (add X.O c prev)) fun _ =>
      (ab.map fun p => ev σ p.1 * ev σ p.2).sum + ev σ prev = ev σ c := fun ab prev =>
    (spec_group _ _).mono fun _ _ h => by rw [ev_add] at h; linear_combination h + ev σ prev * X.two
  fun_induction chainFrom X.O c ab prev with
  | case1 ab prev => exact last ab prev
  | case2 ab prev _ ih =>
    refine spec_hintE.bind fun p => (spec_group _ _).bind fun _ => (ih p).mono fun _ _ h2 h1 _ => ?_
    rw [ev_add] at h1
    rw [← List.take_append_drop 16 ab, List.map_append, List.sum_append]
    linear_combination h1 + h2 + ev σ prev * X.two

@[simp] theorem evs_nil (i : ℕ) : evs σ ([] : List (Lc R)) i = 0 := by simp [evs]
@[simp] theorem evs_zero (a : Lc R) (l : List (Lc R)) : evs σ (a :: l) 0 = ev σ a := rfl
@[simp] theorem evs_succ (a : Lc R) (l : List (Lc R)) (i : ℕ) : evs σ (a :: l) (i + 1) = evs σ l i := rfl

theorem evs_past {l : List (Lc R)} {i : ℕ} (h : l.length ≤ i) : evs σ l i = 0 := by
  rw [evs, List.getD_eq_default _ _ h, ev_nil]

theorem evs_getElem {l : List (Lc R)} {i : ℕ} (h : i < l.length) : evs σ l i = ev σ l[i] := by
  rw [evs, List.getD_eq_getElem _ _ h]

theorem zip_sum (a b : List (Lc R)) : ((a.zip b).map fun p => ev σ p.1 * ev σ p.2).sum =
    ∑ i ∈ range a.length, evs σ a i * evs σ b i := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih => cases b <;> simp [sum_range_succ', ih, add_comm]

theorem spec_assertDot (a b : List (Lc R)) (c : Lc R) : Spec X σ (assertDot X.O a b c) fun _ =>
    a.length = b.length ∧ ∑ i ∈ range a.length, evs σ a i * evs σ b i = ev σ c :=
  (spec_need _).bind fun _ => (spec_chainFrom _ _ _).mono fun _ _ h hl =>
    ⟨by simpa using hl, by simpa [zip_sum] using h⟩

theorem spec_assertGroup (a b : List (Lc R)) (c : Lc R) : Spec X σ (assertGroup X.O a b c) fun _ =>
    a.length = b.length ∧ ∑ i ∈ range a.length, evs σ a i * evs σ b i = ev σ c :=
  (spec_need _).bind fun _ => (spec_assertDot a b c).mono fun _ _ h _ => h

theorem spec_dot (a b : List (Lc R)) : Spec X σ (dot X.O a b) fun c => a.length = b.length ∧
    ev σ c = ∑ i ∈ range a.length, evs σ a i * evs σ b i :=
  spec_hintE.bind fun c => (spec_assertDot a b c).bind fun _ => .pure fun _ h _ => ⟨h.1, h.2.symm⟩

theorem spec_fix (a : Lc R) : Spec X σ (fix X.O a) fun w => ev σ w = ev σ a :=
  spec_hintE.bind fun w => (spec_assertEq w a).bind fun _ => .pure fun _ h _ => h

theorem spec_split (L : Laws X lb) (a : Lc R) :
    Spec X σ (split X.O lb a) fun w => Tab σ w 4 (lb (ev σ a)) :=
  (spec_fix a).bind fun w => .pure fun _ h => h ▸ ev_limbs L w

theorem spec_inv (a : Lc R) : Spec X σ (inv X.O a) fun i => ev σ a ≠ 0 ∧ ev σ i = (ev σ a)⁻¹ :=
  spec_hintE.bind fun i => (spec_assertMul a i _).bind fun _ => .pure fun h1 h _ => by
    rw [ev_one h1] at h
    exact ⟨left_ne_zero_of_mul_eq_one h, eq_inv_of_mul_eq_one_right h⟩

theorem spec_sqrtHint (v : Lc R) :
    Spec X σ (sqrtHint X.O v) fun r => ∀ x, x ^ 2 = ev σ v ↔ x = ev σ r :=
  spec_hintE.bind fun r => (spec_assertMul r r v).bind fun _ => .pure fun _ h _ x =>
    ⟨fun e => sub_eq_zero.1 (mul_self_eq_zero.1 (by
      linear_combination e - h + (ev σ r * ev σ r - x * ev σ r) * X.two)),
      fun e => by rw [e, ← h, pow_two]⟩

theorem chunks_spec {α : Type} {n : ℕ} (hn : 0 < n) (f : ℕ) (l : List α) (h : l.length ≤ f) :
    (chunks n f l).length = (l.length + n - 1) / n ∧
      ∀ j, (chunks n f l).getD j [] = (l.drop (n * j)).take n := by
  induction f generalizing l with
  | zero =>
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (by omega)
    exact ⟨by simp [chunks, Nat.div_eq_of_lt (Nat.sub_one_lt hn.ne')], by simp [chunks]⟩
  | succ f ih =>
    unfold chunks
    split_ifs with he
    · obtain rfl := List.isEmpty_iff.1 he
      exact ⟨by simp [Nat.div_eq_of_lt (Nat.sub_one_lt hn.ne')], by simp⟩
    · have hl : 0 < l.length := List.length_pos_iff.2 (by simpa using he)
      have := ih (l.drop n) (by simp; omega)
      refine ⟨?_, fun j => ?_⟩
      · rw [List.length_cons, this.1, List.length_drop]
        by_cases c : l.length ≤ n
        · rw [Nat.sub_eq_zero_of_le c, Nat.div_eq_of_lt (by omega), eq_comm]
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        · rw [← Nat.add_div_right _ hn]; congr 1; omega
      · cases j with
        | zero => simp
        | succ j => rw [List.getD_cons_succ, this.2, List.drop_drop]; congr 2; ring

theorem bit_of_sq {x : R} (h : x * x = x) : x = 0 ∨ x = 1 :=
  (mul_eq_zero.1 (show x * (x - 1) = 0 by linear_combination h)).imp id sub_eq_zero.1

theorem spec_allBits (b : List (Lc R)) :
    Spec X σ (allBits X.O b) fun _ => ∀ a ∈ b, ev σ a = 0 ∨ ev σ a = 1 := by
  refine (spec_seq _ _ _ fun c _ => spec_assertBits c).bind fun _ => .pure fun _ h a ha => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have c := chunks_spec (by norm_num : 0 < 4) _ b le_rfl
  have hj : i / 4 < (chunks 4 b.length b).length := by rw [c.1]; omega
  refine bit_of_sq (forall_of h _ (List.getElem_mem hj) _ ?_)
  rw [← List.getD_eq_getElem _ [], c.2]
  refine List.mem_iff_getElem.2 ⟨i % 4, by simp; omega, ?_⟩
  simp only [List.getElem_take, List.getElem_drop]; congr 1; omega

theorem Laws.wd_zero (L : Laws X lb) : X.wd 0 = 0 := by
  simpa using L.wdXor 0 (by norm_num) 0 (by norm_num)

theorem exists_bits (L : Laws X lb) (f : ℕ → Bool) (e : ℕ) : ∃ n < 2 ^ e, (∀ i < e, n.testBit i = f i) ∧
    (e ≤ 64 → X.wd n = ∑ i ∈ range e, (if f i then 1 else 0) * X.wd (2 ^ i)) := by
  induction e with
  | zero => exact ⟨0, by simp, by simp, fun _ => by simp [L.wd_zero]⟩
  | succ e ih =>
    obtain ⟨n, hn, hb, hw⟩ := ih
    have up : n < 2 ^ (e + 1) := hn.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have top := Nat.testBit_lt_two_pow hn
    cases hf : f e
    · refine ⟨n, up, fun i hi => ?_, fun h => by simp [sum_range_succ, hf, hw (by omega)]⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      exacts [hb i h, by rw [top, hf]]
    · refine ⟨n ^^^ 2 ^ e, Nat.xor_lt_two_pow up (Nat.pow_lt_pow_right (by norm_num) (by omega)),
        fun i hi => ?_, fun h => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · simp [Nat.testBit_two_pow_of_ne h.ne', hb i h]
        · simp [top, hf]
      · rw [L.wdXor n (hn.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))) _
          (Nat.pow_lt_pow_right (by norm_num) (by omega)), hw (by omega), sum_range_succ]
        simp [hf]

theorem exists_spells (L : Laws X lb) (b : List (Lc R)) (h : ∀ a ∈ b, ev σ a = 0 ∨ ev σ a = 1) :
    ∃ n < 2 ^ b.length, Spells σ b b.length n ∧ (b.length ≤ 64 → algebraMap K R (X.wd n) =
      ∑ i ∈ range b.length, evs σ b i * algebraMap K R (X.wd (2 ^ i))) := by
  classical
  obtain ⟨n, hn, hb, hw⟩ := exists_bits L (fun i => decide (evs σ b i = 1)) b.length
  have e : ∀ i < b.length, evs σ b i = if decide (evs σ b i = 1) then 1 else 0 := fun i hi => by
    rcases h _ (List.getElem_mem hi) with t | t <;> simp [evs_getElem hi, t]
  refine ⟨n, hn, ⟨rfl, fun i hi => by simp only [hb i hi]; exact e i hi⟩, fun hl => ?_⟩
  rw [hw hl, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul, e i (mem_range.1 hi)]; simp

theorem comb_eq (L : Laws X lb) (xs : List (Lc R)) (ks : List ℕ) : comb X σ xs ks =
    ∑ i ∈ range xs.length, evs σ xs i * algebraMap K R (X.wd (ks.getD i 0)) := by
  unfold comb
  induction xs generalizing ks with
  | nil => simp
  | cons x xs ih => cases ks <;> simp [sum_range_succ', ih, add_comm, L.wd_zero]

theorem spec_bits (L : Laws X lb) (a : Lc R) :
    Spec X σ (bits X.O a) fun b => ∃ n, Holds X σ a n ∧ Spells σ b 64 n := by
  refine (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun out => (spec_combK _ _).bind fun s =>
    (spec_allBits out).bind fun _ => (spec_zeroK _).bind fun _ => .pure fun _ h0 hb hs ho => ?_
  have hl : out.length = 64 := by simpa using ho.length_eq.symm
  obtain ⟨n, hn, h1, h2⟩ := exists_spells L out hb
  rw [hl] at hn h1 h2
  refine ⟨n, ⟨hn, ?_⟩, h1⟩
  rw [ev_add, hs.2, comb_eq L, hl] at h0
  rw [h2 le_rfl, ← sum_congr rfl fun i hi => show evs σ out i * algebraMap K R
    (X.wd (((List.range 64).map (2 ^ ·)).getD i 0)) = _ by
      rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp]
  linear_combination h0 - (∑ i ∈ range 64, evs σ out i * algebraMap K R
    (X.wd (((List.range 64).map (2 ^ ·)).getD i 0))) * X.two

theorem Holds.eq (L : Laws X lb) {a : Lc R} {m n : ℕ} (h : Holds X σ a m) (hn : n < 2 ^ 64)
    (e : ev σ a = algebraMap K R (X.wd n)) : m = n :=
  L.wdInj h.1 hn ((algebraMap K R).injective (h.2.symm.trans e))

theorem spec_assertMasked (L : Laws X lb) (a : Lc R) (mask : ℕ) (hm : mask < 2 ^ 64) (want : ℕ)
    (hw : want < 2 ^ 64) : Spec X σ (assertMasked X.O a mask want) fun _ =>
      ∃ n, Holds X σ a n ∧ n &&& mask = want :=
  (spec_and L _ _).bind fun _ => (spec_eqK _ _).mono fun _ h1 e ⟨m, n, ha, hb, hx⟩ =>
    ⟨m, ha, by rw [← hb.eq L hm (ev_const h1 _)]; exact hx.eq L hw (e.trans (ev_const h1 _))⟩

theorem spec_prod (xs : List (Lc R)) :
    Spec X σ (prod X.O xs) fun c => ev σ c = (xs.map (ev σ)).prod := by
  cases xs with
  | nil => exact .pure fun h => by simp [ev_one h]
  | cons f r =>
    refine (spec_turns_val (ev σ) (fun p x => p * ev σ x) _ r f fun b i _ => spec_mul b i).mono
      fun _ _ h => ?_
    rw [h, List.map_cons, List.prod_cons]
    clear h
    generalize ev σ f = p
    induction r generalizing p with
    | nil => simp
    | cons x r ih => simp [ih, mul_assoc]

theorem prod_evs (l : List (Lc R)) : (l.map (ev σ)).prod = ∏ i ∈ range l.length, evs σ l i := by
  induction l with
  | nil => simp
  | cons x l ih => simp [prod_range_succ', ih, mul_comm]

theorem spec_eqEval (a b : List (Lc R)) : Spec X σ (eqEval X.O a b) fun c => a.length = b.length ∧
    ev σ c = ∏ i ∈ range a.length, (evs σ a i + evs σ b i + 1) :=
  (spec_need _).bind fun _ => (spec_prod _).mono fun _ h1 h hl => by
    have hl : a.length = b.length := by simpa using hl
    refine ⟨hl, ?_⟩
    rw [h, prod_evs, List.length_zipWith, ← hl, min_self]
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [evs_getElem (by simp; omega), evs_getElem hi, evs_getElem (hl ▸ hi), List.getElem_zipWith,
      ev_eq1 h1]

theorem spec_lerp (a b r : Lc R) : Spec X σ (lerp X.O a b r) fun c =>
    ev σ c = ev σ a + ev σ r * (ev σ a + ev σ b) :=
  (spec_mul _ _).bind fun _ => .pure fun _ h => by rw [ev_add, h, ev_add]

theorem spec_nextClaim (t c0 c2 r : Lc R) : Spec X σ (nextClaim X.O t c0 c2 r) fun c =>
    ev σ c = ev σ c0 + ev σ r * (ev σ t + ev σ c2 + ev σ r * ev σ c2) :=
  (spec_mul _ _).bind fun _ => (spec_mulAdd _ _ _).mono fun _ _ h hx => by
    rw [h, ev_add, ev_add, hx]; ring

end Aggregate.Iop.Fidelity
