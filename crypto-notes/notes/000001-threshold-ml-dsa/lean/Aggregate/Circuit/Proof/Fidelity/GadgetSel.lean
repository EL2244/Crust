import Aggregate.Circuit.Proof.Fidelity.GadgetTab
import Aggregate.Circuit.Statement.Fidelity.Values

open Finset

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem exists_bit {i n e : ℕ} (hi : i < 2 ^ e) (hn : n < 2 ^ e) (h : i ≠ n) :
    ∃ b < e, i.testBit b ≠ n.testBit b := by
  by_contra c
  push Not at c
  refine h (Nat.eq_of_testBit_eq fun b => ?_)
  by_cases hb : b < e
  · exact c b hb
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.1 hb)
    rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]

theorem eqv_bits (X : Model K R) {b : List (Lc R)} {e n i : ℕ} (h : Spells σ b e n) (hn : n < 2 ^ e)
    (hi : i < 2 ^ e) : eqv e (evs σ b) i = if i = n then 1 else 0 := by
  split_ifs with c
  · refine prod_eq_one fun k hk => ?_
    simp only [h.2 k (mem_range.1 hk), c]
    cases n.testBit k <;> simp
  · obtain ⟨k, hk, d⟩ := exists_bit hi hn c
    refine prod_eq_zero (mem_range.2 hk) ?_
    simp only [h.2 k hk]
    revert d
    cases i.testBit k <;> cases n.testBit k <;> simp
    linear_combination X.two

theorem mono_bits {b : List (Lc R)} {e n s : ℕ} (h : Spells σ b e n) (hs : s < 2 ^ e) :
    overBits (fun k t => if t then evs σ b k else 1) e s = if s &&& n = s then 1 else 0 := by
  split_ifs with c
  · refine prod_eq_one fun k hk => ?_
    have := congrArg (·.testBit k) c
    simp only [Nat.testBit_and] at this
    simp only [h.2 k (mem_range.1 hk)]
    revert this
    cases s.testBit k <;> cases n.testBit k <;> simp
  · obtain ⟨k, hk, d⟩ := exists_bit (Nat.and_le_left.trans_lt hs) hs c
    refine prod_eq_zero (mem_range.2 hk) ?_
    simp only [h.2 k hk]
    rw [Nat.testBit_and] at d
    revert d
    cases s.testBit k <;> cases n.testBit k <;> simp

theorem spec_monomials (b : List (Lc R)) : Spec X σ (turns (monomials X.O) b [one X.O]) fun m =>
    Tab σ m (2 ^ b.length) (overBits (fun k t => if t then evs σ b k else 1) b.length) := by
  refine (spec_turns _ (fun d u => Tab σ u (2 ^ d.length)
    (overBits (fun k t => if t then evs σ d k else 1) d.length)) b (fun d x _ m _ => ?_) b [] _ rfl).mono
    fun _ h1 h => h ⟨rfl, fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      simp [overBits, ev_one h1]⟩
  refine (spec_seq _ (fun a c => ev σ c = ev σ a * ev σ x) _ fun a _ => spec_mulKK a x).bind
    fun hi => .pure fun _ h hm => ?_
  have h := tab_of_map (f := (· * ev σ x)) h
  have e : ∀ i, overBits (fun k t => if t then evs σ (d ++ [x]) k else 1) d.length i =
      overBits (fun k t => if t then evs σ d k else 1) d.length i :=
    overBits_congr fun k hk => by simp only [evs_append_left hk]
  have top : evs σ (d ++ [x]) d.length = ev σ x := evs_append_right d [x] 0
  have pos := Nat.two_pow_pos d.length
  rw [List.length_append, List.length_singleton]
  refine Tab.double (g := fun i => evs σ m i * ev σ x) hm ⟨by simp [h.1, hm.1]; omega, fun i hi => ?_⟩
    fun i hi => ?_
  · cases i with
    | zero => simp [hm.2 0 pos, overBits]
    | succ i =>
      simp only [evs_succ, h.2 i (by simp [hm.1]; omega)]
      rw [← List.drop_one, evs_drop, add_comm]
  · rw [overBits_low _ hi, overBits_high _ hi, e, hm.2 i hi]; simp [top]

theorem spec_selectors (b : List (Lc R)) : Spec X σ (selectors X.O b) fun sel =>
    ∀ n < 2 ^ b.length, Spells σ b b.length n → Sel σ sel b.length n := by
  unfold selectors Sel
  split_ifs
  · exact (spec_onehot b).mono fun _ _ h n hn hs => h.congr fun i hi => eqv_bits X hs hn hi
  · refine (spec_monomials b).bind fun m => .pure fun _ h n _ hs => ⟨by simp [h.1], fun i hi => ?_⟩
    rw [← List.drop_one, evs_drop, add_comm, h.2 _ (by omega), mono_bits hs (by omega)]

def cornerVal (u : ℕ → R) : ℕ → ℕ → R
  | 0, s => u s
  | k + 1, s => if s.testBit k then cornerVal u k s + cornerVal u k (s ^^^ 2 ^ k) else cornerVal u k s

theorem ev_corners (v : ℕ → Lc R) (k s : ℕ) :
    ev σ (corners X.O v k s) = cornerVal (fun s => ev σ (v s)) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => unfold corners cornerVal; split_ifs <;> simp only [ev_add, ih]

theorem corner_sum (two : (2 : R) = 0) (u : ℕ → R) {e n : ℕ} (he : e ≤ 3) (hn : n < 2 ^ e) :
    ∑ s ∈ range (2 ^ e - 1), (if (s + 1) &&& n = s + 1 then 1 else 0) * cornerVal u e (s + 1) =
      u n + cornerVal u e 0 := by
  have four : (4 : R) = 0 := by linear_combination 2 * two
  have three : (3 : R) = 1 := by linear_combination two
  have seven : (7 : R) = 1 := by linear_combination 3 * two
  interval_cases e <;> norm_num at hn <;> (try subst hn) <;> (try interval_cases n) <;>
    simp +decide [cornerVal, sum_range_succ] <;> ring_nf <;> simp [two, three, four, seven]

theorem join_inj {w v : List (Lc R)} (hw : ∀ a ∈ w, InK σ a) (hv : ∀ a ∈ v, InK σ a)
    (h : ∑ p ∈ range 4, evs σ w p * X.O.y p = ∑ p ∈ range 4, evs σ v p * X.O.y p) :
    ∀ p < 4, evs σ w p = evs σ v p := by
  have k : ∀ l : List (Lc R), (∀ a ∈ l, InK σ a) → ∀ p, ∃ k, evs σ l p = algebraMap K R k := by
    intro l hl p
    by_cases c : p < l.length
    · rw [evs_getElem c]; exact hl _ (List.getElem_mem c)
    · exact ⟨0, by rw [evs_past (not_lt.1 c), map_zero]⟩
  choose f hf using k w hw
  choose g hg using k v hv
  have := X.free (fun p => f p - g p) (by
    simp only [map_sub, sub_mul, sum_sub_distrib, ← hf, ← hg, h, sub_self])
  intro p hp
  rw [hf, hg, sub_eq_zero.1 (this p hp)]

theorem spec_selectedAt (e : ℕ) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R))
    (o : ℕ) : Spec X σ (selectedAt X.O e sel ent cur o) fun _ => ∀ n < 2 ^ e, Sel σ sel e n →
      ent.length = 2 ^ e → ∀ p < 4, o + p < 7 → evs σ cur (o + p) = evs σ (ent.getD n []) (o + p) := by
  refine (spec_seq _ _ _ fun d _ => spec_join _).bind fun v => (spec_join _).bind fun x =>
    Spec.mono (Φ := fun _ => ∀ n < 2 ^ e, Sel σ sel e n → ev σ x = evs σ v n) ?_
      fun _ _ h hx hv n hn hs hl p hp ho => ?_
  · unfold Sel
    dsimp only
    split_ifs with c3 c1
    · refine (spec_assertDot _ _ _).mono fun _ _ h n hn hs => ?_
      rw [← h.2, hs.1, sum_eq_single n (fun i hi d => by simp [hs.2 i (mem_range.1 hi), d])
        (fun d => absurd (mem_range.2 hn) d)]
      simp [hs.2 n hn]
    · refine (spec_assertMulKE _ _ _).mono fun _ _ h n hn hs => ?_
      have t := corner_sum X.two (evs σ v) (not_lt.1 c3) hn
      have h := h.2
      subst c1
      rw [ev_add, ev_corners, ev_corners] at h
      rw [show 2 ^ 1 - 1 = 1 from rfl, sum_range_one] at t
      exact add_right_cancel (h.symm.trans ((congrArg (· * _) (hs.2 0 (by norm_num))).trans t))
    · refine (spec_assertGroup _ _ _).mono fun _ _ h n hn hs => ?_
      have t := corner_sum X.two (evs σ v) (not_lt.1 c3) hn
      have h := h.2
      rw [ev_add, ev_corners, hs.1] at h
      refine add_right_cancel (h.symm.trans (Eq.trans (sum_congr rfl fun s hs' => ?_) t))
      have hs' := mem_range.1 hs'
      rw [hs.2 s hs', evs_getElem (by simpa using hs')]
      simp only [List.getElem_map, List.getElem_range, ev_corners]; rfl
  · have hn' : n < ent.length := hl ▸ hn
    have t := (List.forall₂_iff_get.1 hv).2 n hn' (hv.length_eq ▸ hn')
    simp only [List.get_eq_getElem] at t
    have h := h n hn hs
    rw [evs_getElem (hv.length_eq ▸ hn'), t.2.2, hx.2.2] at h
    have := join_inj hx.2.1 t.2.1 h p hp
    rwa [evs_take hp, evs_take hp, evs_drop, evs_drop, evs_take ho, evs_take ho,
      ← List.getD_eq_getElem _ [] hn'] at this

theorem spec_selected (e : ℕ) (sel : List (Lc R)) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    Spec X σ (selected X.O e sel ent cur) fun _ => ∀ n < 2 ^ e, Sel σ sel e n →
      ent.length = 2 ^ e → ∀ i < 7, evs σ cur i = evs σ (ent.getD n []) i := by
  unfold selected
  split_ifs with c
  · refine (spec_seq _ _ _ fun i _ => spec_eqK _ _).bind fun _ => .pure fun _ h n hn _ _ i hi => ?_
    obtain rfl : n = 0 := by simpa [c] using hn
    exact forall_of h i (by simpa using hi)
  · refine (spec_seq _ _ _ fun o _ => spec_selectedAt e sel ent cur o).bind fun _ =>
      .pure fun _ h n hn hs hl i hi => ?_
    by_cases d : i < 4
    · simpa using forall_of h 0 (by simp) n hn hs hl i d (by omega)
    · have := forall_of h 4 (by simp) n hn hs hl (i - 4) (by omega) (by omega)
      rwa [show 4 + (i - 4) = i by omega] at this

theorem spec_twoBits (L : Laws X lb) (a b : Lc R) : Spec X σ (twoBits X.O a b) fun p =>
    InK σ a → InK σ b →
    (ev σ a = 0 ∨ ev σ a = 1) ∧ (ev σ b = 0 ∨ ev σ b = 1) ∧ ev σ p = ev σ a * ev σ b := by
  refine spec_hintK.bind fun p => (spec_assertMul _ _ _).bind fun _ =>
    .pure fun _ h ⟨v, hv⟩ ⟨x, hx⟩ ⟨z, hz⟩ => ?_
  simp only [ev_add, ev_scale, hv, ev_var, hx, hz, L.yPow 2 (by norm_num)] at h ⊢
  have t := X.free (fun i => if i = 0 then x * x - x else if i = 3 then z * z - z else x * z - σ v) (by
    simp only [sum_range_succ, sum_range_zero, L.yPow 0 (by norm_num), L.yPow 2 (by norm_num),
      L.yPow 3 (by norm_num)]
    simp
    linear_combination h)
  have t0 := congrArg (algebraMap K R) (t 0 (by norm_num))
  have t1 := congrArg (algebraMap K R) (t 1 (by norm_num))
  have t3 := congrArg (algebraMap K R) (t 3 (by norm_num))
  simp only [map_zero] at t0 t1 t3
  norm_num [-map_eq_zero] at t0 t1 t3
  exact ⟨bit_of_sq (by linear_combination t0), bit_of_sq (by linear_combination t3),
    by linear_combination -t1⟩

theorem spec_newSel (L : Laws X lb) (e : ℕ) (b : List (Lc R)) : Spec X σ (newSel X.O e b) fun sel =>
    b.length = e → (∀ a ∈ b, InK σ a) → ∃ n < 2 ^ e, Spells σ b e n ∧ Sel σ sel e n := by
  unfold newSel
  split_ifs with c
  · refine (spec_twoBits L _ _).bind fun p => .pure fun _ h hl hk => ?_
    subst c
    obtain ⟨x, z, rfl⟩ := List.length_eq_two.1 hl
    have h := h (hk x (by simp)) (hk z (by simp))
    obtain ⟨n, hn, hs, _⟩ := exists_spells L [x, z] (by simpa using ⟨h.1, h.2.1⟩)
    refine ⟨n, hn, hs, ?_⟩
    have e0 := hs.2 0 (by simp)
    have e1 := hs.2 1 (by simp)
    have e2 := h.2.2
    have hn : n < 4 := hn
    refine (if_neg (by norm_num)).mpr ⟨rfl, fun i hi => ?_⟩
    have hi : i < 3 := hi
    simp only [List.getD_cons_zero, List.getD_cons_succ, evs_zero, evs_succ] at e0 e1 e2 ⊢
    interval_cases i <;> interval_cases n <;> simp +decide [e0, e1, e2]
  · refine (spec_allBits b).bind fun _ => (spec_selectors b).mono fun _ _ h hb hl _ => ?_
    obtain ⟨n, hn, hs, _⟩ := exists_spells L b hb
    exact hl ▸ ⟨n, hn, hs, h n hn hs⟩

theorem spec_selectNew (L : Laws X lb) (e : ℕ) (ent : List (List (Lc R))) (cur : List (Lc R)) :
    Spec X σ (selectNew X.O e ent cur) fun r => ent.length = 2 ^ e ∧ ∃ n < 2 ^ e, Spells σ r.1 e n ∧
      Sel σ r.2 e n ∧ ∀ i < 7, evs σ cur i = evs σ (ent.getD n []) i :=
  (spec_need _).bind fun _ => (spec_seq _ _ _ fun _ _ => spec_hintK).bind fun b =>
    (spec_newSel L e b).bind fun sel => (spec_selected e sel ent cur).bind fun _ =>
    .pure fun _ h4 h3 h2 h1 => by
      have hl : ent.length = 2 ^ e := by simpa using h1
      obtain ⟨n, hn, hs, ht⟩ := h3 (by simpa using h2.length_eq.symm) fun a ha => by
        obtain ⟨v, rfl⟩ := forall_right h2 a ha
        exact ⟨_, ev_var v⟩
      exact ⟨hl, n, hn, hs, ht, h4 n hn ht hl⟩

theorem shifts (a : ℕ → R) (n : ℕ) (u : ℕ → R) (e : ℕ) :
    (List.range n).reverse.foldl (fun u k e => a k * (u e + u (e + 2 ^ k)) + u e) u e =
      ∑ m ∈ range (2 ^ n), eqv n a m * u (e + m) := by
  induction n generalizing u with
  | zero => simp [eqv]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, pow_succ, mul_two, sum_range_add, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    rw [eqv_low _ (mem_range.1 hm), eqv_high _ (mem_range.1 hm),
      show e + (2 ^ n + m) = e + m + 2 ^ n by ring]
    ring

theorem spec_correlate (a s : List (Lc R)) : Spec X σ (correlate X.O a s) fun t =>
    Tab σ t 64 fun d => ∑ z ∈ range 64, eqv 6 (evs σ a) ((z + d) % 64) * evs σ s z := by
  refine (spec_eachFold_val (fun t e => evs σ t (e % 64))
    (fun u k e => evs σ a k * (u e + u (e + 2 ^ k)) + u e) _ _ s fun b k _ => ?_).bind
    fun t => .pure fun _ h => ⟨by simp, fun d hd => ?_⟩
  · refine (spec_each_tab 64 _ (fun e => evs σ a k * (evs σ b e + evs σ b ((e + 2 ^ k) % 64)) +
      evs σ b e) fun e _ => (spec_mulAdd _ _ _).mono fun _ _ h => by rw [h, ev_add]; rfl).mono
      fun u _ h => funext fun e => ?_
    simp only [h.2 _ (Nat.mod_lt e (by norm_num)), Nat.mod_add_mod]
  · rw [evs_getElem (by simpa using hd)]
    simp only [List.getElem_map, List.getElem_range]
    refine (congrFun h (64 - d)).trans ((shifts (evs σ a) 6 _ _).trans ?_)
    refine sum_nbij' (fun m => (64 - d + m) % 64) (fun z => (z + d) % 64) ?_ ?_ ?_ ?_ ?_ <;>
      intro i hi <;> simp only [mem_range] at hi ⊢
    · omega
    · omega
    · omega
    · omega
    · rw [show ((64 - d + i) % 64 + d) % 64 = i by omega]

theorem spec_horner (step : ℕ) (ch : List (Lc R)) (x : ℕ → Hx R) :
    Spec X σ (horner X.O step ch x) fun c => ev σ c = twisted step (evs σ ch) fun i => (x i).val σ := by
  have top : ∀ y, Spec X σ (hornerTop X.O y) fun c => ev σ c = y.val σ := fun y => by
    cases y
    exacts [.pure fun _ => rfl, spec_mul _ _]
  have one : ∀ g s y, Spec X σ (hornerStep X.O g s y) fun c =>
      ev σ c = ev σ g * ev σ s + y.val σ := fun g s y => by
    cases y
    · exact spec_mulAdd _ _ _
    · exact spec_hintE.bind fun o => (spec_assertGroup _ _ o).bind fun _ => .pure fun _ h _ => by
        simpa [sum_range_succ, Hx.val] using h.2.symm
  refine (top _).bind fun t => (spec_eachFold_val (ev σ)
    (fun acc i => evs σ ch (i / step) * acc ^ 2 + (x i).val σ) _ _ t fun b i _ =>
      (spec_sq b).bind fun s => (one _ s _).mono fun _ _ h hs => by rw [h, hs]; rfl).mono
    fun _ _ h ht => by rw [h, ht]; rfl

theorem spec_rsTarget (step : ℕ) (tab : ℕ → List ℕ) (ch s : List (Lc R)) :
    Spec X σ (rsTarget X.O step tab ch s) fun c =>
      ev σ c = twisted step (evs σ ch) fun i => comb X σ s (tab i) := by
  refine (spec_each_tab 64 _ (fun i => comb X σ s (tab i)) fun i _ =>
    (spec_fix _).mono fun _ _ h => h.trans (ev_lincombK _ _)).bind fun u =>
    (spec_horner _ _ _).mono fun _ _ h hu => ?_
  have e : ∀ i < 64, (Hx.lin (u.getD i [])).val σ = comb X σ s (tab i) := hu.2
  rw [h, twisted, twisted, e 63 (by norm_num)]
  exact List.foldl_ext _ _ _ fun acc i hi => by rw [e i (by simp at hi; omega)]

end Aggregate.Iop.Fidelity
