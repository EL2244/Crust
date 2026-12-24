import Aggregate.Circuit.Proof.Fidelity.BoolRows
open Aggregate.Iop.Inner

open Finset

namespace Aggregate.Iop.Fidelity.BoolHalf

open Aggregate.Iop.Inner

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}
  {lb : R → ℕ → R} {C : Cn R} {B : Bool8 K R}

def selT (r b : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => b n * (r n + 1) + (r n + b n + 1) * selT r b n

theorem selT_congr (r : ℕ → R) {b b' : ℕ → R} {n : ℕ} (h : ∀ k < n, b k = b' k) :
    selT r b n = selT r b' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selT, selT, h n (by omega), ih fun k hk => h k (by omega)]

theorem selector_fold (r b : ℕ → R) (n : ℕ) (P S : R) :
    ((List.range n).reverse.foldl (fun (a : R × R) k =>
      (a.1 * (r k + b k + 1), a.2 + b k * (r k + 1) * a.1)) (P, S)).2 = S + P * selT r b n := by
  induction n generalizing P S with
  | zero => simp [selT]
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, ih, selT]
    ring

theorem sum_eqv (two : (2 : R) = 0) (r : ℕ → R) (n : ℕ) : ∑ j ∈ range (2 ^ n), eqv n r j = 1 := by
  induction n with
  | zero => simp [eqv]
  | succ n ih =>
    rw [show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, sum_range_add,
      sum_congr rfl fun j hj => eqv_low r (mem_range.1 hj),
      sum_congr rfl fun j hj => eqv_high r (mem_range.1 hj), ← sum_mul, ← sum_mul, ih]
    linear_combination r n * two

theorem selT_eq (two : (2 : R) = 0) (r : ℕ → R) (n m : ℕ) (h : m < 2 ^ n) :
    selT r (fun k => if m.testBit k then 1 else 0) n = ∑ j ∈ range m, eqv n r j := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := by simpa using h
            simp [selT]
  | succ n ih =>
    by_cases c : m < 2 ^ n
    · rw [selT, ih m c, Nat.testBit_lt_two_pow c,
        sum_congr rfl fun j hj => eqv_low r ((mem_range.1 hj).trans c), ← sum_mul]
      simp; ring
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have hj : j < 2 ^ n := by rw [pow_succ] at h; omega
      rw [selT, selT_congr r (b' := fun k => if j.testBit k then 1 else 0)
          (fun k hk => by rw [Nat.testBit_two_pow_add_gt hk]), ih j hj, sum_range_add,
        sum_congr rfl fun i hi => eqv_low r (mem_range.1 hi),
        sum_congr rfl fun i hi => eqv_high r ((mem_range.1 hi).trans hj), ← sum_mul, ← sum_mul,
        sum_eqv two, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hj]
      simp only [Bool.not_false, if_true]
      linear_combination (∑ i ∈ range j, eqv n r i) * two

theorem spec_selector (r b : List (Lc R)) : Spec X σ (selector X.O r b) fun c =>
    ev σ c = selT (evs σ r) (evs σ b) b.length := by
  refine (spec_eachFold_val (fun a : Lc R × Lc R => (ev σ a.1, ev σ a.2))
    (fun a k => (a.1 * (evs σ r k + evs σ b k + 1), a.2 + evs σ b k * (evs σ r k + 1) * a.1)) _ _ _
    fun a k _ => (spec_mul _ _).bind fun _ => (spec_mul _ _).bind fun _ => (spec_mul _ _).bind
      fun _ => .pure fun h1 hp h2 h0 => ?_).bind fun o => .pure fun h1 h => ?_
  · simp only [ev_add, hp, h2, h0, ev_eq1 h1, ev_one h1, evs]
  · have := congrArg Prod.snd h
    rw [selector_fold, ev_one h1] at this
    simpa using this

theorem rows_of_range {α : Type} {Φ : ℕ → α → Prop} {n : ℕ} {t : List α} (d : α)
    (h : List.Forall₂ Φ (List.range n) t) : t.length = n ∧ ∀ i < n, Φ i (t.getD i d) := by
  have hl : t.length = n := by simpa using h.length_eq.symm
  refine ⟨hl, fun i hi => ?_⟩
  rw [List.getD_eq_getElem _ _ (hl ▸ hi)]
  simpa using (List.forall₂_iff_get.1 h).2 i (by simpa using hi) (hl ▸ hi)

theorem spec_signerSelector (L : Laws X lb) (r : List (Lc R)) (s : Lc R) :
    Spec X σ (signerSelector X.O r s) fun c => ∃ m, Holds X σ s m ∧ 1 ≤ m ∧ m ≤ 2 ^ r.length ∧
      ev σ c = ∑ j ∈ range m, eqv r.length (evs σ r) j := by
  refine (spec_inv s).bind fun _ => (spec_each _ _ _ fun _ _ => spec_hintK).bind fun b =>
    (spec_each _ _ _ fun j _ => spec_allBits _).bind fun _ => (spec_combK _ _).bind fun t =>
    (spec_zeroK _).bind fun _ => (spec_each _ _ _ fun j _ => spec_zeroK _).bind fun _ =>
    (spec_each _ _ _ fun j _ => spec_assertMul _ _ _).bind fun _ => (spec_need _).bind fun _ =>
    (spec_selector _ _).mono fun c _ hc hn hcap hhi h0 ht hb ho hs => ?_
  set n := r.length
  have hn : n < 64 := by simpa using hn
  have hl : b.length = 64 := by simpa using ho.length_eq.symm
  have hb' : ∀ a ∈ b, ev σ a = 0 ∨ ev σ a = 1 := fun a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    refine forall_of hb (i / 4) (by simp; omega) _ (List.mem_iff_getElem.2 ⟨i % 4, by simp; omega, ?_⟩)
    simp only [List.getElem_take, List.getElem_drop]; congr 1; omega
  obtain ⟨m, hm, h1, h2⟩ := exists_spells L b hb'
  rw [hl] at hm h1 h2
  have hsm : ev σ s = algebraMap K R (X.wd m) := by
    rw [ev_add, ht.2, comb_eq L, hl] at h0
    rw [h2 le_rfl, ← sum_congr rfl fun i hi => show evs σ b i * algebraMap K R
      (X.wd (((List.range 64).map (2 ^ ·)).getD i 0)) = _ by
        rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp]
    linear_combination h0 - (∑ i ∈ range 64, evs σ b i * algebraMap K R
      (X.wd (((List.range 64).map (2 ^ ·)).getD i 0))) * X.two
  have off : ∀ i < 64, evs σ b i = 0 → m.testBit i = false := fun i hi e => by
    rw [h1.2 i hi] at e; simpa using e
  have high : ∀ i, n + 1 ≤ i → m.testBit i = false := fun i hi => by
    by_cases c : i < 64
    · refine off i c ?_
      have := forall_of hhi (i - (n + 1)) (by simp; omega)
      rwa [Nat.add_sub_cancel' hi] at this
    · exact Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hle : m ≤ 2 ^ n := by
    cases top : m.testBit n
    · refine (Nat.lt_pow_two_of_testBit _ fun i hi => ?_).le
      rcases hi.eq_or_lt with e | e
      exacts [e ▸ top, high i e]
    · refine (Nat.eq_of_testBit_eq fun i => ?_).le
      rcases lt_trichotomy i n with e | e | e
      · rw [Nat.testBit_two_pow_of_ne e.ne']
        refine off i (by omega) ?_
        have := forall_of hcap i (by simpa using e)
        have one : ev σ (nth b n) = 1 := (h1.2 n hn).trans (by simp [top])
        rw [one, one_mul] at this
        exact this
      · rw [e, top, Nat.testBit_two_pow_self]
      · rw [Nat.testBit_two_pow_of_ne e.ne, high i e]
  refine ⟨m, ⟨hm, hsm⟩, Nat.pos_of_ne_zero fun e => hs.1 (by rw [hsm, e, L.wd_zero, map_zero]), hle, ?_⟩
  rw [hc, List.length_take, hl, min_eq_left (by omega),
    selT_congr _ (b' := fun k => if m.testBit k then 1 else 0)
      (fun k hk => (evs_take hk).trans (h1.2 k (by omega))),
    selT_eq X.two _ _ _ (hle.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))]
  exact sum_congr rfl fun j hj => by
    rw [eqv_low _ ((mem_range.1 hj).trans_le hle), evs_past le_rfl, add_zero, mul_one]

theorem sum_evs (l : List (Lc R)) : (l.map (ev σ)).sum = ∑ i ∈ range l.length, evs σ l i := by
  induction l with
  | nil => simp
  | cons x l ih => simp [sum_range_succ', ih, add_comm, evs]

theorem prod_zipIdx (l : List (Lc R)) (f : Lc R × ℕ → Lc R) :
    ((l.zipIdx.map f).map (ev σ)).prod = ∏ k ∈ range l.length, ev σ (f (nth l k, k)) := by
  rw [prod_evs, List.length_map, List.length_zipIdx]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [evs_getElem (by simpa using hi), nth, List.getD_eq_getElem _ _ hi]
  simp

theorem prod_eq1 (h1 : σ (stmt 0) = 1) (a b : List (Lc R)) {n : ℕ} (ha : a.length = n)
    (hb : n ≤ b.length) : ((List.zipWith (eq1 X.O) a b).map (ev σ)).prod =
      ∏ k ∈ range n, (1 + evs σ a k + evs σ b k) := by
  rw [prod_evs, List.length_zipWith, ha, min_eq_left hb]
  refine prod_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [evs_getElem (by simp; omega), evs_getElem (ha ▸ hi), evs_getElem (hi.trans_le hb),
    List.getElem_zipWith, ev_eq1 h1]
  ring

theorem spec_msgAt (L : Laws X lb) (words zc : List (Lc R)) :
    Spec X σ (msgAt X.O words zc) fun c => words.length = 27 → zc.length = 20 →
      ∃ w : ℕ → BitVec 64, (∀ i < 27, Holds X σ (words.getD i []) (w i).toNat) ∧
        ev σ c = Inner.msgAt w (evs σ zc) := by
  refine (spec_eqWires _).bind fun es => (spec_each _ (fun i c => ∃ n, Holds X σ (nth words i) n ∧
    (σ (stmt 0) = 1 → ev σ c = (∑ b ∈ range 64, (if n.testBit b then 1 else 0) * evs σ es b) *
      eqv (zc.drop 7).length (drop 7 (evs σ zc)) (pos i) *
      if i < 26 then evs σ zc 6 else 1 + evs σ zc 6)) _ fun i _ => (spec_bits L _).bind fun b =>
      (spec_dot _ _).bind fun d => (spec_prod _).mono fun c _ hc hd ⟨n, hn, hb⟩ =>
        ⟨n, hn, fun h1 => ?_⟩).bind fun t => .pure fun h1 ht he hw hz => ?_
  · rw [hc, List.map_append, List.prod_append, prod_zipIdx]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hd.2, hb.1, sum_congr rfl fun k hk => by rw [hb.2 k (mem_range.1 hk)], eqv,
      prod_congr rfl fun k _ => show ev σ (if (pos i).testBit k then nth (zc.drop 7) k else
        add X.O (nth (zc.drop 7) k) (one X.O)) = if (pos i).testBit k then drop 7 (evs σ zc) k else
        1 + drop 7 (evs σ zc) k by
          split_ifs <;> simp only [ev_add, ev_one h1, ev_nth, evs_drop, drop, add_comm]]
    split_ifs <;> simp only [ev_add, ev_one h1, ev_nth] <;> ring
  · rw [hw] at ht
    obtain ⟨hl, ht⟩ := rows_of_range [] ht
    choose! n hn using ht
    refine ⟨fun i => BitVec.ofNat 64 (n i), fun i hi => ?_, ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hn i hi).1.1]; exact (hn i hi).1
    · rw [ev_sum, sum_evs, hl, Inner.msgAt]
      refine sum_congr rfl fun i hi => ?_
      rw [evs, (hn i (mem_range.1 hi)).2 h1, List.length_drop, hz]
      rw [List.length_take, hz, show min 6 20 = 6 from rfl] at he
      congr 2
      refine sum_congr rfl fun b hb => ?_
      have hb := mem_range.1 hb
      rw [he.2 b hb, eqv_congr (q := evs σ zc) fun k hk => evs_take hk, BitVec.getLsbD_ofNat]
      simp [hb]

theorem spec_bindWeight (L : Laws X lb) (F : FitsR X C B) (p1w : List (Lc R)) (al5 : Lc R)
    (ps pj : List (Lc R)) : Spec X σ (bindWeight X.O p1w al5 ps pj) fun c => ∀ p q : ℕ → R,
      Tab σ pj 13 p → Tab σ ps 6 (drop 13 p) → Tab σ p1w 13 q →
      ev σ c = ev σ al5 * B.sampleWeight q p :=
  (spec_prodLoop _).mono fun c h1 h p q hj hs hq => by
    rw [h, List.map_append, List.map_append, List.prod_append, List.prod_append, prod_zipIdx,
      prod_eq1 h1 _ _ hq.1 hj.1.ge, hs.1, Bool8.sampleWeight, eqPt,
      prod_congr (s₁ := range 13) rfl fun k hk => show 1 + evs σ p1w k + evs σ pj k = 1 + q k + p k by
        rw [hq.2 k (mem_range.1 hk), hj.2 k (mem_range.1 hk)],
      prod_congr (s₁ := range 6) rfl fun k hk => show ev σ (add X.O (one X.O) (scale X.O (nth ps k)
        (X.O.ck (1 ^^^ 2 ^ 2 ^ k)))) = 1 + p (13 + k) * (1 + algebraMap K R B.x ^ 2 ^ k) by
          have hk := mem_range.1 hk
          have e : 2 ^ k < 64 := (Nat.pow_lt_pow_right (by norm_num) hk : 2 ^ k < 2 ^ 6)
          rw [ev_add, ev_one h1, ev_scale, ev_nth, hs.2 k hk, X.ck, L.wdXor 1 (by norm_num) _
            (Nat.pow_lt_pow_right (by norm_num) e), X.one, F.x _ e, map_add, map_one, map_pow, drop]]
    simp [mul_comm]

theorem spec_linkWeight (eval : List (Lc R) → List (Lc R) → M R (Lc R)) (l : Link R) (lw : Lc R)
    (ps pj : List (Lc R)) (Φ : Lc R → Prop) (he : Spec X σ (eval ps (pj.take l.logLen)) Φ) :
    Spec X σ (linkWeight X.O eval l lw ps pj) fun c => ∃ e, Φ e ∧ ∀ p : ℕ → R, l.base = 7168 →
      l.logLen ≤ 13 → Tab σ pj 13 p → ev σ c = ev σ lw * (ev σ e *
        ∏ k ∈ Ico l.logLen 13, if (7168 : ℕ).testBit k then p k else 1 + p k) :=
  he.bind fun e => (spec_prod _).mono fun c h1 h hΦ => ⟨e, hΦ, fun p hb hl hj => by
    rw [h, List.map_append, List.prod_append, prod_evs, List.length_map, List.length_range',
      prod_Ico_eq_prod_range, hb,
      prod_congr rfl fun k hk => show evs σ ((List.range' l.logLen (13 - l.logLen)).map fun k =>
        if (7168 : ℕ).testBit k then nth pj k else add X.O (nth pj k) (one X.O)) k =
        if (7168 : ℕ).testBit (l.logLen + k) then p (l.logLen + k) else 1 + p (l.logLen + k) by
          have hk := mem_range.1 hk
          rw [evs_getElem (by simpa using hk), List.getElem_map, List.getElem_range', one_mul]
          have e := hj.2 _ (show l.logLen + k < 13 by omega)
          split_ifs
          exacts [e, by rw [ev_add, ev_one h1, ev_nth, e, add_comm]]]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring⟩

end Aggregate.Iop.Fidelity.BoolHalf
