import Aggregate.Circuit.Proof.Fidelity.Gadget
import Aggregate.Outer.Statement.Opening

open Finset

namespace Aggregate.Iop.Fidelity

variable {K R : Type} [Field K] [Field R] [Algebra K R] {X : Model K R} {σ : ℕ → K}

def overBits (φ : ℕ → Bool → R) (k i : ℕ) : R := ∏ b ∈ range k, φ b (i.testBit b)

theorem overBits_low (φ : ℕ → Bool → R) {k i : ℕ} (h : i < 2 ^ k) :
    overBits φ (k + 1) i = overBits φ k i * φ k false := by
  rw [overBits, prod_range_succ, Nat.testBit_lt_two_pow h]; rfl

theorem overBits_high (φ : ℕ → Bool → R) {k j : ℕ} (h : j < 2 ^ k) :
    overBits φ (k + 1) (2 ^ k + j) = overBits φ k j * φ k true := by
  rw [overBits, prod_range_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  congr 1
  exact prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)]

theorem overBits_congr {φ ψ : ℕ → Bool → R} {k : ℕ} (h : ∀ b < k, φ b = ψ b) (i : ℕ) :
    overBits φ k i = overBits ψ k i := prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem eqv_low (p : ℕ → R) {k i : ℕ} (h : i < 2 ^ k) : eqv (k + 1) p i = eqv k p i * (1 + p k) :=
  overBits_low (fun b t => if t then p b else 1 + p b) h

theorem eqv_high (p : ℕ → R) {k i : ℕ} (h : i < 2 ^ k) :
    eqv (k + 1) p (2 ^ k + i) = eqv k p i * p k :=
  overBits_high (fun b t => if t then p b else 1 + p b) h

theorem eqv_congr {n : ℕ} {p q : ℕ → R} (h : ∀ b < n, p b = q b) (i : ℕ) : eqv n p i = eqv n q i :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem evs_take {r : List (Lc R)} {k b : ℕ} (h : b < k) : evs σ (r.take k) b = evs σ r b := by
  simp [evs, h]

theorem evs_drop (r : List (Lc R)) (k b : ℕ) : evs σ (r.drop k) b = evs σ r (k + b) := by
  simp [evs]

theorem evs_append_left {a b : List (Lc R)} {i : ℕ} (h : i < a.length) :
    evs σ (a ++ b) i = evs σ a i := by rw [evs, evs, List.getD_append _ _ _ _ h]

theorem evs_append_right (a b : List (Lc R)) (i : ℕ) : evs σ (a ++ b) (a.length + i) = evs σ b i := by
  rw [evs, evs, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

theorem eqv_halves (r : List (Lc R)) {k : ℕ} (h : k ≤ r.length) (i : ℕ) :
    eqv (r.take k).length (evs σ (r.take k)) (i % 2 ^ k) *
      eqv (r.drop k).length (evs σ (r.drop k)) (i / 2 ^ k) = eqv r.length (evs σ r) i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  rw [List.length_take, List.length_drop, min_eq_left h, hm, Nat.add_sub_cancel_left]
  unfold eqv
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun b hb => by
      simp [Nat.testBit_mod_two_pow, mem_range.1 hb, evs_take (mem_range.1 hb)]
  · exact prod_congr rfl fun b _ => by rw [Nat.testBit_div_two_pow, evs_drop, add_comm b k]

theorem Tab.congr {t : List (Lc R)} {n : ℕ} {f g : ℕ → R} (h : Tab σ t n f) (e : ∀ i < n, f i = g i) :
    Tab σ t n g := ⟨h.1, fun i hi => (h.2 i hi).trans (e i hi)⟩

theorem Tab.double {a b : List (Lc R)} {k : ℕ} {f g h : ℕ → R} (ha : Tab σ a (2 ^ k) f)
    (hb : Tab σ b (2 ^ k) g) (e : ∀ i < 2 ^ k, f i = h i ∧ g i = h (2 ^ k + i)) :
    Tab σ (a ++ b) (2 ^ (k + 1)) h := by
  refine ⟨by simp [ha.1, hb.1, pow_succ]; ring, fun i hi => ?_⟩
  by_cases c : i < 2 ^ k
  · rw [evs_append_left (ha.1 ▸ c), ha.2 i c, (e i c).1]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
    have hj : j < 2 ^ k := by rw [pow_succ] at hi; omega
    rw [← (e j hj).2, ← hb.2 j hj, ← ha.1, evs_append_right]

theorem tab_of_range {t : List (Lc R)} {n : ℕ} {f : ℕ → R}
    (h : List.Forall₂ (fun i c => ev σ c = f i) (List.range n) t) : Tab σ t n f := by
  have hl : t.length = n := by simpa using h.length_eq.symm
  refine ⟨hl, fun i hi => ?_⟩
  rw [evs_getElem (hl ▸ hi)]
  simpa using (List.forall₂_iff_get.1 h).2 i (by simpa using hi) (hl ▸ hi)

theorem tab_of_map {t u : List (Lc R)} {f : R → R}
    (h : List.Forall₂ (fun a c => ev σ c = f (ev σ a)) t u) :
    Tab σ u t.length fun i => f (evs σ t i) := by
  refine ⟨h.length_eq.symm, fun i hi => ?_⟩
  simp only [evs_getElem (h.length_eq ▸ hi : i < u.length), evs_getElem hi]
  simpa using (List.forall₂_iff_get.1 h).2 i hi (h.length_eq ▸ hi)

theorem spec_each_tab (n : ℕ) (f : ℕ → M R (Lc R)) (F : ℕ → R)
    (h : ∀ i < n, Spec X σ (f i) fun c => ev σ c = F i) :
    Spec X σ (each X.O (List.range n) f) fun t => Tab σ t n F :=
  (spec_each f (fun i c => ev σ c = F i) _ fun i hi => h i (by simpa using hi)).mono
    fun _ _ => tab_of_range

theorem spec_outer (m : Lc R → Lc R → M R (Lc R))
    (hm : ∀ a b, Spec X σ (m a b) fun c => ev σ c = ev σ a * ev σ b) (r lo hi : List (Lc R))
    {k len : ℕ} (hk : k ≤ r.length) : Spec X σ (each X.O (List.range len) fun i =>
      m (lo.getD (i % 2 ^ k) []) (hi.getD (i / 2 ^ k) [])) fun t => len ≤ 2 ^ r.length →
      Tab σ lo (2 ^ (r.take k).length) (eqv (r.take k).length (evs σ (r.take k))) →
      Tab σ hi (2 ^ (r.drop k).length) (eqv (r.drop k).length (evs σ (r.drop k))) →
      Tab σ t len (eqv r.length (evs σ r)) :=
  (spec_each_tab _ _ (fun i => evs σ lo (i % 2 ^ k) * evs σ hi (i / 2 ^ k)) fun _ _ => hm _ _).mono
    fun _ _ h hl h1 h2 => h.congr fun i hi => by
      rw [h1.2, h2.2, eqv_halves r hk]
      · rw [List.length_drop, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          Nat.sub_add_cancel hk]; omega
      · rw [List.length_take, min_eq_left hk]; exact Nat.mod_lt _ (by positivity)

theorem spec_halves (m : Lc R → Lc R → M R (Lc R)) (cut : ℕ → ℕ)
    (hm : ∀ a b, Spec X σ (m a b) fun c => ev σ c = ev σ a * ev σ b) (hc : ∀ n, 2 < n → 0 < cut n ∧ cut n < n)
    (r : List (Lc R)) : Spec X σ (halves X.O m cut hc r) fun t =>
      Tab σ t (2 ^ r.length) (eqv r.length (evs σ r)) := by
  have h0 : Spec X σ (pure [one X.O] : M R _) fun t => Tab σ t (2 ^ 0) (eqv 0 (evs σ [])) :=
    .pure fun h => ⟨rfl, fun i hi => by
      obtain rfl : i = 0 := by omega
      simp [eqv, ev_one h]⟩
  have h1 : ∀ x, Spec X σ (pure [add X.O x (one X.O), x] : M R _) fun t =>
      Tab σ t (2 ^ 1) (eqv 1 (evs σ [x])) := fun x => .pure fun h => ⟨rfl, fun i hi => by
      interval_cases i <;> simp [eqv, ev_one h, ev_add, add_comm]⟩
  have h2 : ∀ x z, Spec X σ (do
      let p ← m x z
      pure [sum X.O [one X.O, x, z, p], add X.O x p, add X.O z p, p] : M R _) fun t =>
      Tab σ t (2 ^ 2) (eqv 2 (evs σ [x, z])) := fun x z => (hm x z).bind fun p => .pure fun h e =>
    ⟨rfl, fun i hi => by
      interval_cases i <;> simp +decide [eqv, ev_one h, ev_add, ev_sum, e, prod_range_succ] <;> ring⟩
  fun_induction halves X.O m cut hc r with
  | case1 => exact h0
  | case2 x => exact h1 x
  | case3 x z => exact h2 x z
  | case4 x z w r _ _ ihl ihh =>
    exact ihl.bind fun lo => ihh.bind fun hi =>
      (spec_outer m hm (x :: z :: w :: r) lo hi (hc _ (by simp)).2.le).mono fun _ _ h b a => h le_rfl a b

theorem spec_eqWires (r : List (Lc R)) : Spec X σ (eqWires X.O r) fun t =>
    Tab σ t (2 ^ r.length) (eqv r.length (evs σ r)) :=
  spec_halves _ _ spec_mul _ r

theorem spec_onehot (r : List (Lc R)) : Spec X σ (onehot X.O r) fun t =>
    Tab σ t (2 ^ r.length) (eqv r.length (evs σ r)) :=
  spec_halves _ _ spec_mulKK _ r

theorem eqv_snoc (q : List (Lc R)) (x : Lc R) {i : ℕ} (h : i < 2 ^ q.length) :
    eqv (q.length + 1) (evs σ (q ++ [x])) i = eqv q.length (evs σ q) i * (1 + ev σ x) ∧
    eqv (q.length + 1) (evs σ (q ++ [x])) (2 ^ q.length + i) = eqv q.length (evs σ q) i * ev σ x := by
  have e : evs σ (q ++ [x]) q.length = ev σ x := evs_append_right q [x] 0
  rw [eqv_low _ h, eqv_high _ h, e, eqv_congr fun b hb => evs_append_left hb]
  exact ⟨rfl, rfl⟩

theorem spec_grows (s : R) (pre r t : List (Lc R)) : Spec X σ (turns (grow X.O) r t) fun u =>
    (Tab σ t (2 ^ pre.length) fun i => s * eqv pre.length (evs σ pre) i) →
    Tab σ u (2 ^ (pre ++ r).length) fun i => s * eqv (pre ++ r).length (evs σ (pre ++ r)) i := by
  refine (spec_turns _ (fun d u => Tab σ u (2 ^ (pre ++ d).length) fun i =>
    s * eqv (pre ++ d).length (evs σ (pre ++ d)) i) r (fun d x _ b _ => ?_) r [] t rfl).mono
    fun _ _ h h0 => h (by simpa using h0)
  refine (spec_seq _ (fun a c => ev σ c = ev σ a * ev σ x) _ fun a _ => spec_mul a x).bind
    fun hi => .pure fun _ h hb => ?_
  have h := tab_of_map (f := (· * ev σ x)) h
  rw [hb.1] at h
  rw [← List.append_assoc, List.length_append, List.length_singleton]
  refine Tab.double (f := fun i => evs σ b i + evs σ hi i) ⟨by simp [hb.1, h.1], fun i hi' => ?_⟩ h
    fun i hi' => ?_
  · rw [evs_getElem (by rw [List.length_zipWith, hb.1, h.1, min_self]; exact hi'), List.getElem_zipWith, ev_add,
      ← evs_getElem, ← evs_getElem]
  · rw [(eqv_snoc _ x hi').1, (eqv_snoc _ x hi').2, h.2 i hi']
    simp only [hb.2 i hi']
    constructor <;> ring

theorem spec_eqTabScaled (s : Option (Lc R)) (r : List (Lc R)) :
    Spec X σ (eqTabScaled X.O s r) fun t =>
      Tab σ t (2 ^ r.length) fun i => s.elim 1 (ev σ) * eqv r.length (evs σ r) i := by
  rcases s with _ | s
  · rcases r with _ | ⟨x, r⟩
    · exact .pure fun h => ⟨rfl, fun i hi => by
        obtain rfl : i = 0 := by simpa using hi
        simp [eqv, ev_one h]⟩
    · exact (spec_grows 1 [x] r _).mono fun _ h1 h => h ⟨rfl, fun i hi => by
        have : i < 2 := hi
        interval_cases i <;> simp [eqv, ev_one h1, ev_add]⟩
  · exact (spec_grows (ev σ s) [] r _).mono fun _ _ h => h ⟨rfl, fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      simp [eqv]⟩

theorem spec_eqTab (r : List (Lc R)) : Spec X σ (eqTab X.O r) fun t =>
    Tab σ t (2 ^ r.length) (eqv r.length (evs σ r)) :=
  (spec_eqTabScaled none r).mono fun _ _ h => h.congr fun _ _ => one_mul _

theorem spec_eqFirst (r : List (Lc R)) (len : ℕ) : Spec X σ (eqFirst X.O r len) fun t =>
    len ≤ 2 ^ r.length ∧ Tab σ t len (eqv r.length (evs σ r)) := by
  refine (spec_need _).bind fun _ => ?_
  split_ifs
  · refine (spec_eqTab r).bind fun t => .pure fun _ h hl => ?_
    have hl : len ≤ 2 ^ r.length := by simpa using hl
    exact ⟨hl, by simp [h.1, hl], fun i hi => by rw [evs_take hi, h.2 i (by omega)]⟩
  · exact (spec_eqTab _).bind fun a => (spec_eqTab _).bind fun b =>
      (spec_outer _ spec_mul r a b (Nat.div_le_self _ 2)).mono fun _ _ h hb ha hl =>
        ⟨by simpa using hl, h (by simpa using hl) ha hb⟩

theorem spec_eqAt (p : List (Lc R)) (x : ℕ) :
    Spec X σ (eqAt X.O p x) fun c => ev σ c = eqv p.length (evs σ p) x :=
  (spec_prod _).mono fun _ h1 h => by
    rw [h, prod_evs, List.length_map, List.length_zipIdx]
    refine prod_congr rfl fun i hi => ?_
    have hi := mem_range.1 hi
    rw [evs_getElem (by simpa using hi), evs_getElem hi]
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add]
    split_ifs
    exacts [rfl, ev_compl h1 _]

theorem spec_eqTabs (p : List (Lc R)) : Spec X σ (eqTabs X.O p) fun ts =>
    ts.length = (p.length + 3) / 4 ∧ ∀ j < ts.length,
    let n := min 4 (p.length - 4 * j)
    Tab σ (ts.getD j []) (2 ^ n) (eqv n fun k => evs σ p (4 * j + k)) := by
  refine (spec_seq _ _ _ fun q _ => spec_eqWires q).mono fun ts _ h => ?_
  have c := chunks_spec (by norm_num : 0 < 4) _ p le_rfl
  refine ⟨by rw [← h.length_eq, c.1]; rfl, fun j hj => ?_⟩
  have t := (List.forall₂_iff_get.1 h).2 j (h.length_eq ▸ hj) hj
  simp only [List.get_eq_getElem] at t
  rw [← List.getD_eq_getElem _ [], ← List.getD_eq_getElem _ [], c.2, List.length_take,
    List.length_drop] at t
  exact t.congr fun i _ => eqv_congr (fun b hb => by rw [evs_take (by omega), evs_drop]) i

theorem spec_tensor (f : List (Lc R × Lc R)) : Spec X σ (tensor X.O f) fun t =>
    Tab σ t (2 ^ f.length) fun x => ∏ k ∈ range f.length,
      ev σ (if x.testBit k then (f.getD k ([], [])).2 else (f.getD k ([], [])).1) := by
  rcases f with _ | ⟨g, r⟩
  · exact (spec_need false).bind fun _ => .pure fun _ h => by simp at h
  let φ (l : List (Lc R × Lc R)) (k : ℕ) (t : Bool) : R :=
    ev σ (if t then (l.getD k ([], [])).2 else (l.getD k ([], [])).1)
  refine (spec_turns _ (fun d u => Tab σ u (2 ^ (g :: d).length) (overBits (φ (g :: d)) (g :: d).length))
    r (fun d x _ b _ => ?_) r [] _ rfl).mono fun _ _ h => h ⟨rfl, fun i hi => ?_⟩
  · refine (spec_each_tab _ _ (fun i => evs σ b (i % b.length) * ev σ (if i < b.length then x.1 else x.2))
      fun _ _ => spec_mul _ _).mono fun u _ h hb => ?_
    rw [← List.cons_append, List.length_append, List.length_singleton]
    generalize g :: d = q at hb ⊢
    rw [hb.1] at h
    have e : ∀ i, overBits (φ (q ++ [x])) q.length i = overBits (φ q) q.length i :=
      overBits_congr fun k hk => by simp only [φ, List.getD_append _ _ _ _ hk]
    have top : ∀ t, φ (q ++ [x]) q.length t = ev σ (if t then x.2 else x.1) := fun t => by simp [φ]
    rw [pow_succ']
    refine h.congr fun i hi => ?_
    by_cases c : i < 2 ^ q.length
    · rw [overBits_low _ c, e, top, Nat.mod_eq_of_lt c, hb.2 i c, if_pos c]; rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      have hj : j < 2 ^ q.length := by omega
      rw [overBits_high _ hj, e, top, Nat.add_mod_left, Nat.mod_eq_of_lt hj, hb.2 j hj, if_neg c]; rfl
  · have : i < 2 := hi
    interval_cases i <;> simp [overBits, φ]

theorem spec_fold16 (v : List (Lc R)) (tabs : List (List (Lc R))) (ht : ∀ t ∈ tabs, t ≠ []) :
    Spec X σ (fold16 X.O v tabs) fun c => ev σ c =
      tabs.foldl (fun u t i => ∑ j ∈ range t.length, evs σ t j * u (i * t.length + j)) (evs σ v) 0 := by
  refine (spec_turns_val (evs σ) (fun u (t : List (Lc R)) i =>
    ∑ j ∈ range t.length, evs σ t j * u (i * t.length + j)) _ tabs v fun b t hm => ?_).bind
    fun w => (spec_need _).bind fun _ => .pure fun _ _ h => congrFun h 0
  refine (spec_each _ _ _ fun x _ => spec_dot (t.take x.length) x).mono fun u _ h => funext fun i => ?_
  have hn : 0 < t.length := List.length_pos_iff.2 (ht t hm)
  have c := chunks_spec hn _ b le_rfl
  by_cases hi : i < u.length
  · have e := (List.forall₂_iff_get.1 h).2 i (h.length_eq ▸ hi) hi
    simp only [List.get_eq_getElem] at e
    rw [← List.getD_eq_getElem _ [], c.2] at e
    rw [evs_getElem hi, e.2, e.1]
    have hl : ((b.drop (t.length * i)).take t.length).length ≤ t.length := by simp
    rw [← sum_subset (range_mono hl) fun j hj hj' => ?_]
    · refine sum_congr rfl fun j hj => ?_
      rw [evs_take (mem_range.1 hj), evs_take ((mem_range.1 hj).trans_le hl), evs_drop, mul_comm i]
    · simp only [mem_range, List.length_take, List.length_drop] at hj hj'
      rw [evs_past (l := b) (by rw [mul_comm i]; omega), mul_zero]
  · rw [evs_past (not_lt.1 hi), eq_comm]
    refine sum_eq_zero fun j _ => ?_
    rw [← h.length_eq, c.1, not_lt, Nat.div_le_iff_le_mul_add_pred hn] at hi
    rw [evs_past (l := b) (by rw [mul_comm i]; omega), mul_zero]

end Aggregate.Iop.Fidelity
