import Aggregate.Trees.Proof.Bits

/-! # The rules of the join and of the outer circuit -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Tree.Rec
open Aggregate.Iop.Fields (K)

theorem mem_left {α β : Type} {P : α → β → Prop} {l : List α} {r : List β} (h : List.Forall₂ P l r) {a : α} (ha : a ∈ l) :
    ∃ b ∈ r, P a b := by
  induction h with
  | nil => cases ha
  | cons p _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, p⟩
    · obtain ⟨b, hb, q⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, q⟩

theorem number_succ (n : ℕ) (f : ℕ → Bool) : number (n + 1) f = (f 0).toNat + 2 * number n fun e => f (e + 1) := by
  simp only [number, sum_range_succ', mul_sum, pow_succ, pow_zero, mul_one]
  rw [add_comm]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)
theorem number_congr {n : ℕ} {f g : ℕ → Bool} (h : ∀ e < n, f e = g e) : number n f = number n g :=
  sum_congr rfl fun e he => by rw [h e (mem_range.1 he)]
theorem lane_eq (A : List ℕ) (l : ℕ) : lane A l = number A.length fun e => (A.getD e 0).testBit l := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.length_cons, number_succ, lane, ih]; rfl
theorem number_more {n m : ℕ} {f : ℕ → Bool} (hm : n ≤ m) (h : ∀ e, n ≤ e → e < m → f e = false) :
    number m f = number n f :=
  (sum_subset (range_mono hm) fun e he hn => by
    rw [h e (by simpa using hn) (mem_range.1 he)]; simp).symm

theorem set_xor {w x y : ℕ → ℕ} {a b n : ℕ} (h : ∀ j < n, x (a + j) &&& y (b + j) = 0 ∧ w (a + j) = x (a + j) ^^^ y (b + j)) :
    setAt w a n = setAt x a n ∪ setAt y b n ∧ Disjoint (setAt x a n) (setAt y b n) := by
  have key : ∀ i < 64 * n, ¬ ((x (a + i / 64)).testBit (i % 64) ∧ (y (b + i / 64)).testBit (i % 64)) := fun i hi => by
    have := congrArg (·.testBit (i % 64)) (h (i / 64) (by omega)).1
    simpa [Nat.testBit_and] using this
  refine ⟨Finset.ext fun i => ?_, disjoint_left.2 fun i h1 h2 => ?_⟩
  · simp only [setAt, mem_union, mem_filter, mem_range, ← and_or_left]
    refine and_congr_right fun hi => ?_
    have := key i hi
    rw [(h (i / 64) (by omega)).2, Nat.testBit_xor]
    revert this
    cases (x (a + i / 64)).testBit (i % 64) <;> cases (y (b + i / 64)).testBit (i % 64) <;> simp
  · simp only [setAt, mem_filter, mem_range] at h1 h2
    exact key i h1.1 ⟨h1.2, h2.2⟩

theorem public_eq {c : Size} {x w : ℕ → ℕ} {k : ℕ} (h1 : ∀ j < 7, x (2 + j) = w (k + j)) (h2 : ∀ j < 14, x (9 + j) = w (9 + j))
    (h3 : ∀ j < 27, x (c.message + j) = w (c.message + j)) : publicAt c x 2 = publicAt c w k := by
  simp only [publicAt, List.map_append, List.range'_eq_map_range, List.map_map]
  congr 1
  · congr 1
    · exact List.map_congr_left fun j hj => h1 j (List.mem_range.1 hj)
    · exact List.map_congr_left fun j hj => h2 j (List.mem_range.1 hj)
  · exact List.map_congr_left fun j hj => h3 j (List.mem_range.1 hj)

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem vk_congr {a b : Lc R} (h : ev σ a = ev σ b) : vk σ a = vk σ b := by rw [vk, vk, h]
theorem stated_eq {i j : ℕ} {l : List (Lc R)} (h : ev σ (mine X.O i) = ev σ (l.getD j [])) : stated σ i = held σ l j := by
  rw [held, ← vk_congr h, mine, vk_var, stated]

theorem spec_copied (src dst n : ℕ) (x : List (Lc R)) (ys : List (List (Lc R))) :
    Spec X σ (copied X.O src dst n x ys) fun _ => ∀ j < n, ∀ k ∈ x :: ys, held σ k (src + j) = stated σ (dst + j) := by
  refine (spec_each _ (fun j _ => ∀ k ∈ x :: ys, held σ k (src + j) = stated σ (dst + j)) _ fun j _ => ?_).bind
    fun _ => .pure fun _ h j hj => forall_of h j (List.mem_range.2 hj)
  refine (spec_eqK _ _).bind fun _ => (spec_seq _ _ _ fun y _ => spec_eqK _ _).mono fun _ _ h e k hk => ?_
  rcases List.mem_cons.1 hk with rfl | hk
  · exact (stated_eq e).symm
  · exact (stated_eq (e.trans (forall_of h k hk))).symm

theorem spec_sameSalt (xs : List (List (Lc R))) :
    Spec X σ (sameSalt X.O xs) fun _ => ∀ k ∈ xs, ∀ j < 7, held σ k (16 + j) = stated σ (16 + j) :=
  (spec_each _ (fun k _ => ∀ j < 7, held σ k (16 + j) = stated σ (16 + j)) _ fun _ _ =>
    (spec_seq _ _ _ fun _ _ => spec_eqK _ _).mono fun _ _ h j hj =>
      (stated_eq (forall_of h j (List.mem_range.2 hj)).symm).symm).bind fun _ => .pure fun _ h => forall_of h

variable (L : Laws X lb) (hw : ∀ n < 2 ^ 64, X.wd n = Fields.word n)
include L hw

omit L in
theorem held_of {a : Lc R} {n i : ℕ} {l : List (Lc R)} (h : Holds X σ a n) (e : ev σ a = ev σ (l.getD i [])) :
    held σ l i = n := by rw [held, ← vk_congr e, holds_num hw h]

theorem spec_counts (sw : Lc R) (x y : List (Lc R)) (place : Bool → ℕ) (most : ℕ) (hm : most < 2 ^ 64) :
    Spec X σ (counts X.O sw x y place most) fun _ => ∀ b : Bool, ev σ sw = (if b then 1 else 0) → ∀ r,
      stated σ (place r) = held σ x (place r) + held σ y (place (r ^^ b)) ∧ stated σ (place r) ≤ most := by
  refine (spec_ordered L hw _ _ _).bind fun z => (spec_seq _ (fun r _ => ∃ m n, Holds X σ (x.getD (place r) []) m ∧
    Holds X σ (z r) n ∧ stated σ (place r) = m + n ∧ m + n ≤ most) _ fun r _ => ?_).bind fun _ =>
    .pure fun _ h hz b hb r => ?_
  · exact (spec_plus L hw _ _).bind fun s => (spec_atMost L hw _ _).bind fun _ => (spec_claim L hw _ _).mono
      fun _ h1 hc ha ⟨m, n, hm', hn, hs⟩ => ⟨m, n, hm', hn, hc _ hs, ha _ _ hs (holds_const h1 hm)⟩
  · obtain ⟨m, n, h1, h2, h3, h4⟩ := forall_of h r (by cases r <;> simp)
    rw [held_of hw h1 rfl, held_of hw h2 (l := y) (i := place (r ^^ b)) (by rw [hz b hb r]; cases (r ^^ b) <;> rfl), h3]
    exact ⟨rfl, h4⟩

theorem spec_exact (n : ℕ) (l : List (Lc R × Lc R)) : Spec X σ (exact X.O n l) fun t => l.length = n →
    ∃ S : List ℕ, (∀ e, Holds X σ (t.getD e []) (S.getD e 0)) ∧ ∀ a b : ℕ → ℕ,
      (∀ e (h : e < l.length), Ran.num (vk σ l[e].1) = a e ∧ Ran.num (vk σ l[e].2) = b e) →
      ∀ i, (number n fun e => (S.getD e 0).testBit i) = (number n fun e => (a e).testBit i) + number n fun e => (b e).testBit i := by
  refine (spec_ripple L hw _ _).bind fun t => (spec_eqK _ _).bind fun _ => .pure fun _ he h hn => ?_
  obtain ⟨A, B, S, hA, hB, hS, hl, hsum⟩ := h 0 (holds_nil L)
  refine ⟨S, getD_rel hS (holds_nil L), fun a b hab i => ?_⟩
  have lA : A.length = n := hA.length_eq.symm.trans hn
  have lB : B.length = n := hB.length_eq.symm.trans hn
  have top : S.getD n 0 = 0 := holds_eq L (getD_rel hS (holds_nil L) _) (holds_nil L) he
  have := hsum i
  rw [lane_eq, lane_eq, lane_eq, hl, hn, lA, lB, number_more (Nat.le_succ _) fun e h1 h2 => by
    rw [show e = n by omega, top]; simp] at this
  rw [this, Nat.zero_testBit, Bool.toNat_false, add_zero]
  congr 1 <;> refine number_congr fun e he => congrArg (Nat.testBit · i) ?_
  · rw [← (hab e (hn ▸ he)).1, List.getD_eq_getElem _ _ (lA ▸ he)]
    exact (holds_num hw ((List.forall₂_iff_get.1 hA).2 e (hn ▸ he) (lA ▸ he))).symm
  · rw [← (hab e (hn ▸ he)).2, List.getD_eq_getElem _ _ (lB ▸ he)]
    exact (holds_num hw ((List.forall₂_iff_get.1 hB).2 e (hn ▸ he) (lB ▸ he))).symm

theorem spec_column (c : Size) (sw : Lc R) (x y : List (Lc R)) (j : ℕ) : Spec X σ (column X.O c sw x y j) fun s =>
    s.1 = j ∧ ∀ r, ∃ t ∈ s.2, t.1 = r ∧ ∀ b : Bool, ev σ sw = (if b then 1 else 0) →
      ∃ S : List ℕ, (∀ e, Holds X σ (t.2.getD e []) (S.getD e 0)) ∧ ∀ l, (number (height j) fun e => (S.getD e 0).testBit l) =
        (number (height j) fun e => (held σ x (c.sum r + spot j e)).testBit l) +
          number (height j) fun e => (held σ y (c.sum (r ^^ b) + spot j e)).testBit l := by
  refine (spec_seq _ _ _ fun e _ => spec_ordered L hw _ _ _).bind fun z => (spec_exact L hw _ _).bind fun s₀ =>
    (spec_exact L hw _ _).bind fun s₁ => .pure fun _ h₁ h₀ hz => ⟨rfl, fun r => ?_⟩
  have zl : z.length = height j := by simpa using hz.length_eq.symm
  have at' : ∀ (r b : Bool), ev σ sw = (if b then 1 else 0) → ∀ e (he : e < z.length),
      Ran.num (vk σ (z[e] r)) = held σ y (c.sum (r ^^ b) + spot j e) := fun r b hb e he => by
    have := (List.forall₂_iff_get.1 hz).2 e (by simpa [zl] using he) he b hb r
    simp only [List.get_eq_getElem, List.getElem_range] at this
    rw [vk_congr this]
    cases (r ^^ b) <;> rfl
  cases r
  · obtain ⟨S, hS, h⟩ := h₀ (by simpa using zl)
    exact ⟨(false, s₀), by simp, rfl, fun b hb => ⟨S, hS, h _ _ fun e he => by
      simpa [held] using at' false b hb e (by simpa using he)⟩⟩
  · obtain ⟨S, hS, h⟩ := h₁ (by simpa using zl)
    exact ⟨(true, s₁), by simp, rfl, fun b hb => ⟨S, hS, h _ _ fun e he => by
      simpa [held] using at' true b hb e (by simpa using he)⟩⟩

theorem join_rules (c : Size) (x y : List (Lc R)) : Spec X σ (joinRules X.O c x y) fun sw =>
    Joins c (stated σ) (held σ x) (held σ y) (held σ [sw] 0 = 1) := by
  refine (spec_middleLevel L hw _).bind fun _ =>
    (spec_seq _ (fun k _ => IsLevel (held σ k 1) ∧ held σ k 1 < stated σ 1) _ fun k _ =>
      (spec_middleLevel L hw _).bind fun _ => (spec_below L hw _ _).mono fun _ _ ⟨m, n, hm, hn, lt, _⟩ ⟨v, hv, lv⟩ => by
        rw [held_of hw hv rfl, holds_eq L hv hm rfl, holds_eq L (holds_own hw 1) hn rfl]
        exact ⟨holds_eq L hv hm rfl ▸ lv, lt⟩).bind fun _ =>
    (spec_copied _ _ _ _ _).bind fun _ => (spec_sameSalt _).bind fun _ => (spec_copied _ _ _ _ _).bind fun _ =>
    spec_hintK.bind fun sw => (spec_assertBits _).bind fun _ =>
    (spec_each _ (fun j _ => ∀ b : Bool, ev σ sw = (if b then 1 else 0) → ∀ r,
      held σ x (c.bitmap r + j) &&& held σ y (c.bitmap (r ^^ b) + j) = 0 ∧
      stated σ (c.bitmap r + j) = held σ x (c.bitmap r + j) ^^^ held σ y (c.bitmap (r ^^ b) + j)) _ fun j _ => ?_).bind
    fun _ => (spec_counts L hw _ _ _ _ _ (by norm_num)).bind fun _ => (spec_counts L hw _ _ _ _ _ (by norm_num)).bind
    fun _ => (spec_each _ (fun j s => s.1 = j ∧ ∀ r, ∃ t ∈ s.2, t.1 = r ∧ ∀ b : Bool, ev σ sw = (if b then 1 else 0) →
      ∃ S : List ℕ, (∀ e, Holds X σ (t.2.getD e []) (S.getD e 0)) ∧ ∀ l, (number (height j) fun e => (S.getD e 0).testBit l) =
        (number (height j) fun e => (held σ x (c.sum r + spot j e)).testBit l) +
          number (height j) fun e => (held σ y (c.sum (r ^^ b) + spot j e)).testBit l) _ fun j _ => spec_column L hw c sw x y j).bind
    fun sums => (spec_each _ (fun s _ => ∀ t ∈ s.2, ∀ e < height s.1, ∀ n, Holds X σ (t.2.getD e []) n →
      stated σ (c.sum t.1 + spot s.1 e) = n) _ fun s _ => (spec_seq _ _ _ fun t _ =>
        (spec_seq _ _ _ fun e _ => spec_claim L hw _ _).mono fun _ _ h e he => forall_of h e (List.mem_range.2 he)).mono
        fun _ _ h => forall_of h).bind fun _ =>
    .pure fun h1 hout hsum hs hp hmap hbit hvar hmsg hsalt hkey hlev ⟨v, hv, lv⟩ => ?_
  · refine (spec_ordered L hw _ _ _).bind fun z => (spec_seq _ (fun r _ => ∃ m n, Holds X σ (x.getD (c.bitmap r + j) []) m ∧
      Holds X σ (z r) n ∧ m &&& n = 0 ∧ stated σ (c.bitmap r + j) = m ^^^ n) _ fun r _ => ?_).mono
      fun _ _ h hz b hb r => ?_
    · exact (spec_and L _ _).bind fun _ => (spec_eqK _ _).bind fun _ => (spec_claim L hw _ _).mono
        fun _ _ hc he ⟨m, n, hm, hn, hb⟩ => ⟨m, n, hm, hn, holds_eq L hb (holds_nil L) he, hc _ (holds_add L hm hn)⟩
    · obtain ⟨m, n, h1, h2, h3, h4⟩ := forall_of h r (by cases r <;> simp)
      rw [held_of hw h1 rfl, held_of hw h2 (l := y) (i := c.bitmap (r ^^ b) + j)
        (by rw [hz b hb r]; cases (r ^^ b) <;> rfl)]
      exact ⟨h3, h4⟩
  · have hb : ev σ sw = if decide (held σ [sw] 0 = 1) then 1 else 0 := by
      rcases bit_of_sq (hbit sw (by simp)) with e | e
      · rw [held_of hw (holds_nil L) (l := [sw]) (i := 0) (by simpa using e.symm), e]; simp
      · rw [held_of hw (holds_const h1 (n := 1) (by norm_num)) (l := [sw]) (i := 0) (by
          rw [ev_const h1, X.one, map_one]; exact e.symm), e]; simp
    generalize decide (held σ [sw] 0 = 1) = b at hb ⊢
    refine ⟨holds_eq L (holds_own hw 1) hv rfl ▸ lv, fun k hk => ?_, fun r => ?_⟩
    · obtain ⟨l, hl, rfl⟩ : ∃ l ∈ [x, y], held σ l = k := by simpa [eq_comm] using hk
      refine ⟨(forall_of hlev l hl).1, (forall_of hlev l hl).2, public_eq (fun j hj => hkey j (by omega) l hl)
        (fun j hj => ?_) fun j hj => hmsg j hj l hl⟩
      by_cases h7 : j < 7
      · simpa only [← add_assoc] using hkey (7 + j) (by omega) l hl
      · have := hsalt l hl (j - 7) (by omega)
        rwa [show 16 + (j - 7) = 9 + j by omega] at this
    · obtain ⟨s1, s2⟩ := set_xor fun j hj => forall_of hmap j (List.mem_range.2 hj) b hb r
      obtain ⟨c1, c2⟩ := hs b hb r
      obtain ⟨p1, p2⟩ := hp b hb r
      refine ⟨?_, s2, by simp only [tupleAt]; omega, by simp only [tupleAt]; omega⟩
      simp only [tupleAt, s1, c1, p1, Descent.Written.mk.injEq, true_and]
      funext j l
      obtain ⟨s, hs, e, h⟩ := mem_left hsum (List.mem_range.2 j.2)
      obtain ⟨t, ht, rfl, h⟩ := h r
      obtain ⟨S, hS, h⟩ := h b hb
      rw [Pi.add_apply, Pi.add_apply, ← h l]
      refine number_congr fun k hk => congrArg (Nat.testBit · l) ?_
      have := forall_of hout s hs t ht k (by rw [e]; exact hk) _ (hS k)
      rwa [e] at this

theorem spec_unionBits (l : List (Lc R)) (v : Lc R) : Spec X σ (union X.O l v) fun r => ∀ n, Holds X σ v n →
    ∃ m, Holds X σ r m ∧ ∀ i, m.testBit i ↔ n.testBit i ∨ ∃ a ∈ l, (Ran.num (vk σ a)).testBit i := by
  induction l generalizing v with
  | nil => exact .pure fun _ n hn => ⟨n, hn, by simp⟩
  | cons x l ih =>
    refine Spec.bind (Φ := fun w => ∃ m n, Holds X σ v m ∧ Holds X σ x n ∧ Holds X σ w (m ^^^ n ^^^ (m &&& n)))
      ((spec_and L _ _).bind fun _ => .pure fun _ ⟨m, n, hm, hn, h⟩ => ⟨m, n, hm, hn, holds_add L (holds_add L hm hn) h⟩)
      fun w => (ih w).mono fun r _ hr ⟨a, b, ha, hb, hw'⟩ n hn => ?_
    obtain ⟨m, hm, h⟩ := hr _ hw'
    refine ⟨m, hm, fun i => ?_⟩
    rw [h, holds_eq L hn ha rfl]
    simp only [List.mem_cons, exists_eq_or_imp, holds_num hw hb, Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> simp

theorem outer_rules (c : Size) (x : List (Lc R)) (ys : List (List (Lc R))) : Spec X σ (outerRules X.O c x ys) fun _ =>
    (∀ k ∈ x :: ys, ∀ a ∈ k, InK σ a) → Unites c (stated σ) ((x :: ys).map (held σ)) := by
  refine (spec_each _ (fun k _ => IsLevel (held σ k 1) ∧ held σ k 1 ≤ stated σ c.bound) _ fun k _ =>
      (spec_middleLevel L hw _).bind fun _ => (spec_below L hw _ _).mono
        fun _ h1 ⟨m, n, hm, hn, lt, odd⟩ ⟨v, hv, lv⟩ => ?_).bind fun _ =>
    (spec_copied _ _ _ _ _).bind fun _ => (spec_copied _ _ _ _ _).bind fun _ => (spec_sameSalt _).bind fun _ =>
    (spec_copied _ _ _ _ _).bind fun _ =>
    (spec_each _ (fun j _ => InK σ (x.getD (c.bitmap false + j) []) → ∀ i, (stated σ (216 + j)).testBit i ↔
      ∃ k ∈ x :: ys, ∃ r, (held σ k (c.bitmap r + j)).testBit i) _ fun j _ => (spec_unionBits L hw _ _).bind fun v =>
        (spec_claim L hw _ _).mono fun _ _ hc h hk i => ?_).bind fun _ =>
    .pure fun _ hmap hmsg hsalt hroot hkey hlev hK => ⟨fun k hk => ?_, fun i => ?_⟩
  · rw [held_of hw hv rfl]
    refine ⟨lv, ?_⟩
    have e := holds_eq L hn (holds_add L (holds_own hw c.bound) (holds_const h1 (n := 1) (by norm_num))) rfl
    rw [holds_eq L hv hm rfl]
    rcases Nat.even_or_odd (stated σ c.bound) with p | p
    · rw [Nat.xor_one_of_even p] at e; omega
    · rw [Nat.xor_one_of_odd p] at e; omega
  · obtain ⟨m, hm, h⟩ := h _ (holds_of hw hk)
    rw [hc m hm, h]
    simp only [List.mem_cons, List.mem_flatMap, exists_eq_or_imp, Bool.exists_bool, List.not_mem_nil, or_false, held]
    refine or_assoc.symm.trans (or_congr_right ⟨?_, ?_⟩)
    · rintro ⟨a, ⟨y, hy, rfl | rfl⟩, h⟩
      exacts [⟨y, hy, .inl h⟩, ⟨y, hy, .inr h⟩]
    · rintro ⟨y, hy, h | h⟩
      exacts [⟨_, ⟨y, hy, .inl rfl⟩, h⟩, ⟨_, ⟨y, hy, .inr rfl⟩, h⟩]
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hk
    refine ⟨(forall_of hlev l hl).1, (forall_of hlev l hl).2, public_eq (fun j hj => hkey j hj l hl)
      (fun j hj => ?_) fun j hj => hmsg j hj l hl⟩
    by_cases h7 : j < 7
    · exact hroot j h7 l hl
    · have := hsalt l hl (j - 7) (by omega)
      rwa [show 16 + (j - 7) = 9 + j by omega] at this
  · have hx : ∀ n, InK σ (x.getD n []) := fun n => by
      by_cases hn : n < x.length
      · rw [List.getD_eq_getElem _ _ hn]; exact hK x List.mem_cons_self _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨0, by simp⟩
    simp only [setAt, tupleAt, mem_filter, mem_range, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨hi, h⟩
      obtain ⟨k, hk, r, h⟩ := (forall_of hmap (i / 64) (List.mem_range.2 (by omega)) (hx _) _).1 h
      exact ⟨k, hk, r, hi, h⟩
    · rintro ⟨k, hk, r, hi, h⟩
      exact ⟨hi, (forall_of hmap (i / 64) (List.mem_range.2 (by omega)) (hx _) _).2 ⟨k, hk, r, h⟩⟩

end Aggregate.Tree
