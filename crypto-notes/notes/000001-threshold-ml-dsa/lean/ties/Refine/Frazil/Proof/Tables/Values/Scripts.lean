import Refine.Frazil.Proof.Tables.Values.Math
/-! # The values of the scripts -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables (Value Table)
open _root_.MoulinCores.Circuits (Bit bitAt)
variable {C B : Type} [Inhabited B] {tot : Prop} {holds : C → B → Bit → Prop} {inv : C → Prop} {o : Ops (StateT C Result) B}
  (L : Law tot holds inv o) {c : C}
include L

omit [Inhabited B] in
theorem total_tr {l v one} (hl : l.length ≤ 2 ^ 31) (h : All holds c l v) :
    Tr tot holds inv (total o l one) c fun c' r => VH holds c' r (v.sum + bit (one = true)) ∧ (l ≠ [] → ∃ b, r = .Bits b) := by
  unfold total
  split
  · obtain rfl : l = [] := by simpa using ‹l.isEmpty = true›
    cases h
    exact .ret ⟨by simp [VH], fun h => absurd rfl h⟩
  · exact .map ((L.sum c l v one (by rintro rfl; simp_all) hl h).mono fun _ _ _ p => ⟨p, fun _ => ⟨_, rfl⟩⟩)

theorem close_tr {t : Form B} {v x y} (hl : t.linear.length ≤ 2 ^ 30) (ho : t.one = true → t.products ≠ [] ∨ t.linear ≠ [] ∨ x ≠ none)
    (h : FH holds c t v) (hx : Option.Rel (holds c) x y) : Tr tot holds inv (close o t x) c fun c' r => r.1 = t.products ∧
      (∃ p z, Pairs holds c' r.1 p ∧ Option.Rel (holds c') r.2 z ∧ dot p + z.getD 0 = v + y.getD 0) ∧ (t.linear ++ x.toList ≠ [] → r.2.isSome) := by
  obtain ⟨w, rfl, h1, h2, h3⟩ := h
  have h4 : All holds c (t.linear ++ x.toList) (w.linear ++ y.toList) := List.rel_append h3 (by cases hx; exacts [.cons ‹_› .nil, .nil])
  have e : (w.linear ++ y.toList).sum = w.linear.sum + y.getD 0 := by cases y <;> simp
  have l4 : (t.linear ++ x.toList).length ≤ 2 ^ 31 := by cases x <;> simp <;> omega
  unfold close
  generalize hg : t.linear ++ x.toList = l at h4 l4
  by_cases c1 : l = []
  · have z : w.linear ++ y.toList = [] := by subst c1; exact List.forall₂_nil_left_iff.1 h4
    rw [z, List.sum_nil] at e
    by_cases c2 : t.one = true
    · have np : t.products ≠ [] := by
        rcases ho c2 with h | h | h
        · exact h
        · simp [← hg, h] at c1
        · cases x <;> simp_all
      obtain ⟨a, b, ha, hb⟩ : ∃ a b, t.products[0]!.1 = a ∧ holds c a b := by
        generalize t.products = p at h2 np
        generalize w.products = p' at h2
        cases h2 with
        | nil => exact absurd rfl np
        | cons h _ => exact ⟨_, _, rfl, by simpa using h.1⟩
      simp only [c1, c2, ha, List.isEmpty_nil, Bool.and_self, if_true, List.isEmpty_cons, Bool.false_eq_true, if_false]
      refine .map ((L.sum c [a, a] [b, b] true (by simp) (by simp) (.cons hb (.cons hb .nil))).mono fun c' r u p =>
        ⟨rfl, ⟨_, _, h2.up u, .some p, ?_⟩, fun _ => rfl⟩)
      simp only [Form.value, h1, c2, dot, Option.getD_some, List.sum_cons, List.sum_nil, add_zero, twice, zero_add]
      linear_combination e
    · simp only [c1, c2, List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      refine .ret ⟨rfl, ⟨_, none, h2, .none, ?_⟩, fun n => absurd rfl n⟩
      simp only [Form.value, h1, c2, dot, Option.getD_none, Bool.false_eq_true, bit_False]
      linear_combination e
  · have c3 : l.isEmpty = false := by simpa using c1
    simp only [c3, Bool.false_and, Bool.false_eq_true, if_false]
    refine .map ((L.sum c l _ t.one c1 l4 h4).mono fun c' r u p => ⟨rfl, ⟨_, _, h2.up u, .some p, ?_⟩, fun _ => rfl⟩)
    simp only [Form.value, h1, dot, Option.getD_some, e]
    ring

theorem kept_tr {t : Form B} {v} (hl : Small t (2 ^ 30)) (ho : t.one = true → t.products ≠ []) (hn : t.products ≠ [] ∨ t.linear ≠ [])
    (h : FH holds c t v) : Tr tot holds inv (kept o t) c fun c' r => holds c' r v := by
  refine (close_tr L hl.2 (fun e => .inl (ho e)) h .none).bind ?_
  rintro c' r - ⟨e, ⟨p, z, h1, h2, h3⟩, s⟩
  have ne : r.1 ≠ [] ∨ r.2.isSome := by
    rcases hn with n | n
    · exact .inl (e ▸ n)
    · exact .inr (s (by simp [n]))
  refine (L.keep c' r.1 p r.2 z ne (by have := hl.1; rw [e]; omega) h1 h2).mono fun _ _ _ q => ?_
  simpa [h3] using q

theorem settle_tr {t : Form B} {v} (hl : Small t (2 ^ 30)) (h : FH holds c t v) : Tr tot holds inv (settle o t) c fun c' r => VH holds c' r v := by
  unfold settle
  split
  · obtain ⟨w, rfl, h1, h2, h3⟩ := h
    have e : t.products = [] := by simpa using ‹t.products.isEmpty = true›
    rw [e] at h2
    refine (total_tr L (by have := hl.2; omega) h3).mono fun _ _ _ q => ?_
    simpa [Form.value, List.forall₂_nil_left_iff.1 h2, h1] using q.1
  · exact .map (kept_tr L hl (fun _ => by simpa using ‹¬ t.products.isEmpty = true›) (.inl (by simpa using ‹¬ t.products.isEmpty = true›)) h)

variable (holds) in
/-- all holds the products of the bits of x, for n numbers. -/
def Prods (c : C) (all : List B) (x n : ℕ) : Prop := all.length = n ∧ ∀ a, 1 ≤ a → a < n → holds c all[a]! (sub a x)
omit L in
theorem Prods.up {c c' : C} {all x n} (h : Prods holds c all x n) (e : Le holds c c') : Prods holds c' all x n :=
  ⟨h.1, fun a h1 h2 => e _ _ (h.2 a h1 h2)⟩
omit L in
theorem snoc_get (l : List B) (y : B) (a : ℕ) (h : a ≤ l.length) : (l ++ [y])[a]! = if a = l.length then y else l[a]! := by
  split
  · subst a; simp
  · simp [List.getElem?_append_left (show a < l.length by omega)]

theorem products_tr {bits j} (hw : j.length ≤ 7) (h : All holds c bits j) :
    Tr tot holds inv (products o bits) c fun c' all => Prods holds c' all (number j) (2 ^ j.length) := by
  have e := h.length_eq
  have big : 2 ^ j.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hw
  have pos : 0 < 2 ^ j.length := by positivity
  have xl := number_lt j
  unfold products
  rw [e]
  refine (Tr.fold _ (fun k c' all => Prods holds c' all (number j) k) _ 1 c _ ⟨rfl, fun _ _ _ => by omega⟩ ?_).mono fun _ _ _ p => by
    rwa [show 1 + (2 ^ j.length - 1) = 2 ^ j.length by omega] at p
  intro k c' s k1 k2 u p
  have fin (c'' : C) (y : B) (u' : Le holds c' c'') (hy : holds c'' y (sub k (number j))) : Prods holds c'' (s ++ [y]) (number j) (k + 1) :=
    ⟨by simp [p.1], fun a a1 a2 => by
      rw [snoc_get _ _ _ (by have := p.1; omega), p.1]
      split
      · subst a; exact hy
      · exact u' _ _ (p.2 a a1 (by omega))⟩
  refine .map ?_
  split
  · obtain ⟨f1, f2⟩ := one_factor j.length (by omega) k (by omega) ‹_›
    refine .ret (fin _ _ (Le.refl _) ?_)
    have := (h.up u).get f1
    rw [get_eq j _ f1, ← bit_congr (sub_one _ (by omega) _ (by omega)), ← f2] at this
    exact this
  · obtain ⟨f1, f2, f3⟩ := two_factors k (by omega) (by omega) ‹_›
    have z : ∀ a < 128, a ≠ 0 → (factors a).length ≠ 1 → 1 ≤ low a ∧ 1 ≤ high a := by decide +kernel
    obtain ⟨z1, z2⟩ := z k (by omega) (by omega) ‹_›
    refine (L.keep c' _ [(sub (low k) (number j), sub (high k) (number j))] none none (.inl (by simp)) (by simp)
      (.cons ⟨p.2 _ z1 f2, p.2 _ z2 f1⟩ .nil) .none).mono fun c'' y u' q => fin _ _ u' ?_
    rw [sub, bit_congr (sub_two k (by omega) (by omega) ‹_› _ (by omega)), bit_and]
    simpa [dot, sub] using q

theorem function_tr {all x n} (f : ℕ → Bool) (hn : n ≤ 128) (hx : x < n) (h : Prods holds c all x n) :
    Tr tot holds inv (function o all f) c fun c' r => VH holds c' r (bit (f x = true)) ∧ (2 ≤ n → coeff f (n - 1) = true → ∃ b, r = .Bits b) := by
  unfold function
  rw [h.1]
  refine (total_tr L (v := ((List.range' 1 (n - 1)).filter (coeff f)).map (sub · x)) ?_ (All.map _ _ _ fun a ha => ?_)).mono ?_
  · have := List.length_filter_le (coeff f) (List.range' 1 (n - 1))
    simp only [List.length_map, List.length_range'] at this ⊢; omega
  · have := List.mem_range'_1.1 (List.mem_filter.1 ha).1
    exact h.2 a this.1 (by omega)
  · rintro c' r - ⟨p, q⟩
    refine ⟨?_, fun n2 hc => q fun e => ?_⟩
    · rw [← normal_form f hn hx, show n = n - 1 + 1 by omega, List.range_eq_range', List.range'_succ, List.map_cons, List.sum_cons, sub_zero',
        mul_one, add_comm, ← sum_filter]
      exact p
    · have : n - 1 ∈ (List.range' 1 (n - 1)).filter (coeff f) := List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), hc⟩
      rw [List.map_eq_nil_iff.1 e] at this
      simp at this

variable (holds) in
/-- zeros holds the first n prefixes, for bits whose first one stands at F. -/
def Zeros (c : C) (zeros : List B) (F n : ℕ) : Prop := zeros.length = n ∧ ∀ i < n, holds c zeros[i]! (bit (i < F))
omit L in
theorem Zeros.up {c c' : C} {z F n} (h : Zeros holds c z F n) (e : Le holds c c') : Zeros holds c' z F n :=
  ⟨h.1, fun a h1 => e _ _ (h.2 a h1)⟩

theorem prefixes_tr {fair d} (h0 : 0 < d.length) (h : All holds c fair d) :
    Tr tot holds inv (prefixes o fair) c fun c' z => Zeros holds c' z (first d) d.length := by
  have e := h.length_eq
  unfold prefixes
  refine (L.sum c _ [d[0]!] true (by simp) (by simp) (.cons (h.get h0) .nil)).bind fun c1 y u1 p => ?_
  rw [e]
  refine (Tr.fold _ (fun k c' z => Zeros holds c' z (first d) k) _ 1 c1 _ ⟨rfl, fun i hi => ?_⟩ ?_).mono fun _ _ _ p => by
    rwa [show 1 + (d.length - 1) = d.length by omega] at p
  · obtain rfl : i = 0 := by omega
    simpa [← prefix_zero d h0] using p
  intro k c' s k1 k2 u q
  refine (L.sum c' _ [d[k]!] true (by simp) (by simp) (.cons ((h.up (u1.trans u)).get (by omega)) .nil)).bind fun c2 y2 u2 p2 => .map ?_
  refine (L.keep c2 _ [(bit (k - 1 < first d), d[k]! + 1)] none none (.inl (by simp)) (by simp)
    (.cons ⟨u2 _ _ (q.2 _ (by omega)), by simpa using p2⟩ .nil) .none).mono fun c3 y3 u3 p3 => ⟨by simp [q.1], fun i hi => ?_⟩
  rw [snoc_get _ _ _ (by have := q.1; omega), q.1]
  split
  · subst i
    rw [← prefix_succ d k1 (by omega)]
    simpa [dot] using p3
  · exact u3 _ _ (u2 _ _ (q.2 i (by omega)))

theorem bitForm_tr {all zeros x n F t} (f : ℕ → ℕ → Bool) (hn : n ≤ 128) (hx : x < n) (ht : t ≤ 64) (hF : F ≤ t)
    (ha : Prods holds c all x n) (hz : Zeros holds c zeros F t) :
    Tr tot holds inv (bitForm o all zeros fun g => coeff (f g)) c fun c' r => FH holds c' r (bit (f F x = true)) := by
  unfold bitForm
  rw [ha.1, hz.1, List.range_eq_range' (n := n)]
  refine (Tr.fold _ (fun k c' r => FH holds c' r ((List.range k).map fun a => bit (coeff (f F) a = true) * sub a x).sum) n 0 c _
    (FH.zero c) ?_).mono fun _ _ _ p => by rwa [zero_add, normal_form _ hn hx] at p
  intro a c' s _ a2 u p
  refine .map ((total_tr L (v := ((List.range t).filter fun g => coeff (f g) a != coeff (f (g + 1)) a).map fun g => bit (g < F)) ?_
    (All.map _ _ _ fun g hg => u _ _ (hz.2 g (List.mem_range.1 (List.mem_filter.1 hg).1)))).mono fun c2 r u2 q => ?_)
  · have := List.length_filter_le (fun g => coeff (f g) a != coeff (f (g + 1)) a) (List.range t)
    simp only [List.length_map, List.length_range] at this ⊢; omega
  · have q1 := q.1
    rw [telescope (fun g => coeff (f g) a), min_eq_right hF] at q1
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, mul_comm]
    refine (p.up u2).add ?_ q1
    split
    · subst a; simp [VH, sub_zero']
    · exact u2 _ _ (u _ _ (ha.2 a (by omega) (by omega)))

theorem rows_tr {index fair j d} (table : List ℕ) (hw : j.length ≤ 7) (h0 : 0 < d.length) (ht : d.length ≤ 64)
    (hj : All holds c index j) (hd : All holds c fair d) : Tr tot holds inv (rows o table index fair) c fun c' r =>
      List.Forall₂ (FH holds c') r ((List.range (j.length + 1)).map (bitAt (atRow table j d))) := by
  unfold rows
  refine (products_tr L hw hj).bind fun c1 all u1 p1 => (prefixes_tr L h0 (hd.up u1)).bind fun c2 z u2 p2 => ?_
  rw [hj.length_eq]
  refine (Tr.mapM _ (fun c' t i => FH holds c' t (bitAt (atRow table j d) i)) (fun _ _ _ _ u p => p.up u) _ c2 fun i _ c3 u3 => ?_).mono
    fun _ _ _ p => List.forall₂_map_right_iff.2 p
  rw [bitAt_eq]
  exact bitForm_tr L (fun g a => table[2 ^ j.length * g + a]!.testBit i) (Nat.pow_le_pow_right (n := 2) (by norm_num) hw) (number_lt j) ht
    (first_le d) (p1.up (u2.trans u3)) (p2.up u3)

theorem group_tr {all fair d x n below b} (T : Table) (top : ℕ) (hn : n ≤ 128) (hx : x < n) (h0 : 0 < d.length) (ht : d.length ≤ 64)
    (ha : Prods holds c all x n) (hd : All holds c fair d) (hb : VH holds c below b) :
    Tr tot holds inv (group o T top all fair below) c fun c' r =>
      VH holds c' r (if first d < d.length then bit ((threshold T x).testBit (top - first d) = true) else b) := by
  unfold group
  refine (prefixes_tr L h0 hd).bind fun c1 z u1 p1 => ?_
  rw [hd.length_eq, List.range_eq_range']
  refine (Tr.fold _ (fun k c' r => Small r k ∧ FH holds c' r
    ((List.range' 0 k).map fun i => bit (first d = i) * bit ((threshold T x).testBit (top - i) = true)).sum) d.length 0 c1 _
    ⟨Small.zero, FH.zero _⟩ ?_).bind ?_
  · intro i c' s _ i2 u p
    have rest (c2 : C) (y : B) (u2 : Le holds c' c2) (q : holds c2 y (bit (first d = i))) : Tr tot holds inv
        ((fun τ => s.add (Value.Bits y, τ)) <$> function o all fun j => (threshold T j).testBit (top - i)) c2 fun c' r => Small r (i + 1) ∧ FH holds c' r
          ((List.range' 0 (i + 1)).map fun i => bit (first d = i) * bit ((threshold T x).testBit (top - i) = true)).sum := by
      refine .map ((function_tr L _ hn hx (ha.up (u1.trans (u.trans u2)))).mono fun c3 r u3 q3 => ⟨p.1.add _, ?_⟩)
      rw [List.range'_concat, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, zero_add, one_mul]
      exact (p.2.up (u2.trans u3)).add (a := .Bits y) (u3 _ _ q) q3.1
    dsimp only
    split
    · refine Tr.bind (P := fun c2 y => holds c2 y (bit (first d = i))) (.ret ?_) rest
      subst i
      rw [← here_zero d h0]; exact (hd.up (u1.trans u)).get h0
    · refine Tr.bind ((L.sum c' _ [bit (i - 1 < first d), bit (i < first d)] false (by simp) (by simp)
        (.cons (u _ _ (p1.2 _ (by omega))) (.cons (u _ _ (p1.2 _ (by omega))) .nil))).mono fun _ _ _ q => ?_) rest
      simpa [here_succ _ (show 1 ≤ i by omega)] using q
  · intro c2 s u2 p
    have v := p.2.add (a := .Bits z[d.length - 1]!) (u2 _ _ (p1.2 _ (by omega))) (hb.up (u1.trans u2))
    refine (settle_tr L ((p.1.add _).mono (by omega)) v).mono fun _ _ _ q => ?_
    rw [sum_single 0 _ (first d) _ _ fun _ _ _ => eq_comm] at q
    have := first_le d
    split
    · rwa [if_pos (by omega), bit_neg (p := d.length - 1 < first d) (by omega), zero_mul, add_zero] at q
    · rwa [if_neg (by omega), bit_pos (p := d.length - 1 < first d) (by omega), one_mul, zero_add] at q

theorem keeps_tr {all fair d x n} (T : Table) (w : ℕ) (hn : n ≤ 128) (hx : x < n) (ht : d.length ≤ 64) (hl : d.length = T.bits.val)
    (ha : Prods holds c all x n) (hd : All holds c fair d) :
    Tr tot holds inv (keeps o T w all fair) c fun c' r => VH holds c' r (tail (threshold T x) d 0) := by
  have key : ∀ (l : List ℕ) (e : ℕ) (c' : C) (below : Value B), Le holds c c' → (∀ s ∈ l, 1 ≤ s) → l.sum = e → e ≤ d.length →
      VH holds c' below (tail (threshold T x) d e) → Tr tot holds inv (l.foldlM (init := (below, e)) fun (y : Value B × ℕ) size =>
        (·, y.2 - size) <$> group o T (T.bits.val - 1 - (y.2 - size)) all ((fair.take y.2).drop (y.2 - size)) y.1) c'
        fun c'' r => VH holds c'' r.1 (tail (threshold T x) d 0) := by
    intro l
    induction l with
    | nil => rintro _ c' below _ _ rfl _ h; exact .ret h
    | cons s l ih =>
      intro e c' below u h1 h2 h3 h4
      have s1 := h1 s (by simp)
      rw [List.sum_cons] at h2
      rw [List.foldlM_cons]
      refine Tr.bind (P := fun c2 r => r.2 = e - s ∧ VH holds c2 r.1 (tail (threshold T x) d (e - s))) (.map ?_) ?_
      · refine (group_tr L (d := (d.take e).drop (e - s)) T _ hn hx (by simp; omega) (by simp; omega) (ha.up u)
          (List.forall₂_drop _ (List.forall₂_take _ (hd.up u))) h4).mono fun _ _ _ q => ⟨rfl, ?_⟩
        rw [← tail_step _ d (Nat.sub_le e s) h3, hl]
        exact q
      · rintro c2 ⟨r, _⟩ u2 ⟨rfl, q⟩
        exact ih _ c2 r (u.trans u2) (fun a ha => h1 a (by simp [ha])) (by omega) (by omega) q
  have f := sizes_facts T.bits.val T.bits.val (Nat.clog 2 w + 1) le_rfl (by omega)
  exact .map (key _ _ c _ (Le.refl c) f.1 f.2 hl.ge (by rw [← hl, tail_end]; simp [VH]))

theorem alias_tr {index fair j d} (T : Table) (fs : List (ℕ → Bool)) (hw : j.length ≤ 7) (ht : d.length ≤ 64) (hl : d.length = T.bits.val)
    (hj : All holds c index j) (hd : All holds c fair d) : Tr tot holds inv («alias» o T fs index fair) c fun c' r =>
      List.Forall₂ (fun t φ => Small t 2 ∧ FH holds c' t (bit (φ (drawn T j d) = true))) r fs := by
  have big : 2 ^ j.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hw
  unfold «alias»
  refine (products_tr L hw hj).bind fun c1 all u1 p1 => (keeps_tr L T _ big (number_lt j) ht hl p1 (hd.up u1)).bind fun c2 R u2 p2 => ?_
  refine Tr.mapM _ (fun c' t (φ : ℕ → Bool) => Small t 2 ∧ FH holds c' t (bit (φ (drawn T j d) = true))) (fun _ _ _ _ u p => ⟨p.1, p.2.up u⟩) _ c2
    fun φ _ c3 u3 => ?_
  refine (function_tr L _ big (number_lt j) (p1.up (u2.trans u3))).bind fun c4 gap u4 p4 => .map ?_
  refine (function_tr L _ big (number_lt j) (p1.up (u2.trans (u3.trans u4)))).mono fun c5 y u5 p5 => ⟨(Small.zero.add _).add _, ?_⟩
  have v := ((FH.zero c5).add (p2.up (u3.trans (u4.trans u5))) (p4.1.up u5)).add (a := .Fixed true) rfl p5.1
  convert v using 1
  simp only [tail, drawn, List.drop_zero, zero_add, hl, bit_xor, bit_True, one_mul]
  split
  · rw [bit_pos ‹_ ∧ _›, one_mul, add_assoc, twice, add_zero]
  · rw [bit_neg ‹¬ (_ ∧ _)›, zero_mul, zero_add]

omit L [Inhabited B] in
theorem fold_add {ι : Type} (f g : ι → Value B) (u v : ι → Bit) : ∀ (l : List ι) (t : Form B) (x : Bit) (n : ℕ),
    (∀ i ∈ l, (∃ b, f i = .Bits b) ∧ VH holds c (f i) (u i) ∧ VH holds c (g i) (v i)) → t.one = false ∧ Small t n ∧ FH holds c t x →
    let r := (l.map fun i => (f i, g i)).foldl Form.add t
    r.one = false ∧ Small r (n + l.length) ∧ FH holds c r (x + (l.map fun i => u i * v i).sum)
  | [], t, x, n, _, h => by simpa using h
  | i :: l, t, x, n, h, ⟨h1, h2, h3⟩ => by
    obtain ⟨⟨b, e⟩, a1, a2⟩ := h i (by simp)
    have one : (t.add (f i, g i)).one = false := by
      rw [e]; cases g i <;> simp only [Form.add] <;> (try split) <;> exact h1
    have := fold_add f g u v l _ _ _ (fun j hj => h j (by simp [hj])) ⟨one, h2.add _, h3.add a1 a2⟩
    simpa [add_assoc, add_comm 1] using this

omit L [Inhabited B] in
theorem getD_rel {α ι : Type} {R : α → ι → Prop} {r : List α} {a n : ℕ} {f : ℕ → ι} (h : List.Forall₂ R r ((List.range' a n).map f))
    (z : α) {i : ℕ} (hi : i < n) : R (r.getD i z) (f (a + i)) := by
  have e := h.length_eq
  simp only [List.length_map, List.length_range'] at e
  rw [List.getD_eq_getElem _ _ (by omega)]
  simpa using (List.forall₂_iff_get.1 h).2 i (by omega) (by simpa using hi)

end Refine.Frazil.Tables.Proof
