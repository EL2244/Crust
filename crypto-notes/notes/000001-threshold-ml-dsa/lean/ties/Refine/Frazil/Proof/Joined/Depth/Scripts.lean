import Refine.Frazil.Proof.Joined.Depth.Base
/-! # The cost and the rounds of the scripts -/
noncomputable section
namespace Refine.Frazil.Joined.Depth
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.Frazil.Tables Refine.Frazil.Tables.Proof
open frazil.tables (Value Table)
variable {C B : Type} [Inhabited B] {o : Ops (StateT C Result) B} {S : C → ℕ → Prop} {Ext : C → C → Prop} {R : C → B → ℕ → Prop}
  {K : C → B → Prop} {N D ρ : ℕ} (L : Law o S Ext R K N D) {c : C} {m : ℕ} (h : S c m)
def IsBits (v : Value B) : Prop := ∃ b, v = .Bits b
omit [Inhabited B] in
theorem IsBits.ne {v : Value B} (h : IsBits v) : v ≠ .Fixed false := by obtain ⟨b, rfl⟩ := h; simp
include L h

omit [Inhabited B] in
theorem total_tr {l s} (one) (hm : m + 1 ≤ N) (hl : l.length ≤ 400) (hr : List.Forall₂ (R c) l s) (ub : Upto ρ s) :
    Tr S Ext (total o l one) c (m + 1) fun c' v => (ValueRel (R c') v (total depth s one) ∧ ValueUpto ρ (total depth s one)) ∧
      (l ≠ [] → IsBits v) ∧ (one = true → v ≠ .Fixed false) := by
  unfold total
  rw [empty_rel hr]
  split
  · obtain rfl : l = [] := by simpa using ‹l.isEmpty = true›
    exact L.ret h (by omega) ⟨⟨.fixed _, trivial⟩, fun e => absurd rfl e, fun e => by simp [e]⟩
  · exact .map (L.weak (L.sum_tr one h hm (by simpa using ‹¬ l.isEmpty = true›) hl hr) le_rfl fun _ _ _ p =>
      ⟨⟨.bits p, most_upto ub⟩, fun _ => ⟨_, rfl⟩, by simp⟩)

theorem close_tr {t s a b} (hm : m + 1 ≤ N) (ht : FormRel (R c) t s) (ha : Option.Rel (R c) a b) (small : t.linear.length ≤ 300)
    (named : Form.Named t ∨ a.isSome) (ub : FormUpto ρ s) (ub' : ∀ x ∈ b, x ≤ ρ) : Tr S Ext (close o t a) c (m + 1) fun c' y => y.1 = t.products ∧ (y.1 ≠ [] ∨ y.2.isSome) ∧
      (close depth s b).1 = s.products ∧ Option.Rel (R c') y.2 (close depth s b).2 ∧ ∀ x ∈ (close depth s b).2, x ≤ ρ := by
  obtain ⟨h1, h2, h3⟩ := ht
  have u4 : Upto ρ (s.linear ++ b.toList) := fun x hx => (List.mem_append.1 hx).elim (ub.2 x) fun e => ub' x (by simpa using e)
  have h4 : List.Forall₂ (R c) (t.linear ++ a.toList) (s.linear ++ b.toList) :=
    List.rel_append h2 (by cases ha; exacts [.cons ‹_› .nil, .nil])
  have l4 : (t.linear ++ a.toList).length ≤ 400 := by cases a <;> simp <;> omega
  have np : t.linear ++ a.toList = [] → t.products ≠ [] := fun e => by
    rcases named with (x | x) | x
    · exact x
    · simp [x] at e
    · cases a <;> simp_all
  unfold close
  rw [← h3]
  generalize t.linear ++ a.toList = l at h4 l4 np
  generalize s.linear ++ b.toList = l' at h4 u4
  cases h4 with
  | cons p q =>
    simp only [List.isEmpty_cons, Bool.false_and, Bool.false_eq_true, if_false]
    exact .map (L.weak (L.sum_tr _ h hm (by simp) l4 (.cons p q)) le_rfl fun _ _ _ p =>
      ⟨rfl, .inr rfl, rfl, .some p, fun x e => by cases e; exact most_upto u4⟩)
  | nil =>
    have np := np rfl
    cases e : t.one
    · simp only [List.isEmpty_nil, Bool.and_false, Bool.false_eq_true, if_false, if_true]
      exact L.ret h (by omega) ⟨rfl, .inl np, rfl, .none, fun x e => by cases e⟩
    · obtain ⟨p0, p1⟩ : R c t.products[0]!.1 s.products[0]!.1 ∧ s.products[0]!.1 ≤ ρ := by
        have u := ub.1
        generalize t.products = p at h1 np
        generalize s.products = q at h1 u
        cases h1 with
        | nil => exact absurd rfl np
        | cons x _ => exact ⟨by simpa using x.1, by simpa using (u _ List.mem_cons_self).1⟩
      simp only [List.isEmpty_nil, Bool.and_self, if_true, List.isEmpty_cons, Bool.false_eq_true, if_false]
      exact .map (L.weak (L.sum_tr _ h hm (by simp) (by simp) (.cons p0 (.cons p0 .nil))) le_rfl fun _ _ _ p =>
        ⟨rfl, .inr rfl, rfl, .some p, fun x e => by cases e; exact most_upto (upto_two p1 p1)⟩)

theorem kept_tr {t s} {k} (hm : m + (k + 5) ≤ N) (ht : FormRel (R c) t s) (few : t.products.length ≤ k) (small : t.linear.length ≤ 300)
    (named : Form.Named t) (ub : FormUpto ρ s) (hd : ρ + 1 ≤ D) : Tr S Ext (kept o t) c (m + (k + 5)) fun c' y =>
      (R c' y (kept depth s) ∧ K c' y) ∧ Id.run (kept depth s) ≤ ρ + 1 := by
  refine L.bind (close_tr L h (by omega) ht .none small (.inl named) ub (by simp)) ?_
  rintro c' y u e ⟨e1, e2, e3, e4, e5⟩
  have z := keep_upto (q := (close depth s none).1) (e3 ▸ ub.1) e5
  refine L.weak (L.keep_tr (q := (close depth s none).1) u (by rw [e1]; omega) e2 (by rw [e1, e3]; exact L.pairs e ht.1) e4 (z.trans hd))
    (by rw [e1]; omega) fun _ _ _ p => ⟨p, z⟩

theorem settle_tr {t s} {k} (hm : m + (k + 5) ≤ N) (ht : FormRel (R c) t s) (few : t.products.length ≤ k) (small : t.linear.length ≤ 300)
    (ub : FormUpto ρ s) (hd : ρ + 1 ≤ D) : Tr S Ext (settle o t) c (m + (k + 5)) fun c' v =>
      (ValueRel (R c') v (settle depth s) ∧ ValueUpto (ρ + 1) (settle depth s)) ∧ (Form.Named t → IsBits v) := by
  unfold settle
  rw [empty_rel ht.1, ← ht.3]
  split
  · have e : t.products = [] := by simpa using ‹t.products.isEmpty = true›
    exact L.weak (total_tr L h _ (by omega) (by omega) ht.2 (upto_mono ub.2 (Nat.le_succ _))) (by omega) fun _ _ _ p => ⟨p.1, fun n => p.2.1 (n.resolve_left (by simp [e]))⟩
  · exact .map (L.weak (kept_tr L h hm ht few small (.inl (by simpa using ‹¬ t.products.isEmpty = true›)) ub hd) le_rfl
      fun _ _ _ p => ⟨⟨.bits p.1.1, p.2⟩, fun _ => ⟨_, rfl⟩⟩)

theorem products_tr {bits i} (hm : m + 2 ^ bits.length * 5 ≤ N) (w1 : 1 ≤ bits.length) (hw : bits.length ≤ 7) (hb : List.Forall₂ (R c) bits i)
    (ub : Upto ρ i) (hd : ρ + 3 ≤ D) : Tr S Ext (products o bits) c (m + 2 ^ bits.length * 5) fun c' all =>
      List.Forall₂ (R c') all (products depth i) ∧ all.length = 2 ^ bits.length ∧ Upto (ρ + 3) (products depth i) := by
  have snoc {t : List ℕ} {k y : ℕ} (e : t.length = k) (x : ∀ a < k, t[a]! ≤ ρ + level a) (z : y ≤ ρ + level k) :
      ∀ a < k + 1, (t ++ [y])[a]! ≤ ρ + level a := fun a ha => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with ha | rfl
    · simpa [List.getElem?_append_left (e ▸ ha : a < t.length), getElem!_def] using x a ha
    · simpa [← e] using z
  have big : 2 ^ bits.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) hw
  have pos : 0 < 2 ^ bits.length := by positivity
  unfold products
  rw [← hb.length_eq]
  refine L.weak (L.fold _ _ (fun k c' all s => List.Forall₂ (R c') all s ∧ all.length = k ∧ ∀ a < k, s[a]! ≤ ρ + level a) 5 _ 1 c m _ _ h (by omega)
    ⟨.cons (get_rel hb w1) .nil, rfl, fun a ha => ?_⟩ ?_) (by omega) fun _ _ _ p => ⟨p.1, by rw [p.2.1]; omega, fun x hx => ?_⟩
  · obtain rfl : a = 0 := by omega
    exact (upto_get ub 0).trans (Nat.le_add_right ..)
  swap
  · obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
    have e := p.1.length_eq
    have := p.2.2 a (by omega)
    have := (level_facts a (by omega)).1
    rw [← getElem!_pos _ a ha]; omega
  intro k c' m' s t k1 k2 u hs hm' p
  refine .map ?_
  dsimp only
  split
  · obtain ⟨f1, -⟩ := one_factor bits.length (by omega) k (by omega) ‹_›
    exact L.ret hs (by omega) ⟨snoc_rel p.1 (get_rel (L.all u hb) f1), by simp [p.2.1],
      snoc (p.1.length_eq ▸ p.2.1) p.2.2 ((upto_get ub _).trans (Nat.le_add_right ..))⟩
  · obtain ⟨f1, f2, -⟩ := two_factors k (by omega) (by omega) ‹_›
    obtain ⟨g0, g⟩ := level_facts k (by omega)
    obtain ⟨g1, g2⟩ := g (by omega) ‹_›
    have z := pair_upto (r := ρ + (level k - 1)) ((p.2.2 _ f2).trans (by omega)) ((p.2.2 _ f1).trans (by omega))
    exact L.weak (L.keep_tr (p := [_]) hs hm' (.inl (by simp)) (.cons ⟨get_rel p.1 (p.2.1 ▸ f2), get_rel p.1 (p.2.1 ▸ f1)⟩ .nil) .none
      (z.trans (by omega))) le_rfl fun _ _ e q => ⟨snoc_rel (L.all e p.1) q.1, by simp [p.2.1], snoc (p.1.length_eq ▸ p.2.1) p.2.2 (z.trans (by omega))⟩

theorem function_tr {all s} (f : ℕ → Bool) (hm : m + 1 ≤ N) (hn : all.length ≤ 128) (ha : List.Forall₂ (R c) all s) (ub : Upto ρ s) :
    Tr S Ext (function o all f) c (m + 1) fun c' v => (ValueRel (R c') v (function depth s f) ∧ ValueUpto ρ (function depth s f)) ∧
      (∀ a, 1 ≤ a → a < all.length → coeff f a = true → IsBits v) ∧ ((∃ a < all.length, coeff f a = true) → v ≠ .Fixed false) := by
  unfold function
  rw [← ha.length_eq]
  have bits (a) (a1 : 1 ≤ a) (a2 : a < all.length) (e : coeff f a = true) :
      ((List.range' 1 (all.length - 1)).filter (coeff f)).map (all[·]!) ≠ [] := fun z => by
    have : a ∈ (List.range' 1 (all.length - 1)).filter (coeff f) := List.mem_filter.2 ⟨List.mem_range'_1.2 (by omega), e⟩
    rw [List.map_eq_nil_iff.1 z] at this
    simp at this
  refine L.weak (total_tr L h _ hm ?_ (map_rel _ _ _ fun a hi => get_rel ha ?_) (upto_map _ _ (upto_get ub))) le_rfl fun _ _ _ p =>
    ⟨p.1, fun a a1 a2 e => p.2.1 (bits a a1 a2 e), fun ⟨a, a2, e⟩ => ?_⟩
  · have := List.length_filter_le (coeff f) (List.range' 1 (all.length - 1))
    simp only [List.length_map, List.length_range'] at this ⊢; omega
  · have := List.mem_range'_1.1 (List.mem_filter.1 hi).1; omega
  · rcases Nat.eq_zero_or_pos a with rfl | a1
    exacts [p.2.2 e, (p.2.1 (bits a a1 a2 e)).ne]

theorem prefixes_tr {fair f} (hm : m + fair.length * 6 ≤ N) (h0 : 1 ≤ fair.length) (hf : List.Forall₂ (R c) fair f) (ub : Upto ρ f)
    (hd : ρ + (fair.length - 1) ≤ D) : Tr S Ext (prefixes o fair) c (m + fair.length * 6) fun c' z =>
      List.Forall₂ (R c') z (prefixes depth f) ∧ z.length = fair.length ∧ Upto (ρ + (fair.length - 1)) (prefixes depth f) := by
  have one (k : ℕ) : most [f[k]!] ≤ ρ := most_upto (by simpa [Upto] using upto_get ub k)
  unfold prefixes
  rw [← hf.length_eq]
  refine L.bind (L.sum_tr true h (by omega) (by simp) (by simp) (.cons (get_rel hf h0) .nil)) fun c1 y u1 e1 p => ?_
  refine L.weak (L.fold _ _ (fun k c' all s => List.Forall₂ (R c') all s ∧ all.length = k ∧ Upto (ρ + (k - 1)) s) 6 _ 1 c1 _ _ _ u1 (by omega)
    ⟨.cons p .nil, rfl, fun x hx => List.mem_singleton.1 hx ▸ one 0⟩ ?_) (by omega) fun _ _ _ p =>
      ⟨p.1, by rw [p.2.1]; omega, upto_mono p.2.2 (by omega)⟩
  intro k c' m' s t k1 k2 u hs hm' q
  refine L.bind (L.sum_tr true hs (by omega) (by simp) (by simp) (.cons (get_rel (L.all (L.trans e1 u) hf) (show k < _ by omega)) .nil))
    fun c2 y2 u2 e2 p2 => .map ?_
  have z := pair_upto (upto_get q.2.2 (k - 1)) ((one k).trans (Nat.le_add_right ..))
  exact L.weak (L.keep_tr (p := [_]) u2 (by simp; omega) (.inl (by simp))
    (.cons ⟨L.lasts e2 (get_rel q.1 (show k - 1 < _ by rw [q.2.1]; omega)), p2⟩ .nil) .none (z.trans (by omega))) (by simp)
    fun _ _ e r => ⟨snoc_rel (L.all (L.trans e2 e) q.1) r.1, by simp [q.2.1], upto_snoc (upto_mono q.2.2 (by omega)) (z.trans (by omega))⟩

theorem bitForm_tr {all s zeros z} (f : ℕ → ℕ → Bool) (hm : m + all.length ≤ N) (ht : zeros.length ≤ 64)
    (ha : List.Forall₂ (R c) all s) (hz : List.Forall₂ (R c) zeros z) (ub : Upto ρ s) (ub' : Upto ρ z) :
    Tr S Ext (bitForm o all zeros f) c (m + all.length) fun c' t =>
      (FormRel (R c') t (bitForm depth s z f) ∧ FormUpto ρ (bitForm depth s z f)) ∧ Few t all.length := by
  unfold bitForm
  rw [← ha.length_eq, ← hz.length_eq, List.range_eq_range' (n := all.length)]
  refine L.weak (L.fold _ _ (fun k c' t s => (FormRel (R c') t s ∧ FormUpto ρ s) ∧ Few t k) 1 _ 0 c m _ _ h (by omega)
    ⟨⟨zero_rel, zero_upto⟩, few_zero⟩ ?_) (by omega)
    fun _ _ _ p => ⟨p.1, by simpa using p.2⟩
  intro a c' m' t t' _ a2 u hs hm' p
  refine .map (L.weak (total_tr L hs _ hm' ?_ (map_rel _ _ _ fun g hg => get_rel (L.all u hz) (List.mem_range.1 (List.mem_filter.1 hg).1))
    (upto_map _ _ (upto_get ub'))) le_rfl fun c2 r u2 q => ⟨⟨add_rel (L.form u2 p.1.1) ?_ q.1.1, add_upto p.1.2 ?_ q.1.2⟩, p.2.add _⟩)
  · have := List.length_filter_le (fun g => f g a != f (g + 1) a) (List.range zeros.length)
    simp only [List.length_map, List.length_range] at this ⊢; omega
  · split
    exacts [.fixed _, .bits (get_rel (L.all (L.trans u u2) ha) (by omega))]
  · split
    exacts [trivial, upto_get ub _]

theorem rows_tr {index fair i f} (table : List ℕ) (hm : m + 700 ≤ N) (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f)
    (w : 1 ≤ index.length ∧ index.length ≤ 4) (t : 1 ≤ fair.length ∧ fair.length ≤ 64) (ub : Upto ρ i) (ub' : Upto ρ f) (hd : ρ + 63 ≤ D) :
    Tr S Ext (rows o table index fair) c (m + 700) fun c' y => List.Forall₂ (FormRel (R c')) y (rows depth table i f) ∧
      y.length = index.length + 1 ∧ (∀ t ∈ y, Form.Small 16 t) ∧ ∀ s ∈ Id.run (rows depth table i f), FormUpto (ρ + 63) s := by
  have big : 2 ^ index.length ≤ 16 := Nat.pow_le_pow_right (n := 2) (by norm_num) w.2
  unfold rows
  rw [← hi.length_eq]
  refine L.bind (products_tr L h (by omega) w.1 (by omega) hi ub (by omega)) fun c1 all u1 e1 p1 =>
    L.bind (prefixes_tr L u1 (by omega) t.1 (L.all e1 hf) ub' (by omega)) fun c2 z u2 e2 p2 => ?_
  refine L.weak (L.each _ _ (fun c' _ t s => (FormRel (R c') t s ∧ FormUpto (ρ + 63) s) ∧ Few t 16) 16 _ u2 (by simp; omega)
    (fun e p => ⟨⟨L.form e p.1.1, p.1.2⟩, p.2⟩)
    fun a _ c3 m3 e3 u3 hm3 => L.weak (bitForm_tr L u3 _ (by omega) (by omega) (L.all (L.trans e2 e3) p1.1) (L.all e3 p2.1)
      (upto_mono p1.2.2 (by omega)) (upto_mono p2.2.2 (by omega))) (by omega)
      fun _ _ _ q => ⟨q.1, q.2.1.trans (by omega), q.2.2.trans (by omega)⟩) (by simp; omega) fun c' y _ q =>
    ⟨q.1.imp fun _ _ ⟨_, _, x⟩ => x.1.1, by simpa using q.2.length_eq, left_of q.2 fun _ _ ⟨_, x⟩ => ⟨x.2.1, x.2.2.trans (by norm_num)⟩,
      right_of q.1 fun _ _ ⟨_, _, x⟩ => x.1.2⟩

theorem group_tr {all s fair f below b} (T : Table) (top : ℕ) (hm : m + fair.length * 15 ≤ N) (hn : all.length ≤ 128) (h0 : 1 ≤ fair.length)
    (ht : fair.length ≤ 64) (ha : List.Forall₂ (R c) all s) (hf : List.Forall₂ (R c) fair f) (hb : ValueRel (R c) below b)
    (ub : Upto ρ s) (ub' : Upto ρ f) (ub'' : ValueUpto ρ b) (hd : ρ + fair.length ≤ D) :
    Tr S Ext (group o T top all fair below) c (m + fair.length * 15) fun c' v =>
      (ValueRel (R c') v (group depth T top s f b) ∧ ValueUpto (ρ + fair.length) (group depth T top s f b)) ∧
      (IsBits below ∨ (∃ i < fair.length, ∃ a < all.length, coeff (fun j => (threshold T j).testBit (top - i)) a = true) → IsBits v) := by
  unfold group
  rw [← hf.length_eq, List.range_eq_range']
  refine L.bind (prefixes_tr L h (by omega) h0 hf ub' (by omega)) fun c1 z u1 e1 p1 => ?_
  obtain ⟨z', hz⟩ : ∃ z' : List ℕ, prefixes depth f = z' := ⟨_, rfl⟩
  rw [hz] at p1 ⊢
  refine L.bind (L.fold _ (fun (t : Form ℕ) i => (do
      let here ← if i = 0 then pure f[0]! else depth.sum [z'[i - 1]!, z'[i]!] false
      (fun τ => t.add (.Bits here, τ)) <$> function depth s fun j => (threshold T j).testBit (top - i) : Id _))
    (fun k c' t s => (FormRel (R c') t s ∧ FormUpto (ρ + (fair.length - 1)) s) ∧ Few t k ∧
    ((∃ i < k, ∃ a < all.length, coeff (fun j => (threshold T j).testBit (top - i)) a = true) → Form.Named t)) 2 _ 0 c1 _ _ .zero u1 (by omega)
    ⟨⟨zero_rel, zero_upto⟩, few_zero, by simp⟩ ?_) ?_
  · intro i c' m' t t' _ i2 u hs hm' p
    have rest (r : ℕ) (c2 : C) (y : B) (u2 : S c2 (m' + 1)) (e2 : Ext c' c2) (q : R c2 y r ∧ r ≤ ρ + (fair.length - 1)) : Tr S Ext
        ((fun τ => t.add (Value.Bits y, τ)) <$> function o all fun j => (threshold T j).testBit (top - i)) c2 (m' + 2) fun c' x =>
          (FormRel (R c') x (t'.add (.Bits r, function depth s fun j => (threshold T j).testBit (top - i))) ∧ FormUpto (ρ + (fair.length - 1))
            (t'.add (.Bits r, function depth s fun j => (threshold T j).testBit (top - i)))) ∧ Few x (i + 1) ∧
          ((∃ k < i + 1, ∃ a < all.length, coeff (fun j => (threshold T j).testBit (top - k)) a = true) → Form.Named x) := by
      refine .map (L.weak (function_tr L u2 _ (by omega) hn (L.all (L.trans e1 (L.trans u e2)) ha) (upto_mono ub (Nat.le_add_right ..))) le_rfl
        fun c3 v e3 q3 => ⟨⟨add_rel (L.form (L.trans e2 e3) p.1.1) (.bits (L.lasts e3 q.1)) q3.1.1, add_upto (a := .Bits r) p.1.2 q.2 q3.1.2⟩, p.2.1.add _, fun ⟨k, hk, x⟩ => ?_⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      exacts [named_add (p.2.2 ⟨k, hk, x⟩) _, named_new _ _ (q3.2.2 x)]
    dsimp only
    split
    · exact L.bind (P := fun c2 y => R c2 y f[0]! ∧ _) (L.ret hs (Nat.le_succ _)
        ⟨get_rel (L.all (L.trans e1 u) hf) h0, (upto_get ub' 0).trans (Nat.le_add_right ..)⟩) (rest _)
    · exact L.bind (L.weak (L.sum_tr false hs (by omega) (by simp) (by simp) (.cons (get_rel (L.all u p1.1) (by omega))
        (.cons (get_rel (L.all u p1.1) (by omega)) .nil))) le_rfl fun _ _ _ q => ⟨q, most_upto (upto_two (upto_get p1.2.2 _) (upto_get p1.2.2 _))⟩) (rest _)
  · intro c2 t u2 e2 p
    have few := p.2.1.add (.Bits z[fair.length - 1]!, below)
    refine L.weak (settle_tr L u2 (k := fair.length + 1) (by omega)
      (add_rel p.1.1 (.bits (get_rel (L.all e2 p1.1) (by omega))) (L.value (L.trans e1 e2) hb)) (by simpa using few.1) (few.2.trans (by omega))
      (add_upto (a := .Bits _) p.1.2 (upto_get p1.2.2 _) (value_mono ub'' (Nat.le_add_right ..))) (by omega))
      (by omega) fun _ _ _ q => ⟨⟨q.1.1, value_mono q.1.2 (by omega)⟩, fun x => q.2 ?_⟩
    rcases x with x | x
    exacts [named_new _ _ x.ne, named_add (p.2.2 (by simpa using x)) _]

theorem keeps_tr {all s fair f} (T : Table) (w : ℕ) (hm : m + 960 ≤ N) (hn : all.length ≤ 128) (ht : fair.length ≤ 64)
    (hl : fair.length = T.bits.val) (ha : List.Forall₂ (R c) all s) (hf : List.Forall₂ (R c) fair f) (ub : Upto ρ s) (ub' : Upto ρ f)
    (hd : ρ + 64 ≤ D) : Tr S Ext (keeps o T w all fair) c (m + 960) fun c' v =>
      (ValueRel (R c') v (keeps depth T w s f) ∧ ValueUpto (ρ + 64) (keeps depth T w s f)) ∧
      ((∃ b < T.bits.val, ∃ a < all.length, coeff (fun j => (threshold T j).testBit b) a = true) → IsBits v) := by
  have key : ∀ (l : List ℕ) (e : ℕ) (c' : C) (m' : ℕ) (below : Value B) (b : Value ℕ), Ext c c' → S c' m' → m' + e * 15 ≤ N → (∀ s ∈ l, 1 ≤ s) →
      l.sum = e → e ≤ fair.length → ValueRel (R c') below b ∧ ValueUpto (ρ + (fair.length - e)) b →
      ((∃ b < T.bits.val - e, ∃ a < all.length, coeff (fun j => (threshold T j).testBit b) a = true) → IsBits below) →
      Tr S Ext (l.foldlM (init := (below, e)) fun (y : Value B × ℕ) size =>
        (·, y.2 - size) <$> group o T (T.bits.val - 1 - (y.2 - size)) all ((fair.take y.2).drop (y.2 - size)) y.1) c' (m' + e * 15)
        fun c'' r => (fun v => ValueRel (R c'') r.1 v ∧ ValueUpto (ρ + 64) v) (l.foldlM (m := Id) (init := (b, e)) fun (y : Value ℕ × ℕ) size =>
          (·, y.2 - size) <$> group depth T (T.bits.val - 1 - (y.2 - size)) s ((f.take y.2).drop (y.2 - size)) y.1).1 ∧
          ((∃ b < T.bits.val, ∃ a < all.length, coeff (fun j => (threshold T j).testBit b) a = true) → IsBits r.1) := by
    intro l
    induction l with
    | nil => rintro _ c' m' below b _ u _ _ rfl _ h1 h2; exact L.ret u (by omega) ⟨⟨h1.1, value_mono h1.2 (by omega)⟩, by simpa using h2⟩
    | cons k l ih =>
      intro e c' m' below b x u hm' h1 h2 h3 h4 h5
      have k1 := h1 k (by simp)
      rw [List.sum_cons] at h2
      have len : ((fair.take e).drop (e - k)).length = k := by simp; omega
      rw [List.foldlM_cons, List.foldlM_cons]
      refine L.bind (m := m' + k * 15) (P := fun c2 r => r.2 = e - k ∧
        (fun v => ValueRel (R c2) r.1 v ∧ ValueUpto (ρ + (fair.length - (e - k))) v)
          (group depth T (T.bits.val - 1 - (e - k)) s ((f.take e).drop (e - k)) b) ∧
        ((∃ b < T.bits.val - (e - k), ∃ a < all.length, coeff (fun j => (threshold T j).testBit b) a = true) → IsBits r.1)) (.map ?_) ?_
      · dsimp only
        refine L.weak (group_tr L u T _ (by rw [len]; omega) hn (by omega) (by omega) (L.all x ha)
          (List.forall₂_drop _ (List.forall₂_take _ (L.all x hf))) h4.1 (upto_mono ub (Nat.le_add_right ..))
          (fun y hy => (ub' y (List.mem_of_mem_take (List.mem_of_mem_drop hy))).trans (Nat.le_add_right ..)) h4.2 (by omega)) (by rw [len])
          fun _ _ _ q => ⟨rfl, ⟨q.1.1, value_mono q.1.2 (by omega)⟩, fun ⟨y, hy, z⟩ => q.2 ?_⟩
        by_cases c1 : y < T.bits.val - e
        · exact .inl (h5 ⟨y, c1, z⟩)
        · exact .inr ⟨T.bits.val - 1 - (e - k) - y, by omega, by
            rwa [show T.bits.val - 1 - (e - k) - (T.bits.val - 1 - (e - k) - y) = y by omega]⟩
      · rintro c2 ⟨r, _⟩ u2 e2 ⟨rfl, q1, q2⟩
        exact L.weak (ih _ c2 _ r _ (L.trans x e2) u2 (by omega) (fun a ha => h1 a (by simp [ha])) (by omega) (by omega) q1 q2) (by omega)
          fun _ _ _ p => p
  have z := sizes_facts T.bits.val T.bits.val (Nat.clog 2 w + 1) le_rfl (by omega)
  exact .map (L.weak (key _ _ c m _ _ (L.refl c) h (by omega) z.1 z.2 hl.ge ⟨.fixed _, trivial⟩ (by simp)) (by omega) fun _ _ _ p => p)

theorem alias_tr {index i fair f} (T : Table) (fs : List (ℕ → Bool)) (hm : m + (5 * 2 ^ index.length + 1000 + 2 * fs.length) ≤ N)
    (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val)
    (ub : Upto ρ i) (ub' : Upto ρ f) (hd : ρ + 67 ≤ D) :
    Tr S Ext («alias» o T fs index fair) c (m + (5 * 2 ^ index.length + 1000 + 2 * fs.length)) fun c' y =>
      List.Forall₂ (FormRel (R c')) y («alias» depth T fs i f) ∧ y.length = fs.length ∧ (∀ t ∈ y, Form.Small 1 t) ∧
      (Lively T index.length fs → ∀ t ∈ y, Form.Named t) ∧ ∀ s ∈ Id.run («alias» depth T fs i f), FormUpto (ρ + 67) s := by
  obtain ⟨-, w1, w7⟩ := fit.cells
  have big : 2 ^ index.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  unfold «alias»
  rw [← hi.length_eq]
  refine L.bind (products_tr L h (by omega) w1 w7 hi ub (by omega)) fun c1 all u1 e1 p1 =>
    L.bind (keeps_tr L u1 T _ (by omega) (by omega) (t ▸ fit.bits) t p1.1 (L.all e1 hf) p1.2.2 (upto_mono ub' (by omega)) (by omega))
      fun c2 r u2 e2 p2 => ?_
  have up : Upto (ρ + 67) (products depth i) := upto_mono p1.2.2 (by omega)
  refine L.weak (L.each _ _ (fun c' φ t s => (FormRel (R c') t s ∧ FormUpto (ρ + 67) s) ∧ Form.Small 1 t ∧
      (IsBits r → (∃ a < 2 ^ index.length, coeff (fun j => φ j ^^ φ (other T j)) a = true) → Form.Named t)) 2 _ u2 (by omega)
    (fun e p => ⟨⟨L.form e p.1.1, p.1.2⟩, p.2⟩) fun φ _ c3 m3 e3 u3 hm3 => ?_) (by omega) fun c' y _ q =>
    ⟨q.1.imp fun _ _ ⟨_, _, x⟩ => x.1.1, q.2.length_eq, fun t ht => ?_, fun v t ht => ?_, right_of q.1 fun _ _ ⟨_, _, x⟩ => x.1.2⟩
  · refine L.bind (function_tr L u3 _ (by omega) (by omega) (L.all (L.trans e2 e3) p1.1) up) fun c4 gap u4 e4 p4 => .map ?_
    refine L.weak (function_tr L u4 _ (by omega) (by omega) (L.all (L.trans e2 (L.trans e3 e4)) p1.1) up) le_rfl fun c5 y e5 p5 =>
      ⟨⟨add_rel (add_rel zero_rel (L.value (L.trans e3 (L.trans e4 e5)) p2.1.1) (L.value e5 p4.1.1)) (.fixed _) p5.1.1,
        add_upto (a := .Fixed true) (add_upto zero_upto p2.1.2 p4.1.2) trivial p5.1.2⟩, ?_, fun ⟨b, hb⟩ x => ?_⟩
    · obtain ⟨a1, a2⟩ := (few_zero (B := B)).add (r, gap)
      generalize Form.zero.add (r, gap) = t0 at a1 a2
      cases y <;> simp [Form.add, Form.Small] <;> omega
    · exact named_add (hb ▸ named_new _ _ (p4.2.2 (p1.2.1 ▸ x))) _
  all_goals
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
    obtain ⟨_, x⟩ := (List.forall₂_iff_get.1 q.2).2 k hk (q.2.length_eq ▸ hk)
  · exact x.2.1
  · exact x.2.2 (p2.2 (p1.2.1 ▸ v.1)) (v.2 _ (List.get_mem ..))

omit L h [Inhabited B] in
theorem fold_add {ι : Type} {R : B → ℕ → Prop} (f : ι → Value B × Value B) (g : ι → Value ℕ × Value ℕ) : ∀ (l : List ι) (t : Form B) (s : Form ℕ) (n : ℕ),
    (∀ i ∈ l, (ValueRel R (f i).1 (g i).1 ∧ ValueUpto ρ (g i).1) ∧ ValueRel R (f i).2 (g i).2 ∧ ValueUpto ρ (g i).2) →
    FormRel R t s ∧ FormUpto ρ s → Few t n →
    (FormRel R ((l.map f).foldl Form.add t) ((l.map g).foldl Form.add s) ∧ FormUpto ρ ((l.map g).foldl Form.add s)) ∧ Few ((l.map f).foldl Form.add t) (n + l.length) ∧
      (Form.Named t → Form.Named ((l.map f).foldl Form.add t))
  | [], _, _, _, _, a, b => ⟨a, b, id⟩
  | i :: l, t, s, n, x, a, b => by
    have := fold_add f g l _ _ _ (fun j hj => x j (by simp [hj])) 
      ⟨add_rel a.1 (x i (by simp)).1.1 (x i (by simp)).2.1, add_upto a.2 (x i (by simp)).1.2 (x i (by simp)).2.2⟩ (b.add _)
    exact ⟨this.1, by simpa [add_assoc, add_comm 1] using this.2.1, fun e => this.2.2 (named_add e _)⟩

theorem verdicts_tr {cell x index i fair f} (T : Table) (k : ℕ) (hm : m + 22000 ≤ N) (hx : List.Forall₂ (R c) cell x)
    (hi : List.Forall₂ (R c) index i) (hf : List.Forall₂ (R c) fair f) (fit : Fit T index.length) (t : fair.length = T.bits.val)
    (e : cell.length = index.length) (hk : k < 2 ^ index.length) (ux : Upto ρ x) (ub : Upto ρ i) (ub' : Upto ρ f) (hd : ρ + 69 ≤ D) :
    Tr S Ext (verdicts o T k cell index fair) c (m + 22000) fun c' y => List.Forall₂ (R c') y (verdicts depth T k x i f) ∧
      y.length = 2 ^ index.length ∧ (∀ b ∈ y, K c' b) ∧ Upto (ρ + 69) (verdicts depth T k x i f) := by
  obtain ⟨-, w1, w7⟩ := fit.cells
  have big : 2 ^ index.length ≤ 128 := Nat.pow_le_pow_right (n := 2) (by norm_num) w7
  have two : 2 ≤ 2 ^ index.length := Nat.pow_le_pow_right (n := 2) (by norm_num) w1
  have top := coeff_cell index.length (by omega)
  unfold verdicts
  rw [← hx.length_eq]
  rw [← e] at big two hk top ⊢
  dsimp only
  generalize hG : 2 ^ cell.length = G at *
  have hG' : 2 ^ index.length = G := e ▸ hG
  refine L.bind (L.weak (alias_tr L h T _ (by simp; omega) hi hf fit t ub ub' (by omega)) (m' := m + 1900) (by simp; omega) fun _ _ _ p => p)
    fun c1 ts u1 e1 p1 => ?_
  have lt : ts.length ≤ 127 := by rw [p1.2.1]; simp; omega
  refine L.bind (L.mapM (settle o) (settle depth) (fun c t s => FormRel (R c) t s ∧ Form.Small 1 t ∧ FormUpto (ρ + 67) s)
    (fun c v w => ValueRel (R c) v w ∧ ValueUpto (ρ + 68) w) 6 (fun e p => ⟨L.form e p.1, p.2⟩) (fun e p => ⟨L.value e p.1, p.2⟩)
    (fun c m a b u hm p => L.weak (settle_tr L u (k := 1) hm p.1 p.2.1.1 p.2.1.2 p.2.2 (by omega)) le_rfl fun _ _ _ q => q.1)
    _ _ c1 _ u1 (by omega) (List.forall₂_iff_get.2 ⟨p1.1.length_eq, fun j a b =>
      ⟨(List.forall₂_iff_get.1 p1.1).2 j a b, p1.2.2.1 _ (List.get_mem ..), p1.2.2.2.2 _ (List.get_mem ..)⟩⟩)) fun c2 above u2 e2 p2 => ?_
  refine L.bind (products_tr L u2 (by omega) (by omega) (by omega) (L.all (L.trans e1 e2) hx) ux (by omega)) fun c3 all u3 e3 p3 => ?_
  rw [hG] at u3 p3
  refine L.bind (L.each _ (fun y => function depth (products depth x) (· = y)) (fun c' y v w => (ValueRel (R c') v w ∧ ValueUpto (ρ + 68) w) ∧
    (y < G → IsBits v)) 1 _ u3 (by simp; omega) (fun e p => ⟨⟨L.value e p.1.1, p.1.2⟩, p.2⟩) fun y _ c4 m4 e4 u4 hm4 =>
      L.weak (function_tr L u4 _ hm4 (by omega) (L.all e4 p3.1) (upto_mono p3.2.2 (by omega))) le_rfl
      fun _ _ _ q => ⟨q.1, fun hy => q.2.1 (G - 1) (by omega) (by omega) (top y hy)⟩) fun c4 hot u4 e4 p4 => ?_
  have lh : hot.length = G := by simpa using p4.2.length_eq
  have rel := p4.1.imp (S := fun v w => ValueRel (R c4) v w ∧ ValueUpto (ρ + 68) w) fun _ _ ⟨_, _, x⟩ => x.1
  have bits (y : ℕ) (hy : y < G) : IsBits (hot.getD y (.Fixed false)) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨_, z⟩ := (List.forall₂_iff_get.1 p4.2).2 y (by omega) (by simpa using hy)
    exact z.2 (by simpa using hy)
  obtain ⟨hot', hh⟩ : ∃ v : List (Value ℕ), (List.range G).mapM (m := Id) (fun y => function depth (products depth x) (· = y)) = v := ⟨_, rfl⟩
  obtain ⟨above', ha⟩ : ∃ v : List (Value ℕ), List.mapM (m := Id) (settle depth)
    («alias» depth T ((List.range' 1 (G - k - 1)).map fun i x => decide (i ≤ x ∧ x < G)) i f) = v := ⟨_, rfl⟩
  rw [hh] at rel
  rw [ha] at p2
  refine L.weak (L.each _ (fun j => kept depth (verdict hot' above' k j)) (fun c' _ y r => (R c' y r ∧ K c' y) ∧ r ≤ ρ + 68 + 1) 133 _ u4
    (by simp; omega) (fun e p => ⟨⟨L.lasts e p.1.1, L.stays e p.1.2⟩, p.2⟩) fun j _ c5 m5 e5 u5 hm5 => ?_) (by simp; omega) fun c' y _ q =>
    ⟨by rw [← hh, ← ha] at q; exact q.1.imp fun _ _ ⟨_, _, x⟩ => x.1.1, by simpa using q.2.length_eq, left_of q.2 fun _ _ ⟨_, x⟩ => x.1.2,
      by rw [← hh, ← ha] at q; exact right_of q.1 fun _ _ ⟨_, _, x⟩ => x.2⟩
  have r1 := rel.imp (S := ValueRel (R c5)) fun _ _ x => L.value e5 x.1
  have r2 := p2.imp (S := ValueRel (R c5)) fun _ _ x => L.value (L.trans e3 (L.trans e4 e5)) x.1
  have b1 := getD_upto (right_of rel fun _ _ x => x.2)
  have b2 := getD_upto (right_of p2 fun _ _ x => x.2)
  have s1 := fold_add (fun a => (hot.getD ((j + G - a) % G) (.Fixed false), above.getD (a - 1) (.Fixed false)))
    (fun a => (hot'.getD ((j + G - a) % G) (.Fixed false), above'.getD (a - 1) (.Fixed false))) (List.range' 1 (G - k - 1)) .zero .zero 0
    (fun a _ => ⟨⟨getD_rel r1 _, b1 _⟩, getD_rel r2 _, b2 _⟩) ⟨zero_rel, zero_upto⟩ few_zero
  obtain ⟨b, hb⟩ := bits ((j + 0) % G) (Nat.mod_lt _ (by omega))
  have s2 := fold_add (fun a => (hot.getD ((j + a) % G) (.Fixed false), Value.Fixed true))
    (fun a => (hot'.getD ((j + a) % G) (.Fixed false), Value.Fixed true)) (List.range' 1 k) _ _ _
    (fun a _ => ⟨⟨getD_rel r1 _, b1 _⟩, .fixed _, trivial⟩)
    ⟨add_rel s1.1.1 (getD_rel r1 ((j + 0) % G)) (.fixed true), add_upto (b := .Fixed true) s1.1.2 (b1 _) trivial⟩ (s1.2.1.add _)
  unfold verdict
  rw [lh, ← rel.length_eq, lh]
  simp only [List.foldl_append, List.range_eq_range', List.range'_succ, List.map_cons, List.foldl_cons, zero_add]
  simp only [List.length_range'] at s2
  exact kept_tr L u5 (k := 128) hm5 s2.1.1 (s2.2.1.1.trans (by omega)) (s2.2.1.2.trans (by omega)) (s2.2.2 (hb ▸ named_new _ _ (by simp)))
    s2.1.2 hd

end Refine.Frazil.Joined.Depth
