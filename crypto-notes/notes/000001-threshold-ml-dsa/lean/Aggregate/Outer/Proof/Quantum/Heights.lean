import Aggregate.Outer.Proof.Quantum.Ledger
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V : Type} [Fintype C] [Fintype V]
variable {S : System C V} {q n : ℕ} {wt luck : DB C V → C → ℝ} {p : Params}

omit [Fintype C] [Fintype V] in
theorem st_iff {D : DB C V} : S.ST D ↔ ∃ c c', Wit S D c c' :=
  ⟨fun ⟨c, c', u, u', h1, h2⟩ => ⟨c, c', h1, u, u', h2⟩,
    fun ⟨c, c', h1, u, u', h2⟩ => ⟨c, c', u, u', h1, h2⟩⟩

omit [Fintype C] [Fintype V] in
theorem Wit.symm {D : DB C V} {c c' : C} (h : Wit S D c c') : Wit S D c' c := by
  obtain ⟨h1, u, u', h2, h3, h4, h5⟩ := h
  exact ⟨h1.symm, u', u, h3, h2, h4.symm, h5.symm⟩

omit [Fintype C] [Fintype V] in
theorem Wit.put {E : DB C V} {c c' j : C} (h : Wit S E c c') (hE : E j = none) (u : V) :
    Wit S (E.put j u) c c' := by
  obtain ⟨h1, v, v', h2, h3, h4⟩ := h
  have a : c ≠ j := by rintro rfl; simp [hE] at h2
  have b : c' ≠ j := by rintro rfl; simp [hE] at h3
  exact ⟨h1, v, v', by simp [DB.put, a, h2], by simp [DB.put, b, h3], h4⟩

omit [Fintype C] [Fintype V] in
theorem Wit.of_put {E : DB C V} {c c' j : C} {u : V} (h : Wit S (E.put j u) c c') (a : c ≠ j)
    (b : c' ≠ j) : Wit S E c c' := by
  simpa [Wit, DB.put, a, b] using h

omit [Fintype C] [Fintype V] in
theorem Wit.clash {E : DB C V} {c j : C} {u : V} (h : Wit S (E.put j u) j c) :
    ∃ v, E c = some v ∧ S.key j u = S.key c v := by
  obtain ⟨h1, v, v', h2, h3, _, h5⟩ := h
  have : u = v := by simpa [DB.put] using h2
  exact ⟨v', by simpa [DB.put, h1.symm] using h3, this ▸ h5⟩

noncomputable def hgt (S : System C V) (p : Params) (l : DB C V × (C → ℝ)) (D : DB C V)
    (ch : S.Ch) : ℝ := inWt S l.2 D ch + if l.1 (S.last ch) = none then 0 else p.a

omit [Fintype V] in
theorem hgt_finite (l : DB C V × (C → ℝ)) (D : DB C V) :
    {x | ∃ ch, S.bad D ch ∧ x = hgt S p l D ch}.Finite :=
  (Set.finite_range fun A : Set C × C => (∑ c, if c ∈ A.1 ∧ c ≠ A.2 then l.2 c else 0) +
    if l.1 A.2 = none then 0 else p.a).subset
    (by rintro x ⟨ch, _, rfl⟩; exact ⟨(S.rd D ch, S.last ch), rfl⟩)

omit [Fintype V] in
theorem le_ht (l : DB C V × (C → ℝ)) {D : DB C V} {ch : S.Ch} (h1 : ¬ S.ST D) (h2 : S.bad D ch) :
    hgt S p l D ch ≤ ht S p l D := by
  rw [ht, if_neg h1]
  exact le_csSup (hgt_finite l D).bddAbove ⟨ch, h2, rfl⟩

omit [Fintype V] in
theorem attain (l : DB C V × (C → ℝ)) {D : DB C V} (h : S.PP D) (h1 : ¬ S.ST D) :
    ∃ ch, S.bad D ch ∧ ht S p l D = hgt S p l D ch := by
  obtain ⟨ch, h2⟩ := (h.resolve_left h1).2
  rw [ht, if_neg h1]
  exact Set.Nonempty.csSup_mem (s := {x | ∃ ch, S.bad D ch ∧ x = hgt S p l D ch})
    ⟨_, ch, h2, rfl⟩ (hgt_finite l D)

omit [Fintype V] in
theorem ht_le_of_flags (he3 : 0 ≤ p.e3) (he4 : 0 ≤ p.e4) {l l' : DB C V × (C → ℝ)} {D D' : DB C V}
    (h : S.ST D) (h' : S.ST D')
    (f1 : (∃ c c', Wit S D c c' ∧ l.1 c ≠ none) → ∃ c c', Wit S D' c c' ∧ l'.1 c ≠ none)
    (f2 : (∃ c c', Wit S D c c' ∧ l.1 c ≠ none ∧ l.1 c' ≠ none) →
      ∃ c c', Wit S D' c c' ∧ l'.1 c ≠ none ∧ l'.1 c' ≠ none) : ht S p l D ≤ ht S p l' D' := by
  have flag : ∀ {A A' : Prop} [Decidable A] [Decidable A'] {x : ℝ}, 0 ≤ x → (A → A') →
      (if A then x else 0) ≤ if A' then x else 0 := by
    intro A A' _ _ x hx f
    by_cases a : A
    · rw [if_pos a, if_pos (f a)]
    · rw [if_neg a]; split_ifs
      · exact hx
      · exact le_rfl
  rw [ht, ht, if_pos h, if_pos h']
  exact add_le_add (add_le_add le_rfl (flag he3 f1)) (flag he4 f2)

omit [Fintype V] in
theorem best_wit (he3 : 0 ≤ p.e3) (he4 : 0 ≤ p.e4) (l : DB C V × (C → ℝ)) {D : DB C V}
    (h : S.ST D) : ∃ c c', Wit S D c c' ∧ ∀ (E : DB C V) j u, D = E.put j u → c ≠ j → c' ≠ j →
      S.ST E ∧ ht S p l D ≤ ht S p l E := by
  by_cases h2 : ∃ c c', Wit S D c c' ∧ l.1 c ≠ none ∧ l.1 c' ≠ none
  · obtain ⟨c, c', w, a, b⟩ := h2
    refine ⟨c, c', w, fun E j u e x y => ?_⟩
    have w' := (e ▸ w).of_put x y
    have s := st_iff.mpr ⟨_, _, w'⟩
    exact ⟨s, ht_le_of_flags he3 he4 h s (fun _ => ⟨_, _, w', a⟩) fun _ => ⟨_, _, w', a, b⟩⟩
  · by_cases h1 : ∃ c c', Wit S D c c' ∧ l.1 c ≠ none
    · obtain ⟨c, c', w, a⟩ := h1
      refine ⟨c, c', w, fun E j u e x y => ?_⟩
      have w' := (e ▸ w).of_put x y
      have s := st_iff.mpr ⟨_, _, w'⟩
      exact ⟨s, ht_le_of_flags he3 he4 h s (fun _ => ⟨_, _, w', a⟩) fun z => absurd z h2⟩
    · obtain ⟨c, c', w⟩ := st_iff.mp h
      refine ⟨c, c', w, fun E j u e x y => ?_⟩
      have s := st_iff.mpr ⟨_, _, (e ▸ w).of_put x y⟩
      exact ⟨s, ht_le_of_flags he3 he4 h s (fun z => absurd z h1) fun z => absurd z h2⟩

theorem keep (h : Counts S q n wt luck p) (l : DB C V × (C → ℝ)) {E : DB C V} {j : C} {u : V}
    {ch : S.Ch} (hE : E j = none) (h1 : ¬ S.ST (E.put j u)) (h2 : j ∉ S.rd (E.put j u) ch) :
    (S.bad E ch ↔ S.bad (E.put j u) ch) ∧ hgt S p l E ch = hgt S p l (E.put j u) ch := by
  have := h.lemmaL _ ch j h1 h2
  rw [drop_put E j u hE] at this
  exact ⟨this.1, by simp only [hgt, inWt, this.2]⟩

theorem ht_range (h : Counts S q n wt luck p) {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l)
    (hi : i ≤ n) {D : DB C V} (hD : S.PP D) : 0 ≤ ht S p l D ∧ ht S p l D ≤ p.a + p.e ∧
      (¬ S.ST D → ht S p l D ≤ p.a + p.e0) ∧ (S.ST D → p.a + p.e0 ≤ ht S p l D) := by
  obtain ⟨-, -, -, -, -, h6, h7, h8, h9, h10, -, -, -, h14⟩ := h.signs
  by_cases hs : S.ST D
  · simp only [ht, hs, if_true]
    split_ifs <;> refine ⟨?_, ?_, fun x => absurd trivial x, fun _ => ?_⟩ <;> linarith
  · obtain ⟨ch, b, e⟩ := attain (p := p) l hD hs
    have w1 := h.weights i l D ch hl hi hs b
    have w0 : 0 ≤ inWt S l.2 D ch := sum_nonneg fun c _ => by
      split_ifs
      · exact (reach_wt hl h14 c).1
      · exact le_rfl
    rw [e, hgt]
    split_ifs <;> refine ⟨?_, ?_, fun _ => ?_, fun x => absurd x hs⟩ <;> linarith

theorem removal_set (h : Counts S q n wt luck p) {i : ℕ} {l : DB C V × (C → ℝ)} (hl : Reach wt i l)
    (hi : i ≤ n) {E : DB C V} {j : C} (hE : E j = none) (hP : S.PP E) :
    ∃ Rm : Set V, (chance Rm : ℝ) ≤ p.r ^ 2 ∧
      ∀ u ∉ Rm, S.PP (E.put j u) ∧ ht S p l E ≤ ht S p l (E.put j u) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := h.signs
  by_cases hs : S.ST E
  · refine ⟨∅, by simp [chance, sq_nonneg], fun u _ => ?_⟩
    obtain ⟨c, c', w⟩ := st_iff.mp hs
    have s := st_iff.mpr ⟨_, _, w.put hE u⟩
    exact ⟨Or.inl s, ht_le_of_flags h8 h9 hs s (fun ⟨c, c', w, a⟩ => ⟨c, c', w.put hE u, a⟩)
      fun ⟨c, c', w, a⟩ => ⟨c, c', w.put hE u, a⟩⟩
  · obtain ⟨ch, b, e⟩ := attain (p := p) l hP hs
    refine ⟨_, h.removal E ch j hs b hE, fun u hu => ?_⟩
    by_cases hs' : S.ST (E.put j u)
    · exact ⟨Or.inl hs', ((ht_range h hl hi hP).2.2.1 hs).trans
        ((ht_range h hl hi (Or.inl hs')).2.2.2 hs')⟩
    · have k := keep h l hE hs' (fun x => hu ⟨hs', x⟩)
      exact ⟨Or.inr ⟨hs', ch, k.1.mp b⟩, by rw [e, k.2]; exact le_ht l hs' (k.1.mp b)⟩

theorem creation (h : Counts S q n wt luck p) (l : DB C V × (C → ℝ)) {E : DB C V} {j : C} {u : V}
    {ch : S.Ch} (hE : E j = none) (h1 : ¬ S.ST (E.put j u)) (b : S.bad (E.put j u) ch)
    (e : ht S p l (E.put j u) = hgt S p l (E.put j u) ch)
    (up : ¬ (S.PP E ∧ ht S p l (E.put j u) ≤ ht S p l E)) : S.Edge E j u ch := by
  refine ⟨h1, b, by_contra fun h2 => up ?_⟩
  have k := keep h l hE h1 h2
  have hs : ¬ S.ST E := fun s => by
    obtain ⟨c, c', w⟩ := st_iff.mp s
    exact h1 (st_iff.mpr ⟨_, _, w.put hE u⟩)
  exact ⟨Or.inr ⟨hs, ch, k.1.mpr b⟩, by rw [e, ← k.2]; exact le_ht l hs (k.1.mpr b)⟩

omit [Fintype V] in
theorem _root_.Compressed.Cre.up {l : DB C V × (C → ℝ)} {s : ℕ} {t : ℝ} {E : DB C V} {j : C} {u : V}
    (c : Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s E j u) :
    ¬ (S.PP E ∧ ht S p l (E.put j u) ≤ ht S p l E) :=
  fun x => c.2.2.2.1 ⟨x.1, c.2.2.2.2.2.trans x.2⟩

omit [Fintype V] in
theorem wit_of_up (he3 : 0 ≤ p.e3) (he4 : 0 ≤ p.e4) (l : DB C V × (C → ℝ)) {E : DB C V} {j : C}
    {u : V} (hs : S.ST (E.put j u)) (up : ¬ (S.PP E ∧ ht S p l (E.put j u) ≤ ht S p l E)) :
    ∃ c, Wit S (E.put j u) j c := by
  obtain ⟨c, c', w, k⟩ := best_wit he3 he4 l hs
  by_cases a : c = j
  · exact ⟨c', a ▸ w⟩
  · by_cases b : c' = j
    · exact ⟨c, b ▸ w.symm⟩
    · exact absurd ⟨Or.inl (k E j u rfl a b).1, (k E j u rfl a b).2⟩ up

theorem bil_st [Nonempty V] (h : Counts S q n wt luck p) (l : DB C V × (C → ℝ)) (s : ℕ) (t : ℝ) :
    Bil (fun E j u => Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s E j u ∧ S.ST (E.put j u))
      √(s * p.r2 * 2) := by
  obtain ⟨h1, -, -, -, -, -, -, h8, h9, -⟩ := h.signs
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  refine Bil.schur _ (fun _ _ => 1) _ _ (by positivity) (by norm_num)
    (fun E j u x => ⟨x.1.2.1, one_pos⟩) (fun E j => ?_) fun D => ?_
  · by_cases hE : E.AtMost s
    · refine le_trans ?_ (clash_le h1 h.keys E j {c | E c ≠ none} s hE)
      rw [chance_eq, sum_div]
      refine sum_le_sum fun u _ => ?_
      by_cases x : Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s E j u ∧ S.ST (E.put j u)
      · obtain ⟨c0, w0⟩ := wit_of_up h8 h9 l x.2 x.1.up
        obtain ⟨v, a, b⟩ := w0.clash
        rw [if_pos x, if_pos ⟨c0, by simp [a], v, a, b⟩, mul_one]
      · rw [if_neg x]; split_ifs <;> positivity
    · refine le_trans (le_of_eq (sum_eq_zero fun u _ => ?_)) (by positivity)
      exact if_neg fun x => hE (atMost_of_put x.1.2.2.1)
  · have back : ∀ j u, D j = some u → D = (D.drop j).put j u := fun j u x => by
      simp [DB.put, DB.drop, ← x]
    by_cases hD : S.ST D
    · obtain ⟨c, c', w, k⟩ := best_wit h8 h9 l hD
      refine le_trans (b := ∑ j, ((if j = c then 1 else 0) + if j = c' then 1 else 0))
        (sum_le_sum fun j _ => ?_) (by simp [sum_add_distrib]; norm_num)
      by_cases a : j = c
      · simp only [a, if_true]; split_ifs <;> norm_num
      · by_cases b : j = c'
        · simp only [b, if_true]; split_ifs <;> norm_num
        · rw [if_neg, if_neg a, if_neg b, add_zero]
          rintro ⟨u, x, y⟩
          have := k _ j u (back j u x) (Ne.symm a) (Ne.symm b)
          exact y.1.up ⟨Or.inl this.1, back j u x ▸ this.2⟩
    · refine le_trans (le_of_eq (sum_eq_zero fun j _ => ?_)) (by norm_num)
      exact if_neg fun ⟨u, x, y⟩ => hD (back j u x ▸ y.2)

theorem bil_level [Nonempty V] (h : Counts S q n wt luck p) (l : DB C V × (C → ℝ)) (s : ℕ)
    (t g : ℝ) (Q : DB C V → C → V → S.Ch → Prop)
    (hQ : ∀ pick : DB C V → S.Ch,
      Bil (fun E j u => Q E j u (pick (E.put j u))) √(g ^ 2 + p.lamB * s))
    (hE : ∀ E j u ch, Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s E j u → S.Edge E j u ch →
      ht S p l (E.put j u) = hgt S p l (E.put j u) ch → Q E j u ch) :
    Bil (Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s) √(g ^ 2 + p.lam * s) := by
  obtain ⟨h1, -, -, -, h5, -⟩ := h.signs
  have b : Bil (fun E j u => Cre (fun D => S.PP D ∧ t ≤ ht S p l D) l.1 s E j u ∧
      ¬ S.ST (E.put j u)) √(g ^ 2 + p.lamB * s) := by
    rcases isEmpty_or_nonempty S.Ch with hC | hC
    · intro x y _ _
      refine le_trans (le_of_eq (sum_eq_zero fun E _ => sum_eq_zero fun j _ =>
        sum_eq_zero fun u _ => ?_)) (by positivity)
      exact if_neg fun z => (attain (p := p) l z.1.2.2.2.2.1 z.2).elim fun ch _ => hC.false ch
    · refine (hQ fun D =>
        Classical.epsilon fun ch => S.bad D ch ∧ ht S p l D = hgt S p l D ch).mono
        (fun E j u z => ?_) le_rfl
      have k := Classical.epsilon_spec (attain (p := p) l z.1.2.2.2.2.1 z.2)
      exact hE E j u _ z.1 (creation h l z.1.2.1 z.2 k.1 k.2 z.1.up) k.2
  refine (Bil.union S.ST (bil_st h l s t) b (by positivity) (by positivity) (fun _ _ _ z => z.2)
    fun _ _ _ z => z.2).mono (fun E j u z => ?_) (le_of_eq ?_)
  · by_cases x : S.ST (E.put j u)
    · exact Or.inl ⟨z, x⟩
    · exact Or.inr ⟨z, x⟩
  · congr 1; unfold Params.lam; ring

theorem ht_levels [Nonempty V] (h : Counts S q n wt luck p) {i : ℕ} {l : DB C V × (C → ℝ)}
    (hl : Reach wt i l) (hi : i ≤ n) {s : ℕ} (hs : s ≤ q + n) :
    Levels S.PP (ht S p l) l.1 s p.a p.e √(p.gLo ^ 2 + p.lam * s) √(p.gHi ^ 2 + p.lam * s) p.r := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, h10, -⟩ := h.signs
  refine ⟨fun D hD => ⟨(ht_range h hl hi hD).1, (ht_range h hl hi hD).2.1⟩, fun t _ => ?_,
    fun t ht' => ?_, fun t _ E j _ hE hA => ?_⟩
  · exact bil_level h l s t p.gLo
      (fun E j u ch => E j = none ∧ (E.put j u).AtMost s ∧ S.Edge E j u ch) (h.creLo s hs)
      fun E j u ch c e _ => ⟨c.2.1, c.2.2.1, e⟩
  · refine bil_level h l s t p.gHi
      (fun E j u ch => E j = none ∧ (E.put j u).AtMost s ∧ S.Edge E j u ch ∧ S.last ch ≠ j)
      (h.creHi s hs) fun E j u ch c e k => ⟨c.2.1, c.2.2.1, e, fun x => ?_⟩
    have a := c.2.2.2.2.2
    have b := h.weights i l _ ch hl hi e.1 e.2.1
    rw [k, hgt, x, if_pos c.1] at a
    linarith [ht'.1]
  · obtain ⟨Rm, a, b⟩ := removal_set h hl hi hE hA.1
    refine le_trans (chance_mono fun u hu => by_contra fun x => ?_) a
    exact hu ⟨(b u x).1, hA.2.trans (b u x).2⟩

omit [Fintype V] in
theorem hgt_record {l : DB C V × (C → ℝ)} {j : C} (h1 : l.1 j = none) (h2 : l.2 j = 0) (v : V)
    (x : ℝ) (D : DB C V) (ch : S.Ch) :
    hgt S p (l.1.put j v, Function.update l.2 j x) D ch = hgt S p l D ch +
      (if j ∈ S.rd D ch ∧ j ≠ S.last ch then x else 0) + if S.last ch = j then p.a else 0 := by
  have e : inWt S (Function.update l.2 j x) D ch =
      inWt S l.2 D ch + if j ∈ S.rd D ch ∧ j ≠ S.last ch then x else 0 := by
    simp only [inWt]
    rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add (s := univ) _ (mem_univ j)]
    simp only [Function.update_self, h2, ite_self, add_zero]
    congr 1
    exact sum_congr rfl fun c hc => by rw [Function.update_of_ne (ne_of_mem_erase hc)]
  simp only [hgt, e]
  by_cases a : S.last ch = j
  · simp [a, h1, DB.put]
  · simp only [a, DB.put, Function.update_of_ne a, if_false]; ring

omit [Fintype C] [Fintype V] in
theorem record_keeps {Rc : DB C V} {j c : C} {v : V} (h : Rc c ≠ none) : Rc.put j v c ≠ none := by
  by_cases e : c = j
  · simp [e, DB.put]
  · simpa [DB.put, Function.update_of_ne e] using h

theorem ht_rise (h : Counts S q n wt luck p) {l : DB C V × (C → ℝ)} {E : DB C V} {j : C} {u : V}
    (h1 : l.1 j = none) (h2 : l.2 j = 0) (hE : E j = none) (x : ℝ) (hP : S.PP (E.put j u))
    (up : ¬ (S.PP E ∧ ht S p l (E.put j u) ≤ ht S p l E)) :
    let rise := ht S p (l.1.put j u, Function.update l.2 j x) (E.put j u) - ht S p l (E.put j u)
    ((∃ ch, S.Edge E j u ch ∧ S.last ch = j) ∧ p.a ≤ rise) ∨
      ((∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j) ∧ x ≤ rise) ∨
      ((∃ c, Wit S (E.put j u) j c ∧ l.1 c = none) ∧ p.e3 ≤ rise) ∨
      ((∃ c, Wit S (E.put j u) j c ∧ l.1 c ≠ none) ∧ p.e4 ≤ rise) := by
  obtain ⟨-, -, -, -, -, -, -, h8, h9, -⟩ := h.signs
  intro rise
  have rj : l.1.put j u j ≠ none := by simp [DB.put]
  have ne : ∀ {c}, l.1 c ≠ none → c ≠ j := fun hc e => hc (e ▸ h1)
  by_cases hs : S.ST (E.put j u)
  · have no2 : ¬ ∃ c c', Wit S (E.put j u) c c' ∧ l.1 c ≠ none ∧ l.1 c' ≠ none := by
      rintro ⟨c, c', w, a, b⟩
      have w' := w.of_put (ne a) (ne b)
      have s := st_iff.mpr ⟨_, _, w'⟩
      exact up ⟨Or.inl s,
        ht_le_of_flags h8 h9 hs s (fun _ => ⟨_, _, w', a⟩) fun _ => ⟨_, _, w', a, b⟩⟩
    by_cases four : ∃ c, Wit S (E.put j u) j c ∧ l.1 c ≠ none
    · refine Or.inr (Or.inr (Or.inr ⟨four, ?_⟩))
      obtain ⟨c, w, a⟩ := four
      simp only [rise]
      rw [ht, ht, if_pos hs, if_pos hs, if_neg no2, if_pos ⟨j, c, w, rj⟩,
        if_pos ⟨j, c, w, rj, record_keeps a⟩, if_pos ⟨c, j, w.symm, a⟩]
      linarith
    · obtain ⟨c0, w0⟩ := wit_of_up h8 h9 l hs up
      have no1 : ¬ ∃ c c', Wit S (E.put j u) c c' ∧ l.1 c ≠ none := by
        rintro ⟨c, c', w, a⟩
        by_cases b : c' = j
        · exact four ⟨c, (b ▸ w).symm, a⟩
        · have w' := w.of_put (ne a) b
          have s := st_iff.mpr ⟨_, _, w'⟩
          exact up ⟨Or.inl s,
            ht_le_of_flags h8 h9 hs s (fun _ => ⟨_, _, w', a⟩) fun z => absurd z no2⟩
      refine Or.inr (Or.inr (Or.inl ⟨⟨c0, w0, by_contra fun a => four ⟨c0, w0, a⟩⟩, ?_⟩))
      simp only [rise]
      rw [ht, ht, if_pos hs, if_pos hs, if_neg no2, if_neg no1, if_pos ⟨j, c0, w0, rj⟩]
      split_ifs <;> linarith
  · obtain ⟨ch, b, e⟩ := attain (p := p) l hP hs
    have ed := creation h l hE hs b e up
    have k := le_ht (p := p) (l.1.put j u, Function.update l.2 j x) hs b
    rw [hgt_record h1 h2, ← e] at k
    by_cases a : S.last ch = j
    · refine Or.inl ⟨⟨ch, ed, a⟩, ?_⟩
      rw [if_neg fun z => z.2 a.symm, if_pos a] at k
      simp only [rise]; linarith
    · refine Or.inr (Or.inl ⟨⟨ch, ed, a⟩, ?_⟩)
      rw [if_pos ⟨ed.2.2, Ne.symm a⟩, if_neg a] at k
      simp only [rise]; linarith

theorem ht_record_le (h : Counts S q n wt luck p) {l : DB C V × (C → ℝ)} {D : DB C V} {j : C}
    (h1 : l.1 j = none) (h2 : l.2 j = 0) (v : V) {x : ℝ} (hx : 0 ≤ x) (hP : S.PP D) :
    ht S p l D ≤ ht S p (l.1.put j v, Function.update l.2 j x) D := by
  obtain ⟨-, -, -, -, -, h6, -, h8, h9, -⟩ := h.signs
  by_cases hs : S.ST D
  · exact ht_le_of_flags h8 h9 hs hs (fun ⟨c, c', w, a⟩ => ⟨c, c', w, record_keeps a⟩)
      fun ⟨c, c', w, a, b⟩ => ⟨c, c', w, record_keeps a, record_keeps b⟩
  · obtain ⟨ch, b, e⟩ := attain (p := p) l hP hs
    refine le_trans ?_ (le_ht _ hs b)
    rw [hgt_record h1 h2, e]
    split_ifs <;> linarith

noncomputable def part (A : Set V) (x : ℝ) (u : V) : ℝ := if u ∈ A then x else 0

omit [Fintype V] in
theorem part_nonneg (A : Set V) {x : ℝ} (hx : 0 ≤ x) (u : V) : 0 ≤ part A x u := by
  unfold part; split_ifs
  · exact hx
  · exact le_rfl

omit [Fintype V] in
theorem part_mem {A : Set V} {x : ℝ} {u : V} (hu : u ∈ A) : part A x u = x := if_pos hu

theorem ht_call [Nonempty V] (h : Counts S q n wt luck p) {i : ℕ} {l : DB C V × (C → ℝ)}
    (hl : Reach wt i l) (hi : i < n) {j : C} (hj : l.1 j = none) :
    CallOk (omOf S.PP (ht S p l) p.w)
      (fun v => omOf S.PP (ht S p (l.1.put j v, Function.update l.2 j (wt l.1 j))) p.w) l.1 j q
      p.w p.r (p.w * (1 + p.e) / p.a * luck l.1 j + p.w ^ 2 * (p.μ i + p.μ3 + p.μ4 i)) := by
  intro E hE hW hL
  obtain ⟨h1, -, -, -, -, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h.signs
  have hM : (0 : ℝ) < Fintype.card V := card_pos'
  have he : 0 ≤ p.e := by linarith
  have hw : 0 ≤ p.w := by unfold Params.w; linarith
  have t0 := (reach_wt hl h14 j).2 hj
  obtain ⟨Rm, r1, r2⟩ : ∃ Rm : Set V, (chance Rm : ℝ) ≤ p.r ^ 2 ∧ ∀ u ∉ Rm, S.PP E →
      S.PP (E.put j u) ∧ ht S p l E ≤ ht S p l (E.put j u) := by
    by_cases hP : S.PP E
    · obtain ⟨Rm, a, b⟩ := removal_set h hl hi.le hE hP
      exact ⟨Rm, a, fun u hu _ => b u hu⟩
    · exact ⟨∅, by simp [chance, sq_nonneg], fun u _ x => absurd x hP⟩
  set A1 := {u | ∃ ch, S.Edge E j u ch ∧ S.last ch = j} with hA1
  set A2 := {u | ∃ ch, S.Edge E j u ch ∧ S.last ch ≠ j} with hA2
  set A3 := {u | ∃ c ∈ {c | E c ≠ none ∧ l.1 c = none}, ∃ v, E c = some v ∧ S.key j u = S.key c v}
    with hA3
  set A4 := {u | ∃ c ∈ {c | l.1 c ≠ none}, ∃ v, E c = some v ∧ S.key j u = S.key c v} with hA4
  have s2 := share A2 _ _ p.w (h.inner i l E j hl hi hW hE hL) (h14 _ _) (h12 i)
  have s3 := share A3 _ _ p.w ((clash_le h1 h.keys E j _ q hL).trans (h.third (by omega))) h8 h11
  have s4 := share A4 _ _ p.w
    ((clash_le h1 h.keys E j _ i (reach_size hl)).trans (h.fourth i hi)) h9 (h13 i)
  have s1 : (∑ u, part A1 (p.w * (1 + p.e) / p.a) u) / Fintype.card V ≤
      p.w * (1 + p.e) / p.a * luck l.1 j := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (h.luck l.1 E j hW hE) (by positivity))
    rw [System.lastChance, chance_eq, ← mul_div_assoc, mul_sum]
    simp [hA1, part]
  have s2' : (∑ u, part A2 (p.w ^ 2 / wt l.1 j) u) / Fintype.card V ≤ _ := s2.1
  have s3' : (∑ u, part A3 (p.w ^ 2 / p.e3) u) / Fintype.card V ≤ _ := s3.1
  have s4' : (∑ u, part A4 (p.w ^ 2 / p.e4) u) / Fintype.card V ≤ _ := s4.1
  have n1 := part_nonneg A1 (x := p.w * (1 + p.e) / p.a) (by positivity)
  have n2 := part_nonneg A2 (x := p.w ^ 2 / wt l.1 j) (div_nonneg (sq_nonneg _) (h14 _ _))
  have n3 := part_nonneg A3 (x := p.w ^ 2 / p.e3) (by positivity)
  have n4 := part_nonneg A4 (x := p.w ^ 2 / p.e4) (by positivity)
  have cost : ∀ τ > 0, p.w * (p.w - τ) / τ ≤ p.w ^ 2 / τ := fun τ hτ => by
    gcongr; nlinarith
  refine ⟨Rm, fun u => part A1 (p.w * (1 + p.e) / p.a) u + part A2 (p.w ^ 2 / wt l.1 j) u +
    part A3 (p.w ^ 2 / p.e3) u + part A4 (p.w ^ 2 / p.e4) u, r1,
    fun u => add_nonneg (add_nonneg (add_nonneg (n1 u) (n2 u)) (n3 u)) (n4 u), ?_, fun u => ?_⟩
  · simp only [sum_add_distrib, add_div]
    linarith
  have one : S.PP E → 1 ≤ omOf S.PP (ht S p l) p.w E := fun hP => by
    rw [omOf, if_pos hP, Params.w]; linarith [(ht_range h hl hi.le hP).2.1]
  by_cases hD : S.PP (E.put j u)
  · have mono := ht_record_le h hj t0 u (h14 l.1 j) hD
    by_cases up : S.PP E ∧ ht S p l (E.put j u) ≤ ht S p l E
    · by_cases hu : u ∈ Rm
      · refine Or.inr (Or.inl ⟨hu, ?_, one up.1⟩)
        simp only [omOf, hD, if_true]; linarith
      · have := (r2 u hu up.1).2
        refine Or.inl ?_
        simp only [omOf, hD, up.1, if_true]
        constructor <;> linarith [up.2]
    · refine Or.inr (Or.inr ?_)
      simp only [omOf, hD, if_true]
      rcases ht_rise h hj t0 hE (wt l.1 j) hD up with
        ⟨a, b⟩ | ⟨a, b⟩ | ⟨⟨c, w, a⟩, b⟩ | ⟨⟨c, w, a⟩, b⟩
      · refine ⟨p.a, h6, by linarith, ?_⟩
        rw [part_mem (show u ∈ A1 from a), show p.w - p.a = 1 + p.e by unfold Params.w; ring]
        linarith [n2 u, n3 u, n4 u]
      · refine ⟨_, s2.2 u a, by linarith, (cost _ (s2.2 u a)).trans ?_⟩
        rw [part_mem (show u ∈ A2 from a)]
        linarith [n1 u, n3 u, n4 u]
      · obtain ⟨v, x, y⟩ := w.clash
        have m : u ∈ A3 := ⟨c, ⟨by simp [x], a⟩, v, x, y⟩
        refine ⟨_, s3.2 u m, by linarith, (cost _ (s3.2 u m)).trans ?_⟩
        rw [part_mem m]
        linarith [n1 u, n2 u, n4 u]
      · obtain ⟨v, x, y⟩ := w.clash
        have m : u ∈ A4 := ⟨c, a, v, x, y⟩
        refine ⟨_, s4.2 u m, by linarith, (cost _ (s4.2 u m)).trans ?_⟩
        rw [part_mem m]
        linarith [n1 u, n2 u, n3 u]
  · by_cases hP : S.PP E
    · refine Or.inr (Or.inl ⟨by_contra fun hu => hD (r2 u hu hP).1, ?_, one hP⟩)
      simp [omOf, hD]
    · exact Or.inl (by simp [omOf, hD, hP])

end Aggregate.Iop.Oracle.Flow
