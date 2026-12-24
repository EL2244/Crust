import LowerBounds.Forks.Statement.Price
/-! # Proof of the price of safety -/
namespace LowerBounds.Forks.Price.Proof
open Finset Polynomial

variable {P : Type} [Fintype P] [DecidableEq P]

/-- The attack: block `b` goes to the honest set `X b`, whose members hear each other and the corrupt parties. -/
def split (C : Finset P) (X : Bool → Finset P) (hX : Disjoint (X false) (X true)) : Run Bool C where
  read p := if p ∈ X false then some false else if p ∈ X true then some true else none
  heard p := if p ∈ X false then C ∪ X false else if p ∈ X true then C ∪ X true else ∅
  true_statements p q hq := by
    have : q ∈ X true → q ∉ X false := fun h => Finset.disjoint_right.1 hX h
    split_ifs at hq ⊢ <;> simp_all

theorem split_opens (R : Rule Bool) (C : Finset P) (X : Bool → Finset P) (hX : Disjoint (X false) (X true)) (d : ℕ) (b : Bool)
    (hC : Disjoint C (X b)) (hg : gate R #C d b ≤ #(C ∪ X b)) : d + 1 ≤ #(C ∪ (split C X hX).senders R b) := by
  refine ((le_max_left _ _).trans hg).trans (card_le_card (union_subset_union_right fun p hp => ?_))
  have hm : R.m b ≤ #(C ∪ X b) := ((le_max_left _ _).trans (le_max_right _ _)).trans hg
  have h2 : p ∈ X true → p ∉ X false := fun h => Finset.disjoint_right.1 hX h
  have hh : (split C X hX).read p = some b ∧ (split C X hX).heard p = C ∪ X b := by
    cases b <;> simp_all [split]
  simp only [Run.senders, mem_filter, mem_univ, true_and, hh]
  exact ⟨Finset.disjoint_right.1 hC hp, hm.trans (card_le_card (subset_insert _ _))⟩

/-- Below the price some run gives enough points on both blocks. -/
theorem opens (R : Rule Bool) (C : Finset P) (d : Bool → ℕ)
    (hn : ¬ Fintype.card P + #C < gate R #C (d false) false + gate R #C (d true) true) :
    ∃ r : Run Bool C, ∀ b, d b + 1 ≤ #(C ∪ r.senders R b) := by
  have g : ∀ b, #C + 1 ≤ gate R #C (d b) b := fun b => (le_max_right _ _).trans (le_max_right _ _)
  have g0 := g false
  have g1 := g true
  have hc : #(Cᶜ) = Fintype.card P - #C := card_compl C
  obtain ⟨X, hX, cX⟩ := exists_subset_card_eq (s := Cᶜ) (n := gate R #C (d false) false - #C) (by omega)
  have hs : #(Cᶜ \ X) = #(Cᶜ) - #X := card_sdiff_of_subset hX
  have d0 : Disjoint C X := Finset.disjoint_right.2 fun p hp => mem_compl.1 (hX hp)
  have d1 : Disjoint C (Cᶜ \ X) := Finset.disjoint_right.2 fun p hp => mem_compl.1 (mem_sdiff.1 hp).1
  refine ⟨split C (fun b => if b then Cᶜ \ X else X) disjoint_sdiff, Bool.forall_bool.2
    ⟨split_opens _ _ _ _ _ _ d0 ?_, split_opens _ _ _ _ _ _ d1 ?_⟩⟩
  · show _ ≤ #(C ∪ X)
    rw [card_union_of_disjoint d0]; omega
  · show _ ≤ #(C ∪ (Cᶜ \ X))
    rw [card_union_of_disjoint d1]; omega

/-- The honest readers of a block. -/
def readers {B : Type} [DecidableEq B] {C : Finset P} (r : Run B C) (b : B) : Finset P := {p | p ∉ C ∧ r.read p = some b}

theorem gate_le {B : Type} [DecidableEq B] (R : Rule B) {C : Finset P} (r : Run B C) (d : ℕ) (b : B) (hd : #C ≤ d)
    (h : d + 1 ≤ #(C ∪ r.senders R b)) : gate R #C d b ≤ #C + #(readers r b) := by
  have sub : r.senders R b ⊆ readers r b := fun p hp => by
    simp only [Run.senders, readers, mem_filter, mem_univ, true_and] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have h1 : d + 1 ≤ #C + #(r.senders R b) := h.trans (card_union_le _ _)
  have h2 := card_le_card sub
  obtain ⟨p, hp⟩ : (r.senders R b).Nonempty := card_pos.1 (by omega)
  have h3 : R.m b ≤ #C + #(readers r b) := by
    have hp' := sub hp
    simp only [Run.senders, mem_filter, mem_univ, true_and] at hp
    refine hp.2.2.trans ((card_le_card (insert_subset (mem_union_right C hp') fun q hq => ?_)).trans (card_union_le _ _))
    by_cases hC : q ∈ C
    · exact mem_union_left _ hC
    · refine mem_union_right _ ?_
      simp only [readers, mem_filter, mem_univ, true_and]
      exact ⟨hC, ((r.true_statements p q hq).resolve_left hC).trans hp.2.1⟩
  simp only [gate, max_le_iff]; omega

/-- Above the price each run gives too few points on one of two blocks. -/
theorem short {B : Type} [DecidableEq B] (R : Rule B) (C : Finset P) {b b' : B} (hb : b ≠ b') {d d' : ℕ} (hd : #C ≤ d)
    (hd' : #C ≤ d') (h : Fintype.card P + #C < gate R #C d b + gate R #C d' b') (r : Run B C) :
    #(C ∪ r.senders R b) ≤ d ∨ #(C ∪ r.senders R b') ≤ d' := by
  by_contra hn
  push Not at hn
  have g0 := gate_le R r _ b hd hn.1
  have g1 := gate_le R r _ b' hd' hn.2
  have dj : Disjoint (readers r b) (readers r b') := Finset.disjoint_left.2 fun p h1 h2 => by
    simp only [readers, mem_filter, mem_univ, true_and] at h1 h2; exact hb (Option.some.inj (h1.2.symm.trans h2.2))
  have sub : readers r b ∪ readers r b' ⊆ Cᶜ := fun p hp => by
    simp only [readers, mem_union, mem_filter, mem_univ, true_and] at hp; exact mem_compl.2 (by tauto)
  have c1 := card_le_card sub
  rw [card_union_of_disjoint dj, card_compl] at c1
  have := card_le_univ C
  omega

variable {F I B : Type} [Field F] [DecidableEq B] {C : Finset P} {x : P → F}

omit [Fintype P] [DecidableEq P] in
theorem eq_zero (hx : Function.Injective x) {p : F[X]} {T : Finset P} (hd : p.natDegree + 1 ≤ #T)
    (h : ∀ q ∈ T, p.eval (x q) = 0) : p = 0 := by
  classical
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p (T.image x) (fun a ha => ?_) ?_
  · obtain ⟨q, hq, rfl⟩ := mem_image.1 ha; exact h q hq
  · rw [card_image_of_injective _ hx]; omega

theorem sub_le {p q : F[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p - q).natDegree ≤ n :=
  (natDegree_sub_le _ _).trans (max_le hp hq)
theorem add_le {p q : F[X]} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) : (p + q).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le hp hq)
theorem smul_le (a : F) {p : F[X]} {n : ℕ} (hp : p.natDegree ≤ n) : (Polynomial.C a * p).natDegree ≤ n :=
  (natDegree_C_mul_le _ _).trans hp

section Needs
variable {R : Rule Bool} {c : Unit → Bool → F}

/-- The difference of the polynomials of the points for block `b` under two sharings. -/
noncomputable def gap (c : Unit → Bool → F) (s s' : Shares F Unit R) (b : Bool) : F[X] :=
  (s.Y () - s'.Y ()) + Polynomial.C (c () b) * (s.S - s'.S) + (s.O () b - s'.O () b)

theorem gap_eval (s s' : Shares F Unit R) (b : Bool) (a : F) :
    (gap c s s' b).eval a = s.point c () b a - s'.point c () b a := by
  simp [gap, Shares.point]; ring

theorem gap_vanishes {r : Unit → Run Bool C} {s s' : Shares F Unit R} (h : Alike r x c s s') (b : Bool) :
    ∀ q ∈ C ∪ (r ()).senders R b, (gap c s s' b).eval (x q) = 0 := fun q hq => by
  rw [gap_eval, sub_eq_zero]
  rcases mem_union.1 hq with hq | hq
  · simp only [Shares.point, (h.1 q hq).1, ((h.1 q hq).2 ()).1, ((h.1 q hq).2 ()).2 b]
  · exact h.2 () b q hq

theorem gap_zero (hx : Function.Injective x) {r : Unit → Run Bool C} {s s' : Shares F Unit R} (h : Alike r x c s s')
    (b : Bool) (hb : R.d b + 1 ≤ #(C ∪ (r ()).senders R b)) : gap c s s' b = 0 :=
  eq_zero hx (le_trans (Nat.succ_le_succ (add_le (add_le ((sub_le (s.degY _) (s'.degY _)).trans (le_max_left _ _))
    (smul_le _ ((sub_le s.degS s'.degS).trans ((le_max_left _ _).trans (le_max_right _ _)))))
    ((sub_le (s.degO _ b) (s'.degO _ b)).trans ((le_max_right _ _).trans (le_max_right _ _))))) hb) (gap_vanishes h b)

theorem key_eq (hc : c () false ≠ c () true) {s s' : Shares F Unit R} (h : ∀ b, gap c s s' b = 0) :
    s.S.eval 0 = s'.S.eval 0 := by
  have h0 := gap_eval (c := c) s s' false 0
  have h1 := gap_eval (c := c) s s' true 0
  simp only [h, eval_zero, Shares.point, Shares.zero] at h0 h1
  refine mul_left_cancel₀ (sub_ne_zero.2 hc) ?_
  linear_combination h1 - h0

theorem fixes_diff (hx : Function.Injective x) (hc : c () false ≠ c () true) {r : Unit → Run Bool C} (b : Bool)
    (h0 : R.d b + 1 ≤ #(C ∪ (r ()).senders R b)) (h1 : R.diff + 1 ≤ #(C ∪ (r ()).senders R (!b))) : Fixes r R x c := by
  intro s s' h
  have z := gap_zero hx h b h0
  have k : ∀ b, (s.O () b - s'.O () b).natDegree ≤ R.diff := fun b => (sub_le (s.degO _ b) (s'.degO _ b)).trans (by
    cases b <;> simp [Rule.diff])
  have e : gap c s s' (!b) = Polynomial.C (c () (!b) - c () b) * (s.S - s'.S) +
      ((s.O () (!b) - s'.O () (!b)) - (s.O () b - s'.O () b)) := by
    rw [← sub_zero (gap c s s' (!b)), ← z]; simp only [gap, map_sub]; ring
  have z' : gap c s s' (!b) = 0 := eq_zero hx (le_trans (Nat.succ_le_succ (e ▸ add_le
    (smul_le _ ((sub_le s.degS s'.degS).trans (le_max_left _ _))) (sub_le (k _) (k _)))) h1) (gap_vanishes h _)
  exact key_eq hc fun b' => by cases b <;> cases b' <;> assumption

end Needs

omit [Fintype P] [DecidableEq P] in
/-- A polynomial with a given value at 0 that vanishes on a set of places. -/
theorem exists_bump (hx : ∀ p, x p ≠ 0) (T : Finset P) (a : F) :
    ∃ w : F[X], w.natDegree ≤ #T ∧ w.eval 0 = a ∧ ∀ q ∈ T, w.eval (x q) = 0 := by
  have h : ∏ q ∈ T, (0 - x q) ≠ 0 := prod_ne_zero_iff.2 fun q _ => by simpa using hx q
  refine ⟨Polynomial.C (a / ∏ q ∈ T, (0 - x q)) * ∏ q ∈ T, (X - Polynomial.C (x q)), smul_le _ ?_, ?_, fun q hq => ?_⟩
  · exact (natDegree_prod_le _ _).trans (by simp)
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]; exact div_mul_cancel₀ _ h
  · simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    exact mul_eq_zero_of_right _ (prod_eq_zero hq (sub_self _))

/-- The key moves along a polynomial that vanishes on `T`. The points of each other block come from `T`, or its sharing
of zero takes up the change. -/
theorem hides {R : Rule B} (hx : ∀ p, x p ≠ 0) (he : R.e ≤ R.y) {r : I → Run B C} (b : I → B) (T : Finset P)
    (hC : C ⊆ T) (hT : #T ≤ R.e)
    (h : ∀ i b', b' ≠ b i → (r i).senders R b' ⊆ T ∨ (T = C ∧ #(C ∪ (r i).senders R b') ≤ R.k b')) : Hides r R x := by
  refine ⟨b, fun c s key => ?_⟩
  obtain ⟨w, w1, w2, w3⟩ := exists_bump hx T (key - s.S.eval 0)
  have : ∀ i b', ∃ o : F[X], o.natDegree ≤ R.k b' ∧ o.eval 0 = 0 ∧ (∀ q ∈ C, o.eval (x q) = 0) ∧
      ∀ q ∈ (r i).senders R b', (c i b' - c i (b i)) * w.eval (x q) + o.eval (x q) = 0 := fun i b' => by
    by_cases hb : b' = b i
    · exact ⟨0, by simp, by simp, by simp, by simp [hb]⟩
    rcases h i b' hb with h | ⟨rfl, h⟩
    · exact ⟨0, by simp, by simp, by simp, fun q hq => by simp [w3 q (h hq)]⟩
    · obtain ⟨v, v1, v2, v3⟩ := exists_bump hx (T ∪ (r i).senders R b') (key - s.S.eval 0)
      exact ⟨Polynomial.C (c i b' - c i (b i)) * (v - w), smul_le _ (sub_le (v1.trans h)
        (w1.trans ((card_le_card subset_union_left).trans h))), by simp [v2, w2],
        fun q hq => by simp [w3 q hq, v3 q (mem_union_left _ hq)], fun q hq => by simp [v3 q (mem_union_right _ hq)]⟩
  choose o o1 o2 o3 o4 using this
  refine ⟨⟨fun i => s.Y i - Polynomial.C (c i (b i)) * w, s.S + w, fun i b' => s.O i b' + o i b',
    fun i => sub_le (s.degY i) (smul_le _ ((w1.trans hT).trans he)), add_le s.degS (w1.trans hT),
    fun i b' => add_le (s.degO _ _) (o1 _ _), fun i b' => by simp [s.zero, o2]⟩,
    ⟨fun q hq => ⟨by simp [w3 q (hC hq)], fun i => ⟨by simp [w3 q (hC hq)], fun b' => by simp [o3 i b' q hq]⟩⟩,
      fun i b' q hq => ?_⟩, by simp [w2], fun i => ?_⟩
  · simp only [Shares.point, eval_sub, eval_mul, eval_C, eval_add]
    linear_combination -o4 i b' q hq
  · simp only [Shares.point, eval_sub, eval_mul, eval_C, eval_add, o2]; ring

theorem price : Claim := by
  intro P F _ _ _ R C x hx h0
  refine ⟨fun c hc h => ⟨by_contra fun hn => ?_, fun b => by_contra fun hn => ?_⟩, fun hf he h r => ?_⟩
  · obtain ⟨r, hr⟩ := opens R C R.d hn
    exact h (fun _ => r) fun s s' a => key_eq hc fun b => gap_zero hx a b (hr b)
  · obtain ⟨r, hr⟩ := opens R C (fun b' => if b' = b then R.d b else R.diff) (by cases b <;> simpa [add_comm] using hn)
    exact h (fun _ => r) (fixes_diff hx hc b (by simpa using hr b) (by simpa using hr (!b)))
  · obtain ⟨b, hb⟩ : ∃ b, #(C ∪ (r ()).senders R b) ≤ max R.e (R.k b) :=
      (short R C Bool.false_ne_true (hf.trans (le_max_left _ _)) (hf.trans (le_max_left _ _)) h (r ())).elim
        (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
    have one : ∀ b', b' ≠ !b → b' = b := by cases b <;> simp
    rcases le_max_iff.1 hb with hb | hb
    · exact hides h0 he (fun _ => !b) _ subset_union_left hb fun _ b' h' => .inl (one b' h' ▸ subset_union_right)
    · exact hides h0 he (fun _ => !b) C subset_rfl hf fun _ b' h' => .inr ⟨rfl, one b' h' ▸ hb⟩

theorem many : Many := by
  intro P F I B _ _ _ _ _ R C x r h0
  refine ⟨fun hf he h => ?_, fun ⟨b, h⟩ c h' => ?_⟩
  · have : ∀ i, ∃ b, ∀ b' ≠ b, #(C ∪ (r i).senders R b') ≤ max #C (R.k b') := fun i => by
      by_cases hb : ∃ b, ¬ #(C ∪ (r i).senders R b) ≤ max #C (R.k b)
      · obtain ⟨b, hb⟩ := hb
        exact ⟨b, fun b' h' => (short R C h' (le_max_left _ _) (le_max_left _ _) (h _ _ h') (r i)).resolve_right hb⟩
      · exact ⟨Classical.arbitrary B, fun b' _ => not_not.1 (not_exists.1 hb b')⟩
    choose b hb using this
    refine hides h0 he b C subset_rfl hf fun i b' h' => (le_max_iff.1 (hb i b' h')).imp (fun h => ?_) fun h => ⟨rfl, h⟩
    exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left h).ge
  · obtain ⟨s', h1, h2, _⟩ := h c ⟨fun _ => 0, 0, fun _ _ => 0, by simp, by simp, by simp, by simp⟩ 1
    simpa [h2] using h' _ _ h1

end LowerBounds.Forks.Price.Proof
