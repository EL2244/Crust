import OneRound.Primitives

/-! Helpers for games: runs against a state, events that a run cannot foresee, programming and hybrids. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

variable {X X' : Type} {Y : X → Type} {Y' : X' → Type} {α β σ σ' : Type}

@[simp] theorem Alg.run_pure (O : Oracle Y) (a : α) : (pure a : Alg Y α).run O = a := rfl
@[simp] theorem Alg.run_ret (O : Oracle Y) (a : α) : (Alg.ret a : Alg Y α).run O = a := rfl
@[simp] theorem Alg.run_bind' (O : Oracle Y) (A : Alg Y α) (f : α → Alg Y β) : (A >>= f).run O = (f (A.run O)).run O :=
  Alg.run_bind O A f
@[simp] theorem Alg.run_map (O : Oracle Y) (A : Alg Y α) (f : α → β) : (f <$> A).run O = f (A.run O) :=
  Alg.run_bind O A _
@[simp] theorem Alg.run_query (O : Oracle Y) (x : X) : (Alg.query x).run O = O x := rfl
theorem Alg.run_ite (O : Oracle Y) (p : Prop) [Decidable p] (A B : Alg Y α) :
    (if p then A else B).run O = if p then A.run O else B.run O := by split_ifs <;> rfl

@[simp] theorem Alg.run_sub (O : Oracle Y') (f : ∀ x, Alg Y' (Y x)) (A : Alg Y α) :
    (A.sub f).run O = A.run fun x => (f x).run O := by
  induction A with
  | ret a => rfl
  | ask x next ih => simp [sub, run, ih]

section Each
variable {ι : Type} {γ : ι → Type} (f : ∀ i, Alg Y (γ i)) (O : Oracle Y)

theorem Alg.run_list (l : List ι) : (list f l).run O = fun i _ => (f i).run O := by
  induction l with
  | nil => funext i h; simp at h
  | cons a l ih =>
    funext i h
    simp only [list, run_bind, run_ret, ih]
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]

@[simp] theorem Alg.run_each [Fintype ι] : (each f).run O = fun i => (f i).run O := by simp [each, run_list]

theorem Alg.queried_bind (A : Alg Y α) (g : α → Alg Y β) :
    (A.bind g).queried O = A.queried O ∪ (g (A.run O)).queried O := by
  induction A with
  | ret a => simp [Alg.bind, queried]
  | ask x next ih => simp [Alg.bind, queried, run, ih]

theorem Alg.mem_queried_list (l : List ι) {x} : x ∈ (list f l).queried O ↔ ∃ i ∈ l, x ∈ (f i).queried O := by
  induction l with
  | nil => simp [list, queried]
  | cons a l ih => simp [list, queried_bind, queried, ih]

theorem Alg.mem_queried_each [Fintype ι] {x} : x ∈ (each f).queried O ↔ ∃ i, x ∈ (f i).queried O := by
  simp [each, queried_bind, queried, mem_queried_list]

theorem Alg.Queries.each [Fintype ι] {n : ι → ℕ} (h : ∀ i, (f i).Queries (n i)) : (Alg.each f).Queries (∑ i, n i) := by
  have list (l : List ι) : (Alg.list f l).Queries (l.map n).sum := by
    induction l with
    | nil => trivial
    | cons a l ih => exact (h a).bind fun y => ih.map _
  simpa [Alg.each, Finset.sum_map_toList] using (list univ.toList).map _

end Each

section
variable {Z : X' → Type} (O : Oracle Y) (O' : Oracle Z)
@[simp] theorem Alg.run_inl (x : X) : (Alg.inl x).run (O.both O') = O x := rfl
@[simp] theorem Alg.run_inr (x : X') : (Alg.inr x).run (O.both O') = O' x := rfl
@[simp] theorem Alg.run_left (A : Alg Y α) : A.left.run (O.both O') = A.run O := by simp [left]
end

/-- `Alg.play` with steps that need no oracle. -/
noncomputable def Alg.drive (step : σ → ∀ x, Y x × σ) (ok : σ → Prop) : Alg Y Bool → σ → Bool × σ
  | .ret a, s => (a, s)
  | .ask x next, s => if ok (step s x).2 then (next (step s x).1).drive step ok (step s x).2 else (false, s)

@[simp] theorem Alg.run_play (O : Oracle Y') (step : σ → ∀ x, Alg Y' (Y x × σ)) (ok : σ → Prop) (A : Alg Y Bool) (s : σ) :
    (A.play step ok s).run O = A.drive (fun s x => (step s x).run O) ok s := by
  induction A generalizing s with
  | ret a => rfl
  | ask x next ih => simp only [play, drive, run_bind]; split_ifs <;> simp [ih]

/-- A step within `ok` is `bad`. -/
def Alg.Ever (step : σ → ∀ x, Y x × σ) (ok : σ → Prop) (bad : σ → X → Prop) : Alg Y Bool → σ → Prop
  | .ret _, _ => False
  | .ask x next, s => ok (step s x).2 ∧ (bad s x ∨ (next (step s x).1).Ever step ok bad (step s x).2)

section Drive
variable {step : σ → ∀ x, Y x × σ} {step' : σ' → ∀ x, Y x × σ'} {ok : σ → Prop} {ok' : σ' → Prop} {bad : σ → X → Prop}

/-- A run that ends within the bounds is not stopped. -/
theorem Alg.drive_of_ok (down : ∀ s x, ok (step s x).2 → ok s) (A : Alg Y Bool) (s : σ)
    (h : ok (A.drive step (fun _ => True) s).2) : A.drive step ok s = A.drive step (fun _ => True) s := by
  have back (A : Alg Y Bool) (s : σ) (h : ok (A.drive step (fun _ => True) s).2) : ok s := by
    induction A generalizing s with
    | ret a => exact h
    | ask x next ih => exact down s x (ih _ _ (by simpa [drive] using h))
  induction A generalizing s with
  | ret a => rfl
  | ask x next ih =>
    simp only [drive, ite_true] at h ⊢
    rw [ite_eq_left (back _ _ h), ih _ _ h]

theorem Alg.not_ever (A : Alg Y Bool) (s : σ) : ¬ A.Ever step ok (fun _ _ => False) s := by
  induction A generalizing s with
  | ret a => exact id
  | ask x next ih => simp [Ever, ih]

theorem Alg.drive_inv {Good : σ → Prop} (keep : ∀ s x, Good s → ok (step s x).2 → ¬ bad s x → Good (step s x).2)
    (A : Alg Y Bool) (s : σ) (h : Good s) (never : ¬ A.Ever step ok bad s) : Good (A.drive step ok s).2 := by
  induction A generalizing s with
  | ret a => exact h
  | ask x next ih =>
    simp only [drive, Ever, not_and, not_or] at never ⊢
    split_ifs with hk
    · exact ih _ _ (keep s x h hk (never hk).1) (never hk).2
    · exact h

/-- Two runs agree if their steps agree on the way to the last state `τ` of the first. -/
theorem Alg.drive_rel {R : σ → σ' → Prop} {Le : σ → σ → Prop} {τ : σ} (refl : ∀ s, Le s s)
    (trans : ∀ s t u, Le s t → Le t u → Le s u) (mono : ∀ s x, Le s (step s x).2)
    (stop : ∀ s s' x, R s s' → ¬ ok (step s x).2 → ¬ ok' (step' s' x).2)
    (go : ∀ s s' x, R s s' → ok (step s x).2 → ¬ bad s x → Le (step s x).2 τ →
      (step' s' x).1 = (step s x).1 ∧ ok' (step' s' x).2 ∧ R (step s x).2 (step' s' x).2)
    (A : Alg Y Bool) (s : σ) (s' : σ') (h : R s s') (never : ¬ A.Ever step ok bad s) (last : (A.drive step ok s).2 = τ) :
    (A.drive step' ok' s').1 = (A.drive step ok s).1 ∧ R (A.drive step ok s).2 (A.drive step' ok' s').2 := by
  have later (A : Alg Y Bool) (s : σ) : Le s (A.drive step ok s).2 := by
    induction A generalizing s with
    | ret a => exact refl s
    | ask x next ih =>
      simp only [drive]
      split_ifs
      · exact trans _ _ _ (mono s x) (ih _ _)
      · exact refl s
  induction A generalizing s s' with
  | ret a => exact ⟨rfl, h⟩
  | ask x next ih =>
    simp only [drive, Ever, not_and, not_or] at never last ⊢
    by_cases hk : ok (step s x).2
    · rw [ite_eq_left hk] at last ⊢
      obtain ⟨h1, h2, h3⟩ := go s s' x h hk (never hk).1 (last ▸ later _ _)
      rw [ite_eq_left h2, h1]
      exact ih _ _ _ h3 (never hk).2 last
    · rw [ite_eq_right hk, ite_eq_right (stop s s' x h hk)]
      exact ⟨rfl, h⟩

end Drive

theorem Pr_inst {Ω : Type} (i j : Fintype Ω) (p : Ω → Prop) : @Pr Ω i p = @Pr Ω j p := by
  rw [Subsingleton.elim i j]

variable {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
/-- If the value `get ω` can be set freely within `U` and at most `n` values are bad, a share `n / |V|` of `U` is bad. -/
theorem card_bad_le {V : Type} [Fintype V] (get : Ω → V) (set : Ω → V → Ω) (U : Finset Ω) (bad : Ω → Prop) (n : ℕ)
    (closed : ∀ ω ∈ U, ∀ v, set ω v ∈ U) (get_set : ∀ ω ∈ U, ∀ v, get (set ω v) = v)
    (set_set : ∀ ω ∈ U, ∀ v, set (set ω v) (get ω) = ω) (few : ∀ ω ∈ U, #{v | bad (set ω v)} ≤ n) :
    (#{ω ∈ U | bad ω} : ℝ) ≤ n / Fintype.card V * #U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨ω₀, -⟩
  · simp
  have : Nonempty V := ⟨get ω₀⟩
  have count : #({ω ∈ U | bad ω} ×ˢ (univ : Finset V)) ≤ #(U.sigma fun ω => ({v | bad (set ω v)} : Finset V)) := by
    refine card_le_card_of_injOn (fun p => ⟨set p.1 p.2, get p.1⟩) (fun p hp => ?_) fun p hp p' hp' h => ?_
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, mem_sigma, mem_univ, true_and] at hp ⊢
      exact ⟨closed _ hp.1.1 _, by rw [set_set _ hp.1.1]; exact hp.1.2⟩
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_filter, Sigma.mk.injEq, heq_eq_eq] at hp hp' h
      refine Prod.ext ?_ ?_
      · rw [← set_set _ hp.1.1 p.2, h.1, h.2, set_set _ hp'.1.1]
      · rw [← get_set _ hp.1.1 p.2, h.1, get_set _ hp'.1.1]
  rw [card_product, card_sigma, card_univ] at count
  have := count.trans (sum_le_card_nsmul _ _ n few)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  rw [smul_eq_mul, mul_comm _ n] at this
  exact_mod_cast this

/-- `Same s ω ω'` says that `ω'` agrees with `ω` on what the run has read up to the state `s`. If each step is bad with
probability at most `w` given what was read, and `Φ` adds up the weights, some step is bad with probability at most the
bound on `Φ`. -/
theorem Pr_ever (A : Ω → Alg Y Bool) (step : Ω → σ → ∀ x, Y x × σ) (ok : σ → Prop) (bad : Ω → σ → X → Prop)
    (Inv : Ω → σ → Prop) (Same : σ → Ω → Ω → Prop) (w : σ → X → ℝ) (Φ : σ → ℝ) (r : ℝ) (s₀ : σ)
    (start : ∀ ω, Inv ω s₀) (view : ∀ ω ω', Same s₀ ω ω' → A ω' = A ω) (low : Φ s₀ ≤ r)
    (keep : ∀ ω s x, Inv ω s → ok (step ω s x).2 → Inv ω (step ω s x).2)
    (read : ∀ ω ω' s x, Inv ω s → ok (step ω s x).2 → Same (step ω s x).2 ω ω' → Same s ω ω' ∧ step ω' s x = step ω s x)
    (bet : ∀ s x (U : Finset Ω), (∀ ω ∈ U, Inv ω s) → (∀ ω ∈ U, ∀ ω', Same s ω ω' → ω' ∈ U) →
      (#{ω ∈ U | bad ω s x} : ℝ) ≤ w s x * #U)
    (pay : ∀ ω s x, Inv ω s → ok (step ω s x).2 → Φ s + w s x ≤ Φ (step ω s x).2)
    (bound : ∀ ω s, Inv ω s → ok s → Φ s ≤ r) :
    Pr (fun ω => (A ω).Ever (step ω) ok (bad ω) s₀) ≤ r - Φ s₀ := by
  have fibres {T : Type} [DecidableEq T] (U : Finset Ω) (f : Ω → T) (p : Ω → Prop) [DecidablePred p] (c : ℝ)
      (h : ∀ ω ∈ U, (#{ω' ∈ U.filter (f · = f ω) | p ω'} : ℝ) ≤ c * #(U.filter (f · = f ω))) :
      (#{ω ∈ U | p ω} : ℝ) ≤ c * #U := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := U.image f) fun ω hω => mem_image_of_mem f hω,
      card_eq_sum_card_fiberwise (f := f) (t := U.image f) fun ω hω => mem_image_of_mem f (mem_filter.1 hω).1]
    push_cast
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨ω, hω, rfl⟩ := mem_image.1 ht
    rw [filter_comm]
    exact h ω hω
  have main (B : Alg Y Bool) (s : σ) (U : Finset Ω) (hU : ∀ ω ∈ U, Inv ω s)
      (closed : ∀ ω ∈ U, ∀ ω', Same s ω ω' → ω' ∈ U) (low : Φ s ≤ r) :
      (#{ω ∈ U | B.Ever (step ω) ok (bad ω) s} : ℝ) ≤ (r - Φ s) * #U := by
    induction B generalizing s U with
    | ret a =>
      rw [filter_false_of_mem fun _ _ => by simp [Alg.Ever]]
      simpa using mul_nonneg (sub_nonneg.2 low) (Nat.cast_nonneg _)
    | ask x next ih =>
      by_cases some : ∃ ω ∈ U, ok (step ω s x).2
      swap
      · rw [filter_false_of_mem fun ω hω h => some ⟨ω, hω, h.1⟩]
        simpa using mul_nonneg (sub_nonneg.2 low) (Nat.cast_nonneg _)
      obtain ⟨ω₀, h₀, k₀⟩ := some
      have room : Φ s + w s x ≤ r := (pay _ _ _ (hU _ h₀) k₀).trans (bound _ _ (keep _ _ _ (hU _ h₀) k₀) k₀)
      have rest : (#{ω ∈ U | ok (step ω s x).2 ∧ (next (step ω s x).1).Ever (step ω) ok (bad ω) (step ω s x).2} : ℝ) ≤
          (r - Φ s - w s x) * #U := by
        refine fibres U (fun ω => step ω s x) _ _ fun ω hω => ?_
        by_cases hk : ok (step ω s x).2
        · have := ih (step ω s x).1 (step ω s x).2 (U.filter fun ω' => step ω' s x = step ω s x)
            (fun ω' h => by
              obtain ⟨h1, h2⟩ := mem_filter.1 h
              exact h2 ▸ keep _ _ _ (hU _ h1) (h2 ▸ hk))
            (fun ω' h ω'' same => by
              obtain ⟨h1, h2⟩ := mem_filter.1 h
              obtain ⟨h3, h4⟩ := read ω' ω'' s x (hU _ h1) (h2 ▸ hk) (h2 ▸ same)
              exact mem_filter.2 ⟨closed _ h1 _ h3, h4.trans h2⟩)
            (bound _ _ (keep _ _ _ (hU _ hω) hk) hk)
          refine le_trans (le_of_eq ?_) (this.trans ?_)
          · congr 2
            ext ω'
            simp only [mem_filter, and_congr_right_iff]
            rintro ⟨-, h⟩
            simp [h, hk]
          · have := pay _ _ _ (hU _ hω) hk
            exact mul_le_mul_of_nonneg_right (show r - Φ (step ω s x).2 ≤ _ by linarith) (Nat.cast_nonneg _)
        · rw [filter_false_of_mem fun ω' h => by simp [(mem_filter.1 h).2, hk]]
          simpa using mul_nonneg (show 0 ≤ r - Φ s - w s x by linarith) (Nat.cast_nonneg _)
      have split : #{ω ∈ U | (Alg.ask x next).Ever (step ω) ok (bad ω) s} ≤ #{ω ∈ U | bad ω s x} +
          #{ω ∈ U | ok (step ω s x).2 ∧ (next (step ω s x).1).Ever (step ω) ok (bad ω) (step ω s x).2} := by
        refine le_trans (card_le_card fun ω => ?_) (card_union_le _ _)
        simp only [mem_filter, mem_union]
        simp only [Alg.Ever]
        tauto
      have := bet s x U hU closed
      have : (_ : ℝ) ≤ _ := Nat.cast_le.2 split
      push_cast at this
      linarith
  have := fibres univ A (fun ω => (A ω).Ever (step ω) ok (bad ω) s₀) (r - Φ s₀) fun ω _ => by
    refine le_trans (le_of_eq ?_) (main (A ω) s₀ _ (fun ω' _ => start ω') (fun ω' h ω'' same => ?_) low)
    · congr 2
      exact filter_congr fun ω' h => by rw [(mem_filter.1 h).2]
    · exact mem_filter.2 ⟨mem_univ _, (view _ _ same).trans (mem_filter.1 h).2⟩
  rw [Pr_eq_card]
  rcases isEmpty_or_nonempty Ω with _ | _
  · simpa using low
  · rwa [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]

/-- Programming: if, on good outcomes, an injection chosen by the result `t ω` of a simulation makes a game give the
same result, the game gives each result at least as often. -/
theorem Pr_le_of_program {τ : Type} (t t' : Ω → τ) (e : τ → Ω → Ω) (inj : ∀ a, Function.Injective (e a)) (good : Ω → Prop)
    (h : ∀ ω, good ω → t' (e (t ω) ω) = t ω) (p : τ → Prop) :
    Pr (fun ω => good ω ∧ p (t ω)) ≤ Pr fun ω => p (t' ω) := by
  refine Pr_le_of_injOn (fun ω => e (t ω) ω) (fun ω hω ω' hω' eq => ?_) fun ω hω => by rw [h ω hω.1]; exact hω.2
  have : t ω = t ω' := by rw [← h ω hω.1, ← h ω' hω'.1]; exact congrArg t' eq
  exact inj (t ω) (eq.trans (by rw [this]))

/-- Two games that one simulation matches on good outcomes differ by at most the probability of a bad one. -/
theorem abs_Pr_sub_le_of_program {τ : Type} (t t₁ t₀ : Ω → τ) (e₁ e₀ : τ → Ω → Ω) (inj₁ : ∀ a, Function.Injective (e₁ a))
    (inj₀ : ∀ a, Function.Injective (e₀ a)) (good : Ω → Prop) (h₁ : ∀ ω, good ω → t₁ (e₁ (t ω) ω) = t ω)
    (h₀ : ∀ ω, good ω → t₀ (e₀ (t ω) ω) = t ω) (p : τ → Prop) :
    |Pr (fun ω => p (t₁ ω)) - Pr fun ω => p (t₀ ω)| ≤ Pr fun ω => ¬ good ω := by
  rcases isEmpty_or_nonempty Ω with _ | _
  · simp [Pr]
  have a₁ := Pr_le_of_program t t₁ e₁ inj₁ good h₁ p
  have b₁ := Pr_le_of_program t t₁ e₁ inj₁ good h₁ (¬ p ·)
  have a₀ := Pr_le_of_program t t₀ e₀ inj₀ good h₀ p
  have b₀ := Pr_le_of_program t t₀ e₀ inj₀ good h₀ (¬ p ·)
  have cover : Pr good ≤ Pr (fun ω => good ω ∧ p (t ω)) + Pr fun ω => good ω ∧ ¬ p (t ω) :=
    (Pr_mono fun ω _ => by tauto).trans (Pr_or _ _)
  rw [Pr_not fun ω => p (t₁ ω)] at b₁
  rw [Pr_not fun ω => p (t₀ ω)] at b₀
  rw [Pr_not good, abs_le]
  constructor <;> linarith

/-- The hybrid argument over keys. -/
theorem abs_Pr_keys_le [Fintype X] [∀ x, Fintype (Y x)] {R Key In V ι : Type} [Fintype R] [Fintype Key] [Nonempty Key]
    [Fintype In] [Fintype V] [Nonempty V] [Fintype ι] (F : Key → In → Alg Y V)
    (B : R → Alg (Both Y fun _ : ι × In => V) Bool) {ε : ℝ} (h : ∀ J i, prfAdv F (hybrid F B J i) ≤ ε) :
    |Pr (fun ((O, key, r) : Oracle Y × (ι → Key) × R) =>
        (B r).run (O.both fun p : ι × In => (F (key p.1) p.2).run O) = true) -
      Pr fun ((O, f, r) : Oracle Y × (ι → In → V) × R) => (B r).run (O.both fun p : ι × In => f p.1 p.2) = true| ≤
      Fintype.card ι * ε := by
  let game (J : Finset ι) : ℝ := Pr fun ((O, r, key, f) : Oracle Y × R × (ι → Key) × (ι → In → V)) =>
    (B r).run (O.both fun p : ι × In => if p.1 ∈ J then f p.1 p.2 else (F (key p.1) p.2).run O) = true
  have run (J i O g r key f) : (hybrid F B J i (r, key, f)).run (Oracle.both O g) = (B r).run (O.both fun p : ι × In =>
      if p.1 = i then g p.2 else if p.1 ∈ J then f p.1 p.2 else (F (key p.1) p.2).run O) := by
    simp only [hybrid, Alg.run_sub]
    congr 1
    funext x
    rcases x with x | ⟨j, x⟩
    · rfl
    · simp only [Oracle.both]; split_ifs <;> simp
  have hop (J : Finset ι) (i : ι) (hi : i ∉ J) : |game J - game (insert i J)| ≤ ε := by
    refine le_trans (le_of_eq ?_) (h J i)
    unfold prfAdv
    congr 2
    · unfold game
      rw [← Pr_marginal (B := Oracle Y × R × (ι → Key) × (ι → In → V)) (C := Key)
        (A := Oracle Y × Key × R × (ι → Key) × (ι → In → V))
        ⟨fun (O, k, r, key, f) => ((O, r, Function.update key i k, f), key i),
          fun ((O, r, key, f), k) => (O, key i, r, Function.update key i k, f), fun _ => by simp, fun _ => by simp⟩]
      congr 1
      funext ⟨O, k, r, key, f⟩
      simp only [run, Equiv.coe_fn_mk]
      congr! 4 with p
      by_cases hp : p.1 = i <;> simp [hp, hi]
    · unfold game
      rw [← Pr_marginal (B := Oracle Y × R × (ι → Key) × (ι → In → V)) (C := In → V)
        (A := Oracle Y × (In → V) × R × (ι → Key) × (ι → In → V))
        ⟨fun (O, g, r, key, f) => ((O, r, key, Function.update f i g), f i),
          fun ((O, r, key, f), g) => (O, f i, r, key, Function.update f i g), fun _ => by simp, fun _ => by simp⟩]
      congr 1
      funext ⟨O, g, r, key, f⟩
      simp only [run, Equiv.coe_fn_mk]
      congr! 4 with p
      by_cases hp : p.1 = i <;> simp [hp]
  have all (J : Finset ι) : |game ∅ - game J| ≤ #J * ε := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      rw [card_insert_of_notMem hi]
      push_cast
      linarith [abs_sub_le (game ∅) (game J) (game (insert i J)), hop J i hi]
  refine le_trans (le_of_eq ?_) (all univ)
  congr 2
  · rw [← Pr_marginal (C := ι → In → V) (A := Oracle Y × R × (ι → Key) × (ι → In → V))
      ⟨fun (O, r, key, f) => ((O, key, r), f), fun ((O, key, r), f) => (O, r, key, f), fun _ => rfl, fun _ => rfl⟩]
    simp [game]
  · rw [← Pr_marginal (C := ι → Key) (A := Oracle Y × R × (ι → Key) × (ι → In → V))
      ⟨fun (O, r, key, f) => ((O, f, r), key), fun ((O, f, r), key) => (O, r, key, f), fun _ => rfl, fun _ => rfl⟩]
    simp [game]

end OneRound
