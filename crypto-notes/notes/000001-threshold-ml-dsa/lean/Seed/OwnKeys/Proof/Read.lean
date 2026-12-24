import Seed.OwnKeys.Statement.Scheme
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.OwnKeys
open Classical Finset
variable {N : ℕ} {F V W L Lb Sd EK DK C : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W]
  (x : Fin N → F) (k : Kem Sd W EK DK C W) (H : Hashes N V W L Lb Sd C) (tb : Table N W EK) (l : Lb)

theorem card_lowest (t : ℕ) (A : Finset (Fin N)) (h : t ≤ #A) : #(lowest t A) = t := by
  have hb : ∀ j ∈ A, #{i ∈ A | i < j} < #A := fun j hj =>
    card_lt_card ⟨filter_subset _ _, fun hs => lt_irrefl j (mem_filter.1 (hs hj)).2⟩
  have hmono : ∀ i ∈ A, ∀ j ∈ A, i < j → #{a ∈ A | a < i} < #{a ∈ A | a < j} := fun i hi j _ hij =>
    card_lt_card ⟨fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hij⟩,
      fun hs => lt_irrefl i (mem_filter.1 (hs (mem_filter.2 ⟨hi, hij⟩))).2⟩
  have hinj : Set.InjOn (fun j => #{i ∈ A | i < j}) A := fun i hi j hj he => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (hmono i hi j hj h).ne
    · exact h
    · exact absurd he.symm (hmono j hj i hi h).ne
  have him : A.image (fun j => #{i ∈ A | i < j}) = range #A :=
    eq_of_subset_of_card_le (fun n hn => by
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hn; exact mem_range.2 (hb j hj))
      (by rw [card_image_of_injOn hinj, card_range])
  have : (lowest t A).image (fun j => #{i ∈ A | i < j}) = range t := by
    ext n
    simp only [mem_image, lowest, mem_filter, mem_range]
    constructor
    · rintro ⟨j, ⟨_, h2⟩, rfl⟩; exact h2
    · intro hn
      have : n ∈ A.image (fun j => #{i ∈ A | i < j}) := by rw [him]; exact mem_range.2 (hn.trans_le h)
      obtain ⟨j, hj, rfl⟩ := mem_image.1 this
      exact ⟨j, ⟨hj, hn⟩, rfl⟩
  have h2 := card_image_of_injOn (s := lowest t A) (hinj.mono fun j hj => (mem_filter.1 hj).1)
  rw [← h2, this, card_range]

theorem weights_pow (hx : Function.Injective x) (J : Finset (Fin N)) (n : ℕ) (hn : n < #J) :
    ∑ j ∈ J, (∏ i ∈ J.erase j, x i / (x i - x j)) * x j ^ n = 0 ^ n := by
  have h := Lagrange.eq_interpolate (s := J) (v := x) (f := (Polynomial.X : Polynomial F) ^ n) hx.injOn
    (by rw [Polynomial.degree_X_pow]; exact_mod_cast hn)
  have h0 := congrArg (Polynomial.eval 0) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h0
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at h0
  rw [h0]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm, Lagrange.basis, Polynomial.eval_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
  rw [← neg_sub (x i) (x j), inv_neg]; ring

theorem atZero_poly (hx : Function.Injective x) (J : Finset (Fin N)) (t : ℕ) (ht : 0 < t) (hJ : #J = t) (σ : V)
    (a : Fin N → V) (y : Fin N → V) (hy : ∀ j ∈ J, y j = poly t σ a (x j)) : atZero x J y = σ := by
  unfold atZero
  rw [sum_congr rfl fun j hj => by rw [hy j hj, poly, smul_add, smul_sum]]
  rw [sum_add_distrib, ← sum_smul, sum_comm]
  have h1 := weights_pow x hx J 0 (by omega)
  simp only [pow_zero, mul_one] at h1
  rw [h1, one_smul, add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  simp only [smul_smul]
  rw [← sum_smul, weights_pow x hx J _ (by have := (mem_filter.1 hi).2; omega)]
  simp

/-- On an honestly sealed message, a slot is good under the sender's key, with the true share. -/
theorem share_true (σ : V) (M : W) (j : Fin N) (e : EK × W) (he : tb.entry j = some e) :
    shareFrom H l (sealWith x k H tb l σ M) j (k.encaps e.1 ((H.expand σ).2 j)).2 =
      some (poly tb.t σ (H.expand σ).1 (x j)) := by
  simp [shareFrom, sealWith, he]

theorem entry_of_key {b : Sealed N V W L C} {g : Fin N → Option W} {j : Fin N} {κ : W}
    (h : keyFrom k H tb b g j = some κ) : ∃ e, tb.entry j = some e := by
  unfold keyFrom at h
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.1 h
  split_ifs at h with hp
  exact ⟨_, hp⟩

/-- If each good slot of an honestly sealed message holds the true share, a reader accepts, or has too few. -/
theorem read_sealed (hf : Fit x tb) (σ : V) (M : W) (g : Fin N → Option W) (d : Bool)
    (hg : ∀ j y, (keyFrom k H tb (sealWith x k H tb l σ M) g j).bind (shareFrom H l (sealWith x k H tb l σ M) j) = some y →
      y = poly tb.t σ (H.expand σ).1 (x j))
    (ht : tb.t ≤ #(univ.filter fun j => ((keyFrom k H tb (sealWith x k H tb l σ M) g j).bind
      (shareFrom H l (sealWith x k H tb l σ M) j)).isSome)) :
    read x k H tb l (sealWith x k H tb l σ M) g d = .accept M := by
  unfold read judge
  have h1 : ¬ ∃ j, ((sealWith x k H tb l σ M).1 j).isSome ≠ (tb.entry j).isSome := by simp [sealWith]
  simp only [h1, if_false, ht, if_true]
  rw [atZero_poly x hf.1 _ tb.t hf.2.2 (card_lowest _ _ ht) σ (H.expand σ).1 _ fun j hj => by
    have := (mem_filter.1 (mem_filter.1 hj).1).2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 this
    rw [hy, Option.getD_some]; exact hg j y hy]
  have : (sealWith x k H tb l σ M).2.1 - (H.mask (l, σ)).1 = M := by simp [sealWith]
  rw [this]; simp

theorem sealed_of_accept {b : Sealed N V W L C} {g : Fin N → Option W} {d : Bool} {M : W}
    (h : read x k H tb l b g d = .accept M) : ∃ σ, sealWith x k H tb l σ M = b := by
  unfold read judge at h
  simp only at h
  split_ifs at h with h1 h2 h3
  injection h with h
  exact ⟨_, h ▸ h3⟩

theorem good_of_accept {b : Sealed N V W L C} {g : Fin N → Option W} {d : Bool} {M : W}
    (h : read x k H tb l b g d = .accept M) :
    tb.t ≤ #(univ.filter fun j => ((keyFrom k H tb b g j).bind (shareFrom H l b j)).isSome) := by
  unfold read judge at h
  simp only at h
  split_ifs at h with h1 h2 h3
  exact h2
theorem good_sub (b : Sealed N V W L C) (g : Fin N → Option W) :
    (univ.filter fun j => ((keyFrom k H tb b g j).bind (shareFrom H l b j)).isSome) ⊆
      univ.filter fun j => (tb.entry j).isSome :=
  fun j hj => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (mem_filter.1 hj).2
    obtain ⟨κ, hκ, _⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨e, he⟩ := entry_of_key k H tb hκ
    simp [he]

/-- With no miss, each kept slot of an honestly sealed message is good and true. -/
theorem true_of_no_miss (σ : V) (M : W) (g : Fin N → Option W) (j : Fin N) (κ : W)
    (hκ : keyFrom k H tb (sealWith x k H tb l σ M) g j = some κ)
    (hm : ∀ κ', ¬ Misses x k H tb l (sealWith x k H tb l σ M) g j κ κ') :
    shareFrom H l (sealWith x k H tb l σ M) j κ = some (poly tb.t σ (H.expand σ).1 (x j)) := by
  obtain ⟨e, he⟩ := entry_of_key k H tb hκ
  by_cases h : κ = (k.encaps e.1 ((H.expand σ).2 j)).2
  · rw [h]; exact share_true x k H tb l σ M j e he
  · exact absurd ⟨σ, M, e, rfl, he, rfl, hκ, h⟩ (hm _)

theorem key_of_passes {b : Sealed N V W L C} {g : Fin N → Option W} {j : Fin N}
    (hb : (b.1 j).isSome = (tb.entry j).isSome) (h : ∃ r ∈ g j, Passes k H tb j r) : (keyFrom k H tb b g j).isSome := by
  obtain ⟨r, hr, hp⟩ := h
  have : (b.1 j).isSome := by rw [hb, hp]; rfl
  simp [keyFrom, Option.mem_def.1 hr, hp, this]

/-- A reader of an honestly sealed message with no miss accepts or waits. -/
theorem accept_or_wait (hf : Fit x tb) (hs : tb.t ≤ #{j | (tb.entry j).isSome}) (σ : V) (M : W) (g : Fin N → Option W) (d : Bool)
    (hm : ∀ j κ κ', ¬ Misses x k H tb l (sealWith x k H tb l σ M) g j κ κ') :
    read x k H tb l (sealWith x k H tb l σ M) g d = .accept M ∨ read x k H tb l (sealWith x k H tb l σ M) g d = .wait := by
  by_cases ht : tb.t ≤ #(univ.filter fun j => ((keyFrom k H tb (sealWith x k H tb l σ M) g j).bind
      (shareFrom H l (sealWith x k H tb l σ M) j)).isSome)
  · refine .inl (read_sealed x k H tb l hf σ M g d (fun j y hy => ?_) ht)
    obtain ⟨κ, hκ, hy⟩ := Option.bind_eq_some_iff.1 hy
    rw [true_of_no_miss x k H tb l σ M g j κ hκ (hm j κ)] at hy
    exact (Option.some.inj hy).symm
  · right
    unfold read judge
    have h1 : ¬ ∃ j, ((sealWith x k H tb l σ M).1 j).isSome ≠ (tb.entry j).isSome := by simp [sealWith]
    have h2 : ¬ ∃ j, (keyFrom k H tb (sealWith x k H tb l σ M) g j).isSome ∧
        (keyFrom k H tb (sealWith x k H tb l σ M) g j).bind (shareFrom H l (sealWith x k H tb l σ M) j) = none := by
      rintro ⟨j, h, h'⟩
      obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 h
      rw [hκ, Option.bind_some, true_of_no_miss x k H tb l σ M g j κ hκ (hm j κ)] at h'
      cases h'
    have h3 : (univ.filter fun j => (keyFrom k H tb (sealWith x k H tb l σ M) g j).isSome ∧
        (keyFrom k H tb (sealWith x k H tb l σ M) g j).bind (shareFrom H l (sealWith x k H tb l σ M) j) = none) = ∅ :=
      filter_false_of_mem fun j _ h => h2 ⟨j, h⟩
    simp only [h1, if_false, ht, h3, card_empty, zero_add, Finset.not_nonempty_empty, and_false, or_false, not_lt.2 hs]

theorem opens : Opens x k H tb l := by
  intro hf σ M g d ht
  by_cases hm : ∃ j κ κ', Misses x k H tb l (sealWith x k H tb l σ M) g j κ κ'
  · exact .inr hm
  push Not at hm
  refine .inl (read_sealed x k H tb l hf σ M g d (fun j y hy => ?_) (ht.trans (card_le_card fun j hj => ?_)))
  · obtain ⟨κ, hκ, hy⟩ := Option.bind_eq_some_iff.1 hy
    rw [true_of_no_miss x k H tb l σ M g j κ hκ (hm j κ)] at hy
    exact (Option.some.inj hy).symm
  · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1
      (key_of_passes k H tb (b := sealWith x k H tb l σ M) (by simp [sealWith]) (mem_filter.1 hj).2)
    simp [hκ, true_of_no_miss x k H tb l σ M g j κ hκ (hm j κ)]

theorem agree_of {P : Prop} {v v' : Verdict W} (h : v ≠ .wait) (h' : v' ≠ .wait)
    (a : ∀ M, v = .accept M → v' = .accept M ∨ v' = .wait ∨ P) (a' : ∀ M, v' = .accept M → v = .accept M ∨ v = .wait ∨ P) :
    v = v' ∨ P := by
  cases v with
  | accept M => rcases a M rfl with e | e | e; exacts [.inl e.symm, absurd e h', .inr e]
  | wait => exact absurd rfl h
  | refuse => cases v' with
    | accept M => rcases a' M rfl with e | e | e; exacts [.inl e, absurd e h, .inr e]
    | wait => exact absurd rfl h'
    | refuse => exact .inl rfl

theorem decides : Decides x k H tb l := by
  intro hf b g
  refine ⟨fun ht => ?_, fun g' d d' h h' => agree_of h h' (fun M hM => ?_) fun M hM => ?_⟩
  · unfold read judge
    simp only
    split_ifs with h1 h2 h3 h4 <;> try simp
    push Not at h1
    refine h2 (ht.trans (card_le_card fun j hj => ?_))
    have hk := key_of_passes k H tb (h1 j) (mem_filter.1 hj).2
    exact mem_filter.2 ⟨mem_univ _, Option.isSome_iff_ne_none.2 fun e => h4 (.inr ⟨trivial, j, mem_filter.2 ⟨mem_univ _, hk, e⟩⟩)⟩
  · obtain ⟨σ, rfl⟩ := sealed_of_accept x k H tb l hM
    by_cases hm : ∃ j κ κ', Misses x k H tb l (sealWith x k H tb l σ M) g' j κ κ'
    · obtain ⟨j, κ, κ', hm⟩ := hm; exact .inr (.inr ⟨j, κ, κ', .inr hm⟩)
    · push Not at hm; exact (accept_or_wait x k H tb l hf ((good_of_accept x k H tb l hM).trans (card_le_card (good_sub k H tb l _ _))) σ M g' d' hm).imp_right .inl
  · obtain ⟨σ, rfl⟩ := sealed_of_accept x k H tb l hM
    by_cases hm : ∃ j κ κ', Misses x k H tb l (sealWith x k H tb l σ M) g j κ κ'
    · obtain ⟨j, κ, κ', hm⟩ := hm; exact .inr (.inr ⟨j, κ, κ', .inl hm⟩)
    · push Not at hm; exact (accept_or_wait x k H tb l hf ((good_of_accept x k H tb l hM).trans (card_le_card (good_sub k H tb l _ _))) σ M g d hm).imp_right .inl

theorem passes_of_key {b : Sealed N V W L C} {g : Fin N → Option W} {j : Fin N} (h : (keyFrom k H tb b g j).isSome) :
    ∃ r ∈ g j, Passes k H tb j r := by
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.1 hκ
  split_ifs at h with hp
  exact ⟨r, hr, hp⟩

/-- A plain reader of an honestly sealed message accepts or waits, unless a tag collides. -/
theorem plain_sealed (hf : Fit x tb) (σ : V) (M : W) (g g' : Fin N → Option W)
    (hM : read x k H tb l (sealWith x k H tb l σ M) g' false = .accept M) :
    read x k H tb l (sealWith x k H tb l σ M) g false = .accept M ∨ read x k H tb l (sealWith x k H tb l σ M) g false = .wait ∨
      TagMet x k H tb l (sealWith x k H tb l σ M) g ∨ DigestMet H g g' := by
  by_cases hT : TagMet x k H tb l (sealWith x k H tb l σ M) g
  · exact .inr (.inr (.inl hT))
  by_cases hD : DigestMet H g g'
  · exact .inr (.inr (.inr hD))
  by_cases ht : tb.t ≤ #(univ.filter fun j => ((keyFrom k H tb (sealWith x k H tb l σ M) g j).bind
      (shareFrom H l (sealWith x k H tb l σ M) j)).isSome)
  · refine .inl (read_sealed x k H tb l hf σ M g _ (fun j y hy => ?_) ht)
    obtain ⟨κ, hκ, hy⟩ := Option.bind_eq_some_iff.1 hy
    obtain ⟨e, he⟩ := entry_of_key k H tb hκ
    by_cases h : κ = (k.encaps e.1 ((H.expand σ).2 j)).2
    · rw [h, share_true x k H tb l σ M j e he] at hy; exact (Option.some.inj hy).symm
    · refine absurd ⟨j, κ, _, _, ⟨σ, M, e, rfl, he, rfl, hκ, h⟩, by simp only [sealWith, he, Option.map_some]; rfl, ?_⟩ hT
      simp only [shareFrom, sealWith, he, Option.map_some, Option.bind_some] at hy ⊢
      by_contra h2
      exact Option.some_ne_none _ (hy.symm.trans (if_neg h2))
  · right; left
    unfold read judge
    have h1 : ¬ ∃ j, ((sealWith x k H tb l σ M).1 j).isSome ≠ (tb.entry j).isSome := by simp [sealWith]
    have hd : Disjoint (univ.filter fun j => (keyFrom k H tb (sealWith x k H tb l σ M) g j).isSome ∧
        (keyFrom k H tb (sealWith x k H tb l σ M) g j).bind (shareFrom H l (sealWith x k H tb l σ M) j) = none)
        (univ.filter fun j => ((keyFrom k H tb (sealWith x k H tb l σ M) g' j).bind
          (shareFrom H l (sealWith x k H tb l σ M) j)).isSome) := by
      refine disjoint_left.2 fun j h h' => hD ?_
      obtain ⟨h2, h3⟩ := (mem_filter.1 h).2
      have h4 := (mem_filter.1 h').2
      obtain ⟨r, hr, hp⟩ := passes_of_key k H tb h2
      obtain ⟨r', hr', hp'⟩ := passes_of_key k H tb (Option.isSome_of_isSome_bind h4)
      refine ⟨j, r, hr, r', hr', fun e => ?_, (Prod.mk.inj (Option.some.inj (hp.symm.trans hp'))).2⟩
      have : keyFrom k H tb (sealWith x k H tb l σ M) g j = keyFrom k H tb (sealWith x k H tb l σ M) g' j := by
        simp only [keyFrom, Option.mem_def.1 hr, Option.mem_def.1 hr', e]
      rw [← this, h3] at h4
      cases h4
    have hf' : (univ.filter fun j => (keyFrom k H tb (sealWith x k H tb l σ M) g j).isSome ∧
        (keyFrom k H tb (sealWith x k H tb l σ M) g j).bind (shareFrom H l (sealWith x k H tb l σ M) j) = none) ⊆
        univ.filter fun j => (tb.entry j).isSome := fun j hj => by
      obtain ⟨r, _, hp⟩ := passes_of_key k H tb (mem_filter.1 hj).2.1
      exact mem_filter.2 ⟨mem_univ _, by rw [hp]; rfl⟩
    have hc := card_le_card (union_subset hf' (good_sub k H tb l (sealWith x k H tb l σ M) g'))
    rw [card_union_of_disjoint hd] at hc
    have hg := good_of_accept x k H tb l hM
    simp only [h1, if_false, ht, Bool.false_eq_true, false_and, or_false]
    rw [if_neg (by omega)]

theorem oneVerdict : OneVerdict x k H tb l := by
  intro hf b g g' h h'
  refine agree_of h h' (fun M hM => ?_) fun M hM => ?_
  · obtain ⟨σ, rfl⟩ := sealed_of_accept x k H tb l hM
    refine (plain_sealed x k H tb l hf σ M g' g hM).imp_right (.imp_right fun h => .inr (h.imp_right ?_))
    exact fun ⟨j, r, hr, r', hr', e, h⟩ => ⟨j, r', hr', r, hr, e.symm, h.symm⟩
  · obtain ⟨σ, rfl⟩ := sealed_of_accept x k H tb l hM
    exact (plain_sealed x k H tb l hf σ M g g' hM).imp_right (.imp_right fun h => h.imp_right .inr)

theorem missFails : MissFails x k H tb l := by
  rintro b g j κ κ' ⟨σ, M, e, rfl, he, rfl, hκ, hne⟩
  obtain ⟨r, _, h⟩ := Option.bind_eq_some_iff.1 hκ
  split_ifs at h with hp
  obtain rfl : e = _ := Option.some.inj (he.symm.trans hp)
  refine ⟨r, σ, _, he, rfl, ?_⟩
  simp only [sealWith, he, Option.map_some, Option.some.injEq] at h
  exact fun e => hne (h.symm.trans e)
end Seed.OwnKeys
