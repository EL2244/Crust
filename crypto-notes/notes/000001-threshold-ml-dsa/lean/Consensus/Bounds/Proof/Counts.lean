import Consensus.Bounds.Statement
/-! # Proofs of the two counts and of the bound on healing -/
noncomputable section
namespace Consensus.Bounds
open Classical Finset

theorem skipLinks_holds : SkipLinks := by
  intro k drawn used a b hk h0 hs hb
  by_contra hc
  push Not at hc
  have key : ∀ n, n < k → used n - a < (n + 1) * ((b - a) / k) := by
    intro n
    induction n with
    | zero => intro h; have := hc 0 h; simp only [Nat.cast_zero, zero_add, one_mul]; linarith
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := hc (n + 1) h
      have h3 := hs n h
      push_cast
      linarith
  have h := key (k - 1) (by omega)
  have hk' : ((k - 1 : ℕ) : ℝ) + 1 = k := by
    rw [Nat.cast_sub (by omega)]; simp
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [hk', mul_div_cancel₀ _ hk0] at h
  linarith

theorem card_quorum (N T : ℕ) : Fintype.card (Quorum N T) = N.choose T := by
  simp [Quorum]

/-- The quorums that hold a given set of a members. -/
theorem card_holding {N T a : ℕ} (B : Finset (Fin N)) (hB : #B = a) :
    #{s : Quorum N T | B ⊆ s.1} * N.choose a = N.choose T * T.choose a := by
  by_cases h : a ≤ T
  · have e : #{s : Quorum N T | B ⊆ s.1} = #((univ.powersetCard T).filter (B ⊆ ·)) := by
      refine card_bij (fun s _ => s.1) ?_ ?_ ?_
      · intro s hs
        simp only [mem_filter, mem_univ, true_and] at hs
        simp [mem_powersetCard, s.2, hs]
      · intro s _ t _ hst; exact Subtype.ext hst
      · intro s hs
        simp only [mem_filter, mem_powersetCard] at hs
        exact ⟨⟨s, hs.1.2⟩, by simp [hs.2], rfl⟩
    rw [e, card_filter_powersetCard_subset B univ T (subset_univ _) (hB ▸ h), hB, card_univ, Fintype.card_fin,
      Nat.choose_mul h, mul_comm]
  · have : ({s : Quorum N T | B ⊆ s.1} : Finset _) = ∅ := by
      refine filter_eq_empty_iff.2 fun s _ hs => h ?_
      have := card_le_card hs
      rwa [hB, s.2] at this
    rw [this, Nat.choose_eq_zero_of_lt (not_le.1 h)]; simp

/-- Sequences whose entries each lie in a set of size m that the earlier entries fix. -/
theorem card_adapted {Q : Type} [Fintype Q] (q0 : Q) (m : ℝ) : ∀ (u : ℕ) (good : Fin u → (Fin u → Q) → Finset Q),
    (∀ i S, (#(good i S) : ℝ) = m) → (∀ i S S', (∀ k < i, S k = S' k) → good i S = good i S') →
    (#{S : Fin u → Q | ∀ i, S i ∈ good i S} : ℝ) = m ^ u
  | 0, _, _, _ => by simp
  | u + 1, good, hm, ha => by
    have same : ∀ i (S : Fin u → Q) q, good i (Fin.snoc S q) = good i (Fin.snoc S q0) := fun i S q =>
      ha i _ _ fun k hk => by
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans_le (Fin.le_last i)).ne
        simp
    have ih := card_adapted q0 m u (fun i S => good i.castSucc (Fin.snoc S q0)) (fun _ _ => hm _ _)
      fun i S S' h => ha _ _ _ fun k hk => by
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 (hk.trans_le (Fin.le_last _)).ne
        simpa using h k (by simpa using hk)
    have e : #{S : Fin (u + 1) → Q | ∀ i, S i ∈ good i S} =
        #(({S : Fin u → Q | ∀ i, S i ∈ good i.castSucc (Fin.snoc S q0)} : Finset _).sigma
          fun S => good (Fin.last u) (Fin.snoc S q0)) := by
      symm
      refine card_bij (fun x _ => Fin.snoc x.1 x.2) ?_ ?_ ?_
      · intro x hx
        simp only [mem_sigma, mem_filter, mem_univ, true_and] at hx ⊢
        intro i
        rw [same]
        refine Fin.lastCases ?_ (fun k => ?_) i
        · simpa using hx.2
        · simpa using hx.1 k
      · rintro ⟨S, q⟩ _ ⟨S', q'⟩ _ h
        obtain ⟨rfl, rfl⟩ := Fin.snoc_injective2 h
        rfl
      · intro S hS
        simp only [mem_filter, mem_univ, true_and] at hS
        refine ⟨⟨Fin.init S, S (Fin.last u)⟩, ?_, Fin.snoc_init_self S⟩
        simp only [mem_sigma, mem_filter, mem_univ, true_and]
        have := fun i => same i (Fin.init S) (S (Fin.last u))
        simp only [Fin.snoc_init_self] at this
        exact ⟨fun k => this _ ▸ hS k.castSucc, this _ ▸ hS _⟩
    rw [e, card_sigma]
    push_cast
    simp only [hm, sum_const, nsmul_eq_mul]
    rw [ih, pow_succ]

theorem blame_all (N T a u : ℕ) (Cert : Type) [Fintype Cert] (make : (Fin u → Quorum N T) → Cert)
    (blame : Fin u → (Fin u → Quorum N T) → Cert → Finset (Fin N)) (hT : T ≤ N) (hb : ∀ i S c, #(blame i S c) = a)
    (ha : ∀ i S S', (∀ k < i, S k = S' k) → blame i S = blame i S') :
    pr (fun S : Fin u → Quorum N T => ∀ i, blame i S (make S) ⊆ (S i).1) ≤
      Fintype.card Cert * ((T.choose a : ℝ) / N.choose a) ^ u := by
  have hQ : (0 : ℝ) < N.choose T := by exact_mod_cast Nat.choose_pos hT
  obtain ⟨q0⟩ : Nonempty (Quorum N T) := Fintype.card_pos_iff.1 (card_quorum N T ▸ Nat.choose_pos hT)
  have one : ∀ c, (#{S : Fin u → Quorum N T | ∀ i, blame i S c ⊆ (S i).1} : ℝ) =
      ((T.choose a : ℝ) / N.choose a) ^ u * (N.choose T : ℝ) ^ u := by
    intro c
    have each : ∀ (i : Fin u) S, (#{s : Quorum N T | blame i S c ⊆ s.1} : ℝ) =
        (T.choose a : ℝ) / N.choose a * N.choose T := by
      intro i S
      have ha : a ≤ N := by
        have := card_le_univ (blame i S c)
        rwa [hb, Fintype.card_fin] at this
      have hN : (N.choose a : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
      have := congrArg (Nat.cast : ℕ → ℝ) (card_holding (T := T) (blame i S c) (hb i S c))
      push_cast at this
      field_simp
      linarith
    rw [← mul_pow, ← card_adapted q0 _ u (fun i S => {s : Quorum N T | blame i S c ⊆ s.1}) each
      fun i S S' h => by rw [ha i S S' h]]
    simp
  have sub : ({S : Fin u → Quorum N T | ∀ i, blame i S (make S) ⊆ (S i).1} : Finset _) ⊆
      univ.biUnion fun c => ({S : Fin u → Quorum N T | ∀ i, blame i S c ⊆ (S i).1} : Finset _) := by
    intro S hS
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at hS ⊢
    exact ⟨make S, hS⟩
  have le := (card_le_card sub).trans card_biUnion_le
  have le' : (#{S : Fin u → Quorum N T | ∀ i, blame i S (make S) ⊆ (S i).1} : ℝ) ≤
      Fintype.card Cert * (((T.choose a : ℝ) / N.choose a) ^ u * (N.choose T : ℝ) ^ u) := by
    have := (Nat.cast_le (α := ℝ)).2 le
    push_cast at this
    simpa [one] using this
  unfold pr
  rw [div_le_iff₀ (by simp; positivity)]
  simp only [Fintype.card_pi, card_quorum, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow]
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) le'
  congr!

/-- The union bound. -/
theorem pr_all {α : Type} [Fintype α] (h : 0 < Fintype.card α) {u : ℕ} (E : Fin u → α → Prop) :
    1 - ∑ i, pr (fun x => ¬ E i x) ≤ pr fun x => ∀ i, E i x := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast h
  unfold pr
  rw [← sum_div, sub_le_iff_le_add, ← add_div, one_le_div hc]
  norm_cast
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  intro x _
  simp only [mem_union, mem_filter, mem_univ, true_and, mem_biUnion]
  by_cases hx : ∀ i, E i x
  · exact .inl hx
  · exact .inr (not_forall.1 hx)

theorem blameBits_holds : BlameBits := by
  intro N T a u Cert _ make blame ε hT hb ha he
  refine le_trans ?_ ((pr_all ?_ fun i S => blame i S (make S) ⊆ (S i).1).trans
    (blame_all N T a u Cert make blame hT hb ha))
  · have := sum_le_sum fun i (_ : i ∈ univ) => he i
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  · simp only [Fintype.card_pi, card_quorum, prod_const]
    exact pow_pos (Nat.choose_pos hT) _

theorem blameSizes_holds : BlameSizes := by
  unfold BlameSizes
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

theorem splitVote_holds : SplitVote := by
  intro F _ d y s y' s' A c c' i h1 h2 h3 h4 hA hc hx hi
  have deg : ∀ p q : Polynomial F, p.natDegree ≤ d → q.natDegree ≤ d → (p + Polynomial.C c * q).natDegree ≤ d :=
    fun p q hp hq => (Polynomial.natDegree_add_le _ _).trans (max_le hp ((Polynomial.natDegree_C_mul_le _ _).trans hq))
  have e : y + Polynomial.C c * s = y' + Polynomial.C c * s' := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq' _ _ A (fun x hx' => by simpa using hx x hx') ?_
    have := deg y s h1 h2
    have := deg y' s' h3 h4
    omega
  have ei := congrArg (Polynomial.eval i) e
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at ei
  have : (c - c') * (s.eval i - s'.eval i) = 0 := by linear_combination ei - hi
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc))

theorem table_mem {X Y : Type} (key : X → Y) (other : Y) (l : List X) (x : X) (hx : x ∈ l) :
    table (l.map fun c => (c, key c)) other x = key x := by
  unfold table
  induction l with
  | nil => simp at hx
  | cons c l ih =>
    by_cases h : c = x
    · simp [h]
    · have : x ∈ l := by simpa [Ne.symm h] using hx
      simpa [List.find?_cons, h] using ih this

theorem run_congr {X Y O : Type} (key key' : X → Y) : ∀ p : Calls X Y O, (∀ x ∈ p.made key, key x = key' x) →
    p.run key = p.run key'
  | .ret _, _ => rfl
  | .ask x k, h => by
    have hx : key x = key' x := h x (by simp [Calls.made])
    simp only [Calls.run, ← hx]
    exact run_congr key key' _ fun y hy => h y (by simp [Calls.made, hy])

theorem healing_holds : Healing := by
  intro H key ahead other
  unfold Handshake.passes Handshake.fresh pr
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sub_le_iff_le_add]
  norm_cast
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro ω hω
  simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
  by_cases h : ∃ c ∈ (H.reply (H.challenge ω)).made key, c ∉ ahead
  · exact .inr h
  · push Not at h
    left
    rwa [← run_congr key _ _ fun q hq => (table_mem key other ahead q (h q hq)).symm]

end Consensus.Bounds
