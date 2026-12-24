import LowerBounds.Signer.Statement.Spoiled
/-! # Proof of the bound on spoiled batches

Answers of `2f + 1` parties with one changed point are the true points of another polynomial of degree `2f`, whose value
at zero differs. The opened batches hold false answers of the parties that have cheated alone, so no other is named. -/
noncomputable section
namespace LowerBounds.Signer.Spoiled.Proof
open Classical Finset Function Polynomial

variable {P J F : Type} [Field F] {D : Design P J F}

theorem place_injOn (D : Design P J F) (R : Finset P) : Set.InjOn (fun p => (D.place p : F)) R :=
  fun _ _ _ _ e => D.place.injective (Units.ext e)

/-- The polynomial that is 1 at the place of `c` and 0 at the other places of `R` is not zero at zero. -/
theorem basis_zero_ne (D : Design P J F) (R : Finset P) (c : P) :
    (Lagrange.basis R (fun p => (D.place p : F)) c).eval 0 ≠ 0 := by
  rw [Lagrange.basis, eval_prod]
  refine prod_ne_zero_iff.2 fun p hp => ?_
  have hne : (D.place c : F) - D.place p ≠ 0 := sub_ne_zero.2 fun e =>
    (mem_erase.1 hp).1 (D.place.injective (Units.ext e)).symm
  simp [Lagrange.basisDivisor, hne]

/-- No redundancy: `d + 1` points, one of them changed, are the true points of other polynomials of degree `d`, with other
values. -/
theorem other_fit (D : Design P J F) {d : ℕ} {R : Finset P} (hR : #R = d + 1) {Q : J → F[X]}
    (hQ : ∀ i, (Q i).natDegree ≤ d) {c : P} (hc : c ∈ R) (j : J) {ch : P → J → F}
    (hch : ∀ p i, ch p i = if c = p ∧ i = j then 1 else 0) : ∃ Q' : J → F[X], (∀ i, (Q' i).natDegree ≤ d) ∧
      (∀ p ∈ R, (D.points Q + ch) p = D.points Q' p) ∧ values Q ≠ values Q' := by
  set L := Lagrange.basis R (fun p => (D.place p : F)) c with hL
  refine ⟨fun i => Q i + if i = j then L else 0, fun i => ?_, fun p hp => funext fun i => ?_, fun e => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le (hQ i) ?_)
    split_ifs
    · rw [hL, Lagrange.natDegree_basis (place_injOn D R) hc, hR]; omega
    · simp
  · simp only [Pi.add_apply, Design.points, eval_add, hch]
    congr 1
    by_cases hi : i = j
    · by_cases hcp : c = p
      · subst hcp
        simp only [hi, and_self, if_true, hL]
        exact (Lagrange.eval_basis_self (place_injOn D R) hc).symm
      · simp only [hi, hcp, false_and, if_false, if_true, hL]
        exact (Lagrange.eval_basis_of_ne (v := fun p => (D.place p : F)) hcp hp).symm
    · simp [hi]
  · have := congrFun e j
    simp only [values, if_true, eval_add, left_eq_add] at this
    exact basis_zero_ne D R c this

omit [Field F] in
theorem come_congr {R : Finset P} {a a' : P → J → F} (h : ∀ p ∈ R, a p = a' p) : come R a = come R a' := by
  funext p i
  by_cases hp : p ∈ R <;> simp [come, hp, h]

theorem one_change {d : ℕ} (hD : D.OpensAt d (d + 1)) {E : List (Opened P J F)} {R : Finset P} (hR : #R = d + 1)
    (hE : Disjoint R (D.names E)) {Q : J → F[X]} (hQ : ∀ i, (Q i).natDegree ≤ d) {c : P} (hc : c ∈ R) (j : J)
    {ch : P → J → F} (hch : ∀ p i, ch p i = if c = p ∧ i = j then 1 else 0) :
    D.opens E (come R (D.points Q + ch)) ≠ some (values Q) := fun ho => by
  obtain ⟨Q', h1, h2, h3⟩ := other_fit D hR hQ hc j hch
  exact h3 (hD E R Q' hR hE h1 _ (come_congr h2 ▸ ho))

theorem late : Late := by
  intro P J F _ D d R repair hR sound c hc j Q hQ
  obtain ⟨p, hp, hpc⟩ := exists_mem_ne (by omega : 1 < #R) c
  obtain ⟨Q', h1, h2, h3⟩ := other_fit D (R := R.erase p) (by rw [card_erase_of_mem hp]; omega) hQ
    (mem_erase.2 ⟨hpc.symm, hc⟩) j fun _ _ => rfl
  refine Option.eq_none_iff_forall_ne_some.2 fun v hv => h3 ?_
  set a : P → J → F := D.points Q + fun p i => if c = p ∧ i = j then 1 else 0 with ha
  refine (sound c Q a hQ (fun q hq => funext fun i => by simp [ha, hq.symm]) v hv).symm.trans
    (sound p Q' (update (D.points Q') p (a p)) h1 (fun q hq => update_of_ne hq ..) v (hv ▸ congrArg _ (come_congr ?_)))
  intro q hq
  by_cases e : q = p
  · simp [e]
  · rw [update_of_ne e, h2 q (mem_erase.2 ⟨e, hq⟩)]

theorem mem_evidence {A : Strategy P J F} {W : ℕ → List (J → F[X])} {k : ℕ} {o : Opened P J F} :
    o ∈ evidence D A W k ↔ ∃ n < k, ∃ Q ∈ W n, Spoils D A (evidence D A W n) n Q ∧ batch D A n Q = o := by
  induction k with
  | zero => simp [evidence]
  | succ k ih =>
    simp only [evidence, List.mem_append, ih, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨n, hn, h⟩ | ⟨Q, ⟨h1, h2⟩, h3⟩)
      · exact ⟨n, by omega, h⟩
      · exact ⟨k, by omega, Q, h1, h2, h3⟩
    · rintro ⟨n, hn, Q, h1, h2, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact .inl ⟨n, hn, Q, h1, h2, h3⟩
      · exact .inr ⟨Q, ⟨h1, h2⟩, h3⟩

theorem spent_succ {α : Type} (W : ℕ → List α) (k : ℕ) : spent W (k + 1) = spent W k + if W k ≠ [] then 1 else 0 := by
  unfold spent
  rw [range_add_one, filter_insert]
  split_ifs
  · exact card_insert_of_notMem (by simp)
  · rfl

theorem spent_mono {α : Type} (W : ℕ → List α) : Monotone (spent W) :=
  monotone_nat_of_le_succ fun k => by rw [spent_succ]; omega

theorem spent_lt {α : Type} {W : ℕ → List α} {n k : ℕ} (h : n < k) (hn : W n ≠ []) : spent W n < spent W k :=
  lt_of_lt_of_le (by rw [spent_succ, if_pos hn]; omega) (spent_mono W (Nat.succ_le_of_lt h))

theorem exists_spent {α : Type} {W : ℕ → List α} {i k : ℕ} (h : i < spent W k) : ∃ n < k, W n ≠ [] ∧ spent W n = i := by
  induction k with
  | zero => simp [spent] at h
  | succ k ih =>
    by_cases hi : i < spent W k
    · obtain ⟨n, h1, h2⟩ := ih hi
      exact ⟨n, by omega, h2⟩
    · rw [spent_succ] at h
      split_ifs at h with hk
      · exact ⟨k, by omega, hk, by omega⟩
      · omega

variable [Fintype P] {f : ℕ} {c : Fin f → P} {h : P} {j : J} {u : ℕ → ℕ}

theorem card_first (hi : Injective c) (hh : h ∉ univ.image c) (k : ℕ) :
    #((attack c h j u : Strategy P J F).first k) = Fintype.card P - f := by
  have hne : ∀ i, c i ≠ h := fun i e => hh (mem_image.2 ⟨i, mem_univ _, e⟩)
  have : Injective fun i : Fin f => if i.val = u k then h else c i := fun a b e => by
    simp only at e
    split_ifs at e with h1 h2 h2
    · exact Fin.ext (h1.trans h2.symm)
    · exact absurd e.symm (hne b)
    · exact absurd e (hne a)
    · exact hi e
  simp [attack, card_compl, card_image_of_injective _ this]

theorem mem_first (hi : Injective c) (hh : h ∉ univ.image c) (n : Fin f) (k : ℕ) :
    c n ∈ (attack c h j u : Strategy P J F).first k ↔ n.val = u k := by
  simp only [attack, mem_compl, mem_image, mem_univ, true_and, not_exists]
  constructor
  · exact fun hn => by_contra fun hk => hn n (if_neg hk)
  · intro hk i e
    split_ifs at e with hik
    · exact hh (mem_image.2 ⟨n, mem_univ _, e.symm⟩)
    · exact hik (hi e ▸ hk)

omit [Fintype P] in
theorem mem_cheated {k : ℕ} {p : P} : p ∈ cheated c k ↔ ∃ n : Fin f, n.val < k ∧ c n = p := by simp [cheated]

theorem change_eq {k : ℕ} {n : Fin f} (hn : n.val = u k) (p : P) (i : J) :
    (attack c h j u : Strategy P J F).change k p i = if c n = p ∧ i = j then 1 else 0 := by
  simp only [attack]
  congr 2
  exact propext ⟨fun ⟨m, e, hm⟩ => by rwa [← Fin.ext (e.trans hn.symm)], fun e => ⟨n, hn, e⟩⟩

theorem names_sub (hN : D.NamesNoHonest f) (W : ℕ → List (J → F[X])) (k : ℕ) :
    D.names (evidence D (attack c h j (spent W)) W k) ⊆ cheated c (spent W k) := by
  refine hN _ _ (card_image_le.trans ((card_filter_le _ _).trans (by simp))) fun o ho p hp i v hv => ?_
  obtain ⟨n, hn, Q, hQ, -, rfl⟩ := mem_evidence.1 ho
  have : (attack c h j (spent W) : Strategy P J F).change n p i = 0 :=
    if_neg fun ⟨⟨m, e, hm⟩, _⟩ => hp (mem_cheated.2 ⟨m, e ▸ spent_lt hn (List.ne_nil_of_mem hQ), hm⟩)
  simp only [batch, come, Pi.add_apply, this, add_zero] at hv ⊢
  split_ifs at hv
  exact (Option.some.inj hv).symm

theorem apart (hi : Injective c) (hh : h ∉ univ.image c) (k : ℕ) :
    Disjoint ((attack c h j u : Strategy P J F).first k) (cheated c (u k)) :=
  disjoint_left.2 fun p hp hp' => by
    obtain ⟨n, hn, rfl⟩ := mem_cheated.1 hp'
    exact hn.ne ((mem_first hi hh n k).1 hp)

theorem spoiled : Claim := by
  intro P J F _ _ D f c h j W hP hi hh hD hN hW A
  have hn : Fintype.card P - f = 2 * f + 1 := by omega
  have ign : Ignores D A W := fun k => (apart hi hh k).mono_right (names_sub hN W k)
  have all : ∀ k, spent W k < f → ∀ Q ∈ W k, Spoils D A (evidence D A W k) k Q := fun k hk Q hQ =>
    one_change (hn ▸ hD) (hn ▸ card_first hi hh k) (ign k) (hW k Q hQ)
      ((mem_first hi hh ⟨_, hk⟩ k).2 rfl) j (change_eq (n := ⟨_, hk⟩) rfl)
  refine ⟨fun k => ⟨card_first hi hh k, fun p hp => ?_⟩, fun k p hp => ?_, ign, all, names_sub hN W,
    fun hC k => (names_sub hN W k).antisymm fun p hp => ?_⟩
  · funext i
    exact if_neg fun ⟨⟨m, _, hm⟩, _⟩ => hp (mem_image.2 ⟨m, mem_univ _, hm⟩)
  · simp only [A, attack, compl_compl, mem_image, mem_univ, true_and] at hp
    obtain ⟨i, rfl⟩ := hp
    split_ifs <;> simp
  · obtain ⟨n, hnk, rfl⟩ := mem_cheated.1 hp
    obtain ⟨m, hm, hne, e⟩ := exists_spent hnk
    obtain ⟨Q, hQ⟩ := List.exists_mem_of_ne_nil _ hne
    refine hC _ _ (mem_evidence.2 ⟨m, hm, Q, hQ, all m (e ▸ n.2) Q hQ, rfl⟩) (c n) j (D.points Q (c n) j + 1) ?_ ?_
    · simp [batch, come, A, (mem_first hi hh n m).2 e.symm, change_eq e.symm]
    · simp [batch]

end LowerBounds.Signer.Spoiled.Proof
