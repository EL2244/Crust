import ExactSeeds.SlotBatch.Statement.Table
import ExactSeeds.SlotBatch.Proof.ValuesPlain
import ExactSeeds.Proof.RoundsViewsOutput
/-! # The chance that a batch with drops by slot gives output

The kept lines of each stock have an exponential tail. A union bound over the stocks gives the chance of a short part. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Batch Lines Design SlotBatch.Proof.Batch
open Common hiding shown law
open ExactSeeds.Proof.Batch (few_nonces few_digits pick_ne_none)
open scoped BigOperators ENNReal

/-- The number of lines with a property, and the number of places of a list with a property. -/
def among {ι : Type} [Fintype ι] (p : ι → Prop) : ℕ := #{i | p i}
abbrev lined (n : ℕ) (p : Fin n → Prop) : ℕ := among p
def listed {J : Type} (l : List J) (p : J → Prop) : ℕ := (l.filter fun x => p x).length
theorem lined_eq (n : ℕ) (p : ℕ → Prop) {_ : DecidablePred p} : lined n (p ·) = #{l ∈ range n | p l} := by
  rw [lined, among, card_filter, card_filter, sum_range]
  congr!
theorem listed_eq {J : Type} (l : List J) (p : J → Prop) {_ : DecidablePred p} : listed l p = (l.filter fun x => p x).length := by
  rw [listed]
  congr!
/-- The lines of a stock are uniform among themselves. -/
theorem few_among {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] (keep : α → Prop) (p : ι → Prop) (m : ℕ) :
    (mean (unif (ι → α)) fun v => ind (among (fun i => p i ∧ keep (v i)) < m)) =
      mean (unif (Fin (among p) → α)) fun v => ind (among (fun i => keep (v i)) < m) := by
  let S : Finset ι := {i | p i}
  let e : (ι → α) ≃ (Fin #S → α) × ({i // i ∉ S} → α) := (Equiv.piEquivPiSubtypeProd (· ∈ S) fun _ => α).trans
    (Equiv.prodCongr (Equiv.arrowCongr S.equivFin (Equiv.refl α)) (Equiv.refl _))
  have c (v : ι → α) : among (fun i => p i ∧ keep (v i)) = among fun i => keep ((e v).1 i) := by
    unfold among
    refine card_bij (fun i hi => S.equivFin ⟨i, by simp only [S, mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1⟩)
      (fun i hi => ?_) (fun i _ j _ h => ?_) fun j hj => ?_
    · simp only [mem_filter, mem_univ, true_and] at hi
      simpa [e] using hi.2
    · exact congrArg Subtype.val (S.equivFin.injective h)
    · refine ⟨S.equivFin.symm j, ?_, by simp⟩
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨(mem_filter.1 (S.equivFin.symm j).2).2, by simpa [e] using hj⟩
  simp only [c]
  rw [mean_unif_congr e fun y => ind (among (fun i => keep (y.1 i)) < m), mean_unif_prod]
  simp only [mean_const]
  rfl
/-- The lines of all stocks of digits stand below six times their number. -/
theorem joint_lt {n : Use → ℕ} (x : (u : Use) × Fin (n u)) : joint.symm (x.1, x.2.val) < 6 * ∑ v, n v := by
  have a : x.2.val < ∑ v, n v := x.2.2.trans_le (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ x.1))
  have b (k : Fin 6) : x.2.val * 6 + k.val < 6 * ∑ v, n v := by omega
  exact b _
theorem among_joint {n : Use → ℕ} (p : Use × ℕ → Prop) : among (fun x : (u : Use) × Fin (n u) => p (x.1, x.2.val)) ≤
    lined (6 * ∑ v, n v) fun m => p (joint m) := by
  refine card_le_card_of_injOn (fun x => ⟨joint.symm (x.1, x.2.val), joint_lt x⟩) (fun x hx => ?_) fun x _ y _ e => ?_
  · simpa using hx
  · obtain ⟨u, i⟩ := x
    obtain ⟨u', i'⟩ := y
    obtain ⟨rfl, e⟩ := Prod.mk.inj (joint.symm.injective (Fin.mk.inj e))
    exact congrArg (Sigma.mk u) (Fin.ext e)
theorem among_sum {n : Use → ℕ} (p : Use → ℕ → Prop) {_ : ∀ u, DecidablePred (p u)} :
    among (fun x : (u : Use) × Fin (n u) => p x.1 x.2) = ∑ u, #{l ∈ range (n u) | p u l} := by
  rw [among, card_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun u _ => ?_
  rw [card_filter, sum_range]
  congr!
theorem among_mono {ι : Type} [Fintype ι] {p q : ι → Prop} (h : ∀ i, p i → q i) : among p ≤ among q :=
  card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, h i (mem_filter.1 hi).2⟩
/-- A place gets a line if its stock keeps as many lines as it has places. -/
theorem byStock_ne {J C : Type} {order : List J} {want : J → C} {stock : ℕ → C} {n : ℕ} {keep : ℕ → Prop} {j : J} (hj : j ∈ order)
    (h : listed order (want · = want j) ≤ lined n fun i => stock i = want j ∧ keep i) : byStock order want stock n keep j ≠ none := by
  rw [byStock, if_pos hj]
  refine @pick_ne_none _ _ _ (fun _ => propDecidable _)
    (((List.idxOf_lt_length_iff.2 (List.mem_filter.2 ⟨hj, by simp⟩)).trans_le h).trans_eq ?_)
  simp only [lined, among, and_comm]
  congr!

variable {N : ℕ} {D : Design N} {Λ : D.Pattern} {r : BatchReq N}
theorem gives_of_kept (drops : Λ.Drops) (names : ∀ p ∈ r.attempts, (p.1.1 = 0 → p.1.2 < r.kept) ∧ (p.2.1 = 0 → p.2.2 < r.fresh))
    {o : Opened} (hl : ∀ s, listed (coefficients r) (fun x => Λ.part r x.1 x.2.1 = s) ≤
      lined (D.lines r) fun i => Λ.line r .nonce i = s ∧ o.top i ≠ 0)
    (hd : ∀ s s', listed (seats r fun P => (D.lay P).slots) (fun x => Λ.part r x.1.1 x.2.1 = s ∧ Λ.test r x.1.1 x.2.1 x.2.2 = s') ≤
      among fun x : (u : Use) × Fin (D.digits r u) =>
        (Λ.line r (.digit x.1) x.2 = s ∧ Λ.digit r x.1 x.2 = s') ∧ o.digit x.1 x.2 ≠ none)
    (P : Part) (i : ℕ) (hi : i < made r P) : o.Gives D.batch 0 r P i := by
  have fills (P i) (hi : i < made r P) : o.Fills D.batch r P i := by
    refine ⟨hi, fun s j hj => ?_, fun hP t ht => ?_⟩
    · rw [digitAt, if_pos ⟨hi, hj⟩, show D.batch.seat = D.seat from rfl, drops.digits, Ne, Option.map_eq_none_iff]
      refine byStock_ne (by cases P <;> cases s <;> simpa [seats] using ⟨hi, hj⟩) ?_
      have := (hd (Λ.part r P i) (Λ.test r P i j)).trans ((among_mono fun x h => ⟨h.1, x.2.2, h.2⟩).trans
        (among_joint (n := D.digits r) fun x =>
          (Λ.line r (.digit x.1) x.2 = Λ.part r P i ∧ Λ.digit r x.1 x.2 = Λ.test r P i j) ∧ x.2 < D.digits r x.1 ∧ o.digit x.1 x.2 ≠ none))
      simpa only [Prod.mk.injEq] using this
    · rw [lineAt, if_pos ⟨hi, ht⟩, show D.batch.fill = D.fill from rfl, drops.nonces]
      refine byStock_ne ?_ (hl _)
      cases P
      · exact (hP rfl).elim
      all_goals simpa [coefficients, made, Part.width, Part.height] using ⟨hi, ht⟩
  refine ⟨fills P i hi, fun e => ?_⟩
  subst e
  have mem : r.attempts.getD i default ∈ r.attempts := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem _
  exact ⟨fun e => fills _ _ ((names _ mem).1 e), fun e => fills _ _ ((names _ mem).2 e)⟩

/-- The union bound over the stocks. -/
theorem stocked_of (drops : Λ.Drops) (names : ∀ p ∈ r.attempts, (p.1.1 = 0 → p.1.2 < r.kept) ∧ (p.2.1 = 0 → p.2.2 < r.fresh))
    {ε : D.base.σ → ℝ≥0∞} {ε' : D.base.σ × D.base.σ → ℝ≥0∞}
    (nonces : ∀ s, (mean (unif (Fin (lined (D.lines r) fun i => Λ.line r .nonce i = s) → Fq)) fun v =>
      ind (#{i | window 8191 (v i) ≠ 0} < listed (coefficients r) fun x => Λ.part r x.1 x.2.1 = s)) ≤ ε s)
    (digits : ∀ z : D.base.σ × D.base.σ, (mean (unif (Fin (among fun x : (u : Use) × Fin (D.digits r u) =>
        Λ.line r (.digit x.1) x.2 = z.1 ∧ Λ.digit r x.1 x.2 = z.2) → Fp)) fun v => ind (#{i | shown 6 ((v i).val + 3) ≠ none} <
      listed (seats r fun P => (D.lay P).slots) fun x => Λ.part r x.1.1 x.2.1 = z.1 ∧ Λ.test r x.1.1 x.2.1 x.2.2 = z.2)) ≤ ε' z) :
    mean (openings D.batch r) (fun o => ind (¬ ∀ P, ∀ i < made r P, o.Gives D.batch 0 r P i)) ≤ ∑ s, ε s + ∑ z, ε' z := by
  refine (mean_ind_mono _ (E' := fun o =>
    (∃ s ∈ (univ : Finset D.base.σ), lined (D.lines r) (fun i => Λ.line r .nonce i = s ∧ o.top i ≠ 0) <
      listed (coefficients r) fun x => Λ.part r x.1 x.2.1 = s) ∨
    ∃ z ∈ (univ : Finset (D.base.σ × D.base.σ)), among (fun x : (u : Use) × Fin (D.digits r u) =>
      (Λ.line r (.digit x.1) x.2 = z.1 ∧ Λ.digit r x.1 x.2 = z.2) ∧ o.digit x.1 x.2 ≠ none) <
      listed (seats r fun P => (D.lay P).slots) fun x => Λ.part r x.1.1 x.2.1 = z.1 ∧ Λ.test r x.1.1 x.2.1 x.2.2 = z.2)
    fun o _ c => ?_).trans ((mean_ind_or_le ..).trans (add_le_add ((mean_ind_exists_le ..).trans (sum_le_sum fun s _ => ?_))
      ((mean_ind_exists_le ..).trans (sum_le_sum fun z _ => ?_))))
  · by_contra d
    push Not at d
    exact c (gives_of_kept drops names (fun s => d.1 s (mem_univ _)) fun s s' => d.2 (s, s') (mem_univ _))
  · simp only [openings, draw_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const, mean_many_unif, Fin.is_lt, if_true, spread,
      dif_pos]
    refine (few_among (fun x : Fq => window 8191 x ≠ 0) _ _).le.trans (le_trans (le_of_eq ?_) (nonces s))
    unfold lined among
    congr!
  · simp only [openings, draw_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const, digitTops, Fin.is_lt, if_true, spread,
      dif_pos, shown_ne]
    have d := digits z
    generalize listed _ _ = m at d ⊢
    rw [← mean_unif_congr (Equiv.piCurry fun (u : Use) (_ : Fin (D.digits r u)) => Fp)]
    refine (few_among (ι := (u : Use) × Fin (D.digits r u)) (fun x : Fp => (x.val + 3) / 64 ≠ 0)
      (fun x => Λ.line r (.digit x.1) x.2 = z.1 ∧ Λ.digit r x.1 x.2 = z.2) m).le.trans (le_trans (le_of_eq ?_) d)
    simp only [shown_ne]
    unfold among
    congr!
theorem stocked : Stocked := fun N D Λ r sound drops names nonces digits => by
  intro κ
  refine (stocked_of drops names (ε := fun _ => 1 / 2 ^ 70) (ε' := fun _ => 1 / 2 ^ 70) (fun s => ?_) fun z => ?_).trans_eq ?_
  · have c := nonces s
    rw [← lined_eq, ← listed_eq] at c
    exact few_nonces le_rfl (by norm_num) c
  · have c := digits z.1 z.2
    rw [← among_sum, ← listed_eq] at c
    exact few_digits c
  · rw [sum_const, sum_const, card_univ, card_univ, Fintype.card_prod, nsmul_eq_mul, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc,
      ← ENNReal.add_div, mul_one, mul_one, ← Nat.cast_add, ← pow_two]
end ExactSeeds.SlotBatch.Prep.Proof
