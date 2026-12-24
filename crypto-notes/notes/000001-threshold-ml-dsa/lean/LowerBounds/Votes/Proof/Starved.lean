import LowerBounds.Votes.Statement.Starved
import LowerBounds.Votes.Proof.Tuple
/-! What the victim does before time 2 is fixed by the window, the known votes and the answers to checks. -/
noncomputable section
namespace LowerBounds.Votes.Starved
open Classical Finset Common Network MeasureTheory
open scoped ENNReal
variable {N f : ℕ} {Vote Msg : Type}

abbrev Code (N : ℕ) (Msg : Type) := Fin N → ℕ → Inbox N Msg → Fin N → Msg

/-- What `x` holds at time `t`. -/
def inbox (c : Code N Msg) (S : Schedule N) (t : ℕ) (x : Fin N) : Inbox N Msg :=
  fun s z => if z ≠ x ∧ S.arr s z x ≤ t then some (S.arr s z x, run c S s z x) else none

theorem run_eq (c : Code N Msg) (S : Schedule N) (t : ℕ) (x y : Fin N) : run c S t x y = c x t (inbox c S t x) y := by
  rw [run]
  congr 1

/-- Two runs agree up to a cut `lim` if each batch that arrives in time within the cut does so in both, and either was
sent within the cut, where the codes agree, or is the same in both runs. -/
theorem cut {c c' : Code N Msg} {S S' : Schedule N} (lim : Fin N → ℕ)
    (hc : ∀ x t, t < lim x → c x t (inbox c S t x) = c' x t (inbox c S t x))
    (ha : ∀ x t s z, t < lim x → S.arr s z x = S'.arr s z x ∨ (t < S.arr s z x ∧ t < S'.arr s z x))
    (hs : ∀ x t s z, t < lim x → S.arr s z x ≤ t → s < lim z ∨ run c S s z x = run c' S' s z x)
    (t : ℕ) (x : Fin N) (h : t < lim x) : inbox c S t x = inbox c' S' t x := by
  induction t using Nat.strong_induction_on generalizing x with
  | _ t ih =>
    funext s z
    simp only [inbox]
    rcases ha x t s z h with e | ⟨e, e'⟩
    · rw [← e]
      split_ifs with hz
      · rcases hs x t s z h hz.2 with e1 | e1
        · rw [run_eq, run_eq, hc z s e1, ih s ((S.later s z x).trans_le hz.2) z e1]
        · rw [e1]
      · rfl
    · rw [if_neg (by omega), if_neg (by omega)]

variable (R : Rule N Vote Msg) (W : Roles N f)

theorem same_holds : ClaimSame := by
  intro N f Vote Msg R W ν
  funext j z
  have key := cut (c := fun x t v => R.code x t v (ν x) fun i y => y = ν i) 
    (c' := fun x t v => R.code x t v (ν x) fun i y => y = ν i) (S := W.starve) (S' := W.calm)
    (fun x => if x ∈ W.corrupt ∪ W.holders then W.start + 2 * W.unit else W.start + W.unit) (fun _ _ _ => rfl)
    (fun x t s z h => ?_) (fun x t s z h ha => Or.inl ?_) (W.start + W.unit + j) z ?_
  · simp only [Rule.window, Rule.sends]
    rw [run_eq, run_eq, key]
  · have := W.link s z x
    simp only [Roles.starve]
    split_ifs with h1
    · rw [if_neg h1.2.1] at h
      omega
    · exact Or.inl rfl
  · have := W.link s z x
    simp only [Roles.starve] at ha
    split_ifs at h ha ⊢ <;> omega
  · have := j.2
    rw [if_pos (mem_union_right _ z.2)]
    omega

/-- The times up to which each party matters for the victim. -/
def lim (x : Fin N) : ℕ :=
  if x ∈ W.slow ∪ W.corrupt then W.start else if x ∈ W.holders then W.start + W.unit
  else if x = W.v then W.start + 3 * W.unit else W.start + 2 * W.unit

theorem lim_v : lim W W.v = W.start + 3 * W.unit := by
  have h := W.victim
  rw [mem_union, not_or] at h
  simp [lim, h.1, h.2]

theorem lim_le (x : Fin N) : lim W x ≤ W.start + 3 * W.unit := by
  simp only [lim]
  split_ifs <;> omega

/-- A batch that matters was sent at a time that matters, or lies in the window. -/
theorem slot {x z : Fin N} {t s : ℕ} (h : t < lim W x) (ha : W.starve.arr s z x ≤ t) :
    s < lim W z ∨ (z ∈ W.holders ∧ W.start + W.unit ≤ s ∧ s < W.start + 2 * W.unit ∧ x = W.v) := by
  have h1 := W.link s z x
  have h2 := lim_le W x
  have h3 : W.calm.arr s z x ≤ W.starve.arr s z x := by
    simp only [Roles.starve]
    split_ifs <;> omega
  by_cases e1 : z ∈ W.slow ∪ W.corrupt
  · refine Or.inl ?_
    rw [lim, if_pos e1]
    by_contra hn
    rcases mem_union.1 e1 with e | e
    · have := W.late s z x e (by omega)
      omega
    · by_cases e2 : x ∈ W.corrupt ∪ W.holders
      · have : lim W x ≤ W.start + W.unit := by
          simp only [lim]
          split_ifs with a b
          · omega
          · omega
          all_goals exact absurd ((mem_union.1 e2).resolve_right b) fun c => a (mem_union_right _ c)
        omega
      · simp only [Roles.starve, if_pos (And.intro e (And.intro e2 (not_lt.1 hn)))] at ha
        omega
  · by_cases e2 : z ∈ W.holders
    · rw [lim, if_neg e1, if_pos e2]
      refine or_iff_not_imp_left.2 fun hn => ⟨e2, by omega, by omega, ?_⟩
      by_contra hx
      have : lim W x ≤ W.start + 2 * W.unit := by
        simp only [lim, if_neg hx]
        split_ifs <;> omega
      omega
    · rw [lim, if_neg e1, if_neg e2]
      split_ifs <;> omega

/-- The run in which the window is `w`, own votes are `ν` and checks are answered by `O`. -/
def hybrid (w : Fin W.unit → W.holders → Msg) (ν : Fin N → Vote) (O : Checks N Vote) : Code N Msg := fun x t v y =>
  if h : x ∈ W.holders ∧ W.start + W.unit ≤ t ∧ t < W.start + 2 * W.unit ∧ y = W.v
  then w ⟨t - (W.start + W.unit), by omega⟩ ⟨x, h.1⟩ else R.code x t v (ν x) O y

theorem hybrid_early {w ν O x t} (h : t < lim W x) (v : Inbox N Msg) : hybrid R W w ν O x t v = R.code x t v (ν x) O := by
  funext y
  refine dif_neg fun e => ?_
  simp only [lim, if_pos e.1] at h
  split_ifs at h <;> omega

/-- The output of the victim in that run. -/
def out (w : Fin W.unit → W.holders → Msg) (ν : Fin N → Vote) (O : Checks N Vote) : Fin N → Option Vote :=
  R.cert (run (hybrid R W w ν O) W.starve (W.start + 3 * W.unit - 1) W.v W.v)

/-- The checks that matter in that run. -/
def asked (w : Fin W.unit → W.holders → Msg) (ν : Fin N → Vote) (O : Checks N Vote) : Finset (Fin N × Vote) :=
  univ.biUnion fun x => (range (lim W x)).biUnion fun t => R.asks x t (inbox (hybrid R W w ν O) W.starve t x) (ν x) O

theorem last_lt : W.start + 3 * W.unit - 1 < lim W W.v := by
  have := W.unit_pos
  rw [lim_v]
  omega

theorem out_true (ν : Fin N → Vote) : out R W (R.window W W.starve ν) ν (fun i y => y = ν i) =
    R.cert (R.sends W.starve ν (W.start + 3 * W.unit - 1) W.v W.v) := by
  have key := cut (c := fun x t v => R.code x t v (ν x) fun i y => y = ν i)
    (c' := hybrid R W (R.window W W.starve ν) ν fun i y => y = ν i) (S := W.starve) (S' := W.starve) (lim W)
    (fun x t h => (hybrid_early R W h _).symm) (fun _ _ _ _ _ => Or.inl rfl)
    (fun x t s z h ha => (slot W h ha).imp_right fun e => ?_) _ _ (last_lt W)
  · rw [out, Rule.sends, run_eq, run_eq, key, hybrid_early R W (last_lt W)]
  · rw [run_eq (hybrid _ _ _ _ _), hybrid, dif_pos e, Rule.window, Rule.sends]
    obtain ⟨-, e1, -, rfl⟩ := e
    simp only [Nat.add_sub_cancel' e1]

theorem asked_le {Q : ℕ} (h : R.ChecksAtMost W Q) (w ν O) : (asked R W w ν O).card ≤ Q := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum fun x _ => card_biUnion_le.trans ?_) h)
  exact (sum_le_sum fun t _ => R.asks_le _ _ _ _ _).trans
    (sum_le_sum_of_subset (range_subset_range.2 (lim_le W x)))

theorem out_local (h : R.CastsLate W) (w) (ν ν' : Fin N → Vote) (O O' : Checks N Vote)
    (hν : ∀ i ∉ (W.slow ∪ W.corrupt).erase W.l, ν i = ν' i) (hO : ∀ q ∈ asked R W w ν O, O q.1 q.2 ↔ O' q.1 q.2) :
    out R W w ν' O' = out R W w ν O := by
  have hc : ∀ x t, t < lim W x → hybrid R W w ν O x t (inbox (hybrid R W w ν O) W.starve t x) =
      hybrid R W w ν' O' x t (inbox (hybrid R W w ν O) W.starve t x) := by
    intro x t ht
    rw [hybrid_early R W ht, hybrid_early R W ht, ← R.reads_asks x t _ (ν x) O O' fun q hq =>
      hO q (mem_biUnion.2 ⟨x, mem_univ _, mem_biUnion.2 ⟨t, mem_range.2 ht, hq⟩⟩)]
    by_cases hx : x ∈ (W.slow ∪ W.corrupt).erase W.l
    · exact h x t _ _ _ _ (mem_erase.1 hx).1 (by simpa only [lim, if_pos (mem_erase.1 hx).2] using ht)
    · rw [hν x hx]
  have key := cut (S := W.starve) (S' := W.starve) (lim W) hc (fun _ _ _ _ _ => Or.inl rfl)
    (fun x t s z h ha => (slot W h ha).imp_right fun e => by
      rw [run_eq, run_eq, hybrid, hybrid, dif_pos e, dif_pos e]) _ _ (last_lt W)
  rw [out, out, run_eq, run_eq, hc _ _ (last_lt W), key]

/-! ## Counting -/

section Count
variable [Fintype Vote] {M : Finset (Fin N)} {Q : ℕ} {F : (Fin N → Vote) → Checks N Vote → Fin N → Option Vote}
  {A : (Fin N → Vote) → Checks N Vote → Finset (Fin N × Vote)}

/-- A program that reads the votes of `M` only through `Q` checks names the votes of a set `T` rightly for at most
`(Q + 1)^|T|` of their values. -/
theorem count (hA : ∀ ν O, (A ν O).card ≤ Q) (hF : ∀ ν ν' O O', (∀ i ∉ M, ν i = ν' i) →
    (∀ q ∈ A ν O, O q.1 q.2 ↔ O' q.1 q.2) → F ν' O' = F ν O) (r : ℕ) (T : Finset (Fin N)) (hT : T ⊆ M)
    (hr : T.card = r) (x₀ : Fin N → Vote) :
    #{x : Fin N → Vote | (∀ i ∉ T, x i = x₀ i) ∧ ∀ i ∈ T, F x (fun i y => y = x i) i = some (x i)} ≤ (Q + 1) ^ r := by
  induction r generalizing T x₀ with
  | zero =>
    rw [card_eq_zero.1 hr]
    refine card_le_one.2 fun a ha b hb => funext fun i => ?_
    rw [(mem_filter.1 ha).2.1 i (notMem_empty i), (mem_filter.1 hb).2.1 i (notMem_empty i)]
  | succ r ih =>
    let O : Checks N Vote := fun i y => i ∉ T ∧ y = x₀ i
    let G (T : Finset (Fin N)) (x₀ : Fin N → Vote) : Finset (Fin N → Vote) :=
      {x | (∀ i ∉ T, x i = x₀ i) ∧ ∀ i ∈ T, F x (fun i y => y = x i) i = some (x i)}
    let miss : Finset (Fin N → Vote) := {x ∈ G T x₀ | ∀ q ∈ A x₀ O, q.1 ∈ T → q.2 ≠ x q.1}
    have hm : ∀ x ∈ miss, F x (fun i y => y = x i) = F x₀ O := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have h3 := (mem_filter.1 h1).2.1
      refine hF _ _ _ _ (fun i hi => (h3 i fun e => hi (hT e)).symm) fun q hq => ?_
      by_cases e : q.1 ∈ T
      · exact iff_of_false (fun c => c.1 e) (h2 q hq e)
      · simp only [O, e, not_false_eq_true, true_and, h3 _ e]
    have h1 : miss.card ≤ 1 := card_le_one.2 fun a ha b hb => funext fun i => by
      have ha' := (mem_filter.1 (mem_filter.1 ha).1).2
      have hb' := (mem_filter.1 (mem_filter.1 hb).1).2
      by_cases e : i ∈ T
      · exact Option.some.inj (by rw [← ha'.2 i e, ← hb'.2 i e, hm a ha, hm b hb])
      · rw [ha'.1 i e, hb'.1 i e]
    have sub : G T x₀ ⊆ miss ∪ ({q ∈ A x₀ O | q.1 ∈ T}).biUnion
        fun q => G (T.erase q.1) (Function.update x₀ q.1 q.2) := by
      intro x hx
      by_cases e : ∀ q ∈ A x₀ O, q.1 ∈ T → q.2 ≠ x q.1
      · exact mem_union_left _ (mem_filter.2 ⟨hx, e⟩)
      · push Not at e
        obtain ⟨q, q1, q2, q3⟩ := e
        have h := (mem_filter.1 hx).2
        refine mem_union_right _ (mem_biUnion.2 ⟨q, mem_filter.2 ⟨q1, q2⟩, mem_filter.2 ⟨mem_univ _,
          fun i hi => ?_, fun i hi => h.2 i (mem_of_mem_erase hi)⟩⟩)
        by_cases c : i = q.1
        · rw [c, Function.update_self, q3]
        · rw [Function.update_of_ne c, h.1 i fun e => hi (mem_erase.2 ⟨c, e⟩)]
    calc (G T x₀).card ≤ 1 + Q * (Q + 1) ^ r := by
          refine (card_le_card sub).trans ((card_union_le _ _).trans (add_le_add h1 (card_biUnion_le.trans ?_)))
          refine (sum_le_card_nsmul _ _ ((Q + 1) ^ r) fun q hq => ih _ ((erase_subset _ _).trans hT)
            (by rw [card_erase_of_mem (mem_filter.1 hq).2, hr]; rfl) _).trans ?_
          exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (hA _ _))
      _ ≤ (Q + 1) ^ (r + 1) := by
          have : 1 ≤ (Q + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [pow_succ]
          nlinarith

/-- The same as a chance over uniform votes. -/
theorem chance [Nonempty Vote] (hA : ∀ ν O, (A ν O).card ≤ Q) (hF : ∀ ν ν' O O', (∀ i ∉ M, ν i = ν' i) →
    (∀ q ∈ A ν O, O q.1 q.2 ↔ O' q.1 q.2) → F ν' O' = F ν O) (T : Finset (Fin N)) (hT : T ⊆ M) :
    (unif (Fin N → Vote)).toOuterMeasure {x | ∀ i ∈ T, F x (fun i y => y = x i) i = some (x i)} ≤
      ((Q + 1) ^ T.card : ℕ) / (Fintype.card Vote ^ T.card : ℕ) := by
  have h1 : #{x : Fin N → Vote | ∀ i ∈ T, F x (fun i y => y = x i) i = some (x i)} ≤
      (Q + 1) ^ T.card * Fintype.card Vote ^ (N - T.card) := by
    refine (card_le_mul_card_image_of_maps_to (f := fun x (i : {i // i ∉ T}) => x i) (t := univ)
      (fun _ _ => mem_univ _) ((Q + 1) ^ T.card) fun b _ => ?_).trans (le_of_eq ?_)
    · rcases Finset.eq_empty_or_nonempty {a ∈ ({x : Fin N → Vote | ∀ i ∈ T, F x (fun i y => y = x i) i = some (x i)} :
        Finset _) | (fun i : {i // i ∉ T} => a i) = b} with e | ⟨x₀, h0⟩
      · rw [e]
        exact Nat.zero_le _
      · refine le_trans (card_le_card fun x hx => ?_) (count hA hF _ T hT rfl x₀)
        exact mem_filter.2 ⟨mem_univ _, fun i hi => congrFun ((mem_filter.1 hx).2.trans (mem_filter.1 h0).2.symm)
          ⟨i, hi⟩, (mem_filter.1 (mem_filter.1 hx).1).2⟩
    · simp [Fintype.card_subtype_compl]
  have hc : T.card ≤ N := by simpa using card_le_univ T
  have h0 : (Fintype.card Vote : ℝ≥0∞) ^ (N - T.card) ≠ 0 := pow_ne_zero _ (by simp)
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Fintype.card_subtype]
  calc _ ≤ (((Q + 1) ^ T.card * Fintype.card Vote ^ (N - T.card) : ℕ) : ℝ≥0∞) /
        ((Fintype.card Vote ^ T.card * Fintype.card Vote ^ (N - T.card) : ℕ) : ℝ≥0∞) := by
        rw [← pow_add, Nat.add_sub_cancel' hc, Fintype.card_fun, Fintype.card_fin]
        gcongr
        exact h1
    _ = _ := by
        push_cast
        exact ENNReal.mul_div_mul_right _ _ h0 (by simp)
end Count

theorem card_strs (B : ℕ) : (Tuple.strs B).card ≤ 2 ^ (B + 1) := by
  have := Tuple.sum_strs B fun _ => 1
  simp only [sum_const, smul_eq_mul, mul_one] at this
  exact this ▸ (Nat.geomSum_lt le_rfl fun _ h => mem_range.1 h).le

theorem bits_holds : ClaimBits := by
  intro N f Q B Vote Msg _ _ R W bits hb hC hQ
  let M := (W.slow ∪ W.corrupt).erase W.l
  have hU : (W.slow ∪ W.corrupt).card = 2 * f := by
    rw [card_union_of_disjoint W.apart, W.card_slow, W.card_corrupt, two_mul]
  have hM : 2 * f - 1 ≤ M.card ∧ M.card ≤ 2 * f := ⟨hU ▸ pred_card_le_card_erase, hU ▸ card_erase_le⟩
  have : Nonempty (Fin W.unit → W.holders → Msg) := ⟨R.window W W.calm (Classical.arbitrary _)⟩
  have cover : {ν | R.OnTime W ν ∧ (bits (R.window W W.calm ν)).length ≤ B} ⊆
      ⋃ T ∈ M.powersetCard (f - 1), ⋃ u ∈ Tuple.strs B,
        {x | ∀ i ∈ T, out R W (Function.invFun bits u) x (fun i y => y = x i) i = some (x i)} := by
    rintro ν ⟨h1, h2⟩
    rw [Rule.OnTime, ← out_true, same_holds] at h1
    have h3 : f - 1 ≤ #{i ∈ M | out R W (R.window W W.calm ν) ν (fun i y => y = ν i) i = some (ν i)} := by
      have h4 := card_le_card (show
        ({i | out R W (R.window W W.calm ν) ν (fun i y => y = ν i) i = some (ν i)} : Finset (Fin N)) ⊆
        {i ∈ M | out R W (R.window W W.calm ν) ν (fun i y => y = ν i) i = some (ν i)} ∪ Mᶜ from fun i hi => by
          by_cases e : i ∈ M
          · exact mem_union_left _ (mem_filter.2 ⟨e, (mem_filter.1 hi).2⟩)
          · exact mem_union_right _ (mem_compl.2 e))
      have h5 := h4.trans (card_union_le _ _)
      have h6 := W.size
      rw [card_compl, Fintype.card_fin] at h5
      omega
    obtain ⟨T, t1, t2⟩ := exists_subset_card_eq h3
    refine Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨t1.trans (filter_subset _ _), t2⟩))
      (Set.mem_biUnion (mem_coe.2 (Tuple.mem_strs.2 h2)) fun i hi => ?_)
    rw [Function.leftInverse_invFun hb]
    exact (mem_filter.1 (t1 hi)).2
  refine ((measure_mono cover).trans (measure_biUnion_finset_le _ _)).trans ?_
  refine (sum_le_card_nsmul _ _ ((Tuple.strs B).card • ((((Q + 1) ^ (f - 1) : ℕ) : ℝ≥0∞) /
    (Fintype.card Vote ^ (f - 1) : ℕ))) fun T hT => ?_).trans ?_
  · obtain ⟨t1, t2⟩ := mem_powersetCard.1 hT
    refine (measure_biUnion_finset_le _ _).trans (sum_le_card_nsmul _ _ _ fun u _ => ?_)
    exact t2 ▸ chance (asked_le R W hQ _) (out_local R W hC _) T t1
  · rw [card_powersetCard, nsmul_eq_mul, nsmul_eq_mul, ← mul_div_assoc, ← mul_div_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
      ← mul_assoc]
    gcongr
    · exact hM.2
    · exact card_strs B

theorem row_le (c r Q u a b : ℕ) (h1 : c * (Q + 1) ^ r * 2 ^ 64 ≤ 2 ^ a) (h2 : a + u ≤ b * r) :
    c * 2 ^ u * (Q + 1) ^ r * 2 ^ 64 ≤ (2 ^ b) ^ r := by
  calc _ = c * (Q + 1) ^ r * 2 ^ 64 * 2 ^ u := by ring
    _ ≤ 2 ^ a * 2 ^ u := Nat.mul_le_mul_right _ h1
    _ ≤ _ := by rw [← pow_add, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) h2

theorem bytes_holds : ClaimBytes := by
  intro row hrow
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with rfl | rfl
  · exact row_le _ _ _ _ 528 _ (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel) (by norm_num)
  · exact row_le _ _ _ _ 2176 _ (by rw [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel) (by norm_num)

end LowerBounds.Votes.Starved
