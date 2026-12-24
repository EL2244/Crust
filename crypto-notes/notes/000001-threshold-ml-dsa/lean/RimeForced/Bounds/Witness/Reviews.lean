import RimeForced.Bounds.Proof.Hidden
/-! # Refusals that are not reviewed: witnesses and controls -/
noncomputable section
namespace RimeForced.Bounds.Witness
open Classical Finset Common Function
open scoped ENNReal

variable {T K : ℕ}

theorem within_asks {n : ℕ} : ∀ (xs : List (Fin K × Fin T)) (s : Finset (Fin K)),
    #(s ∪ (xs.map Prod.fst).toFinset) ≤ n → Within n (asks xs) s
  | [], s, h => by simpa [asks, Within] using h
  | x :: xs, s, h => fun _ => within_asks xs _ (by simpa using h)

/-- The judge that asks all members on the attempts in `A`. -/
def reads (A : Finset (Fin K)) : Judge K T Unit := asks (A ×ˢ univ).toList

theorem within_reads (A : Finset (Fin K)) : Within #A (reads (T := T) A) ∅ :=
  within_asks _ _ (card_le_card fun j hj => by simp at hj; exact hj.1)

theorem caught_reads (s : Fin K → Attempt T) (A : Finset (Fin K)) :
    caught s (reads A) = ind (∃ j ∈ A, ∃ l, (s j).Lies l) := by
  rw [reads, caught_asks]
  exact ind_congr (by simp)

/-- One attempt on which all members outside `C` flag, if there is one. -/
def pick (C : Finset (Fin T)) (v : Fin K → Flags T) : Finset (Fin K) :=
  if h : ∃ j, refusers (v j) ⊆ C then {h.choose} else ∅

theorem within_pick (C : Finset (Fin T)) (v : Fin K → Flags T) : Within 1 (reads (T := T) (pick C v)) ∅ :=
  within_asks _ _ ((card_le_card fun j hj => by simp at hj; exact hj.1).trans (show #(pick C v) ≤ 1 by
    rw [pick]; split <;> simp))

/-- Part (a) is nearly met on row A: a judge that knows eight cheaters and reads one attempt names with `0.99 p^8`. So the bound
`n p^f` needs the premise `Within n`, since it is zero at `n = 0`. -/
theorem known_tight (C : Finset (Fin 17)) (hC : #C = 8) : (∀ v : Fin 73 → Flags 17, Within 1 (reads (T := 17) (pick C v)) ∅) ∧
    99 / 100 * pA ^ 8 ≤ mean (each 73 fun _ => attempt pA (lieKnown pA C)) (named fun v => reads (pick C v)) := by
  refine ⟨within_pick C, ?_⟩
  have ne : C.Nonempty := card_pos.1 (by omega)
  have e1 (s : Fin 73 → Attempt 17) : named (fun v => reads (pick C v)) s =
      ∑ j, ind (j ∈ pick C fun i => (s i).sent) * ind (∃ l, (s j).Lies l) := by
    rw [named, caught_reads, pick]
    split
    · rw [sum_eq_single _ (fun j _ hj => by rw [ind_neg (mt mem_singleton.1 hj), zero_mul]) (by simp)]; simp
    · simp
  have e2 (v : Fin 73 → Flags 17) : ∑ j, ind (j ∈ pick C v) * ind (refusers (v j) ⊆ C) = ind (¬ ∀ j, ¬ refusers (v j) ⊆ C) := by
    rw [pick]
    split
    next h =>
      rw [sum_eq_single _ (fun j _ hj => by rw [ind_neg (mt mem_singleton.1 hj), zero_mul]) (by simp), ind_pos h.choose_spec,
        ind_pos (p := ¬ _) (by simpa using h)]
      simp
    next h => rw [ind_neg (p := ¬ _) (by simpa using h)]; simp
  have e3 : mean (attempt pA (lieKnown pA C)) (fun a => ind (¬ refusers a.sent ⊆ C)) = 1 - pA ^ 9 := by
    have a := known_outside pA_pos pA_lt ne
    rw [hC] at a
    rw [← mean_ind_add_not (attempt pA (lieKnown pA C)) fun a => refusers a.sent ⊆ C, a, ENNReal.add_sub_cancel_left
      (ENNReal.pow_ne_top pA_lt.ne_top)]
  have e4 := mean_ind_add_not (each 73 fun _ => attempt pA (lieKnown pA C)) fun s => ∀ j, ¬ refusers (s j).sent ⊆ C
  rw [funext e1, mean_sum, sum_congr rfl fun j _ => known_place pA_pos pA_lt ne j fun v => ind (j ∈ pick C v), ← mul_sum,
    ← mean_sum, hC, mul_comm]
  refine mul_le_mul_right ?_ _
  simp only [fun s : Fin 73 → Attempt 17 => e2 fun i => (s i).sent]
  rw [mean_congr _ fun s _ => ind_forall _, mean_each_prod _ fun _ a => ind (¬ refusers (Attempt.sent a) ⊆ C), e3,
    prod_const, card_univ, Fintype.card_fin] at e4
  have t : (1 - pA ^ 9) ^ 73 ≠ ⊤ := ENNReal.pow_ne_top (by simp)
  have := congrArg ENNReal.toReal e4
  rw [ENNReal.toReal_add t (mean_ind_ne_top _ _), ENNReal.toReal_pow, toReal_one_sub, ENNReal.toReal_one] at this
  rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top]) (mean_ind_ne_top _ _), ← eq_sub_iff_add_eq'.2 this |>.symm]
  norm_num

theorem lies_iff {f : ℕ} {p : ℝ≥0∞} (h0 : 0 < p) (h1 : p < 1) (hf : 1 ≤ f) (hT : f ≤ T) {C : Finset (Fin T)} (hC : #C = f)
    {a : Attempt T} (ha : a ∈ (attempt p (lieHidden p f C)).support) : (∃ l, a.Lies l) ↔ a.Pass := by
  obtain ⟨v, w⟩ := a
  refine ⟨fun h => by_contra fun n => ?_, fun h => ?_⟩
  · obtain rfl : w = v := (mem_attempt ha).2 n
    exact not_lies _ h
  · obtain rfl : v = flagsOf ∅ := refusers_eq_empty.1 h
    exact lies_of_pass.2 (mem_lieHidden h0 h1 hf hT hC ((mem_attempt ha).1 h)).1

/-- Part (b) is met up to the factor `W` on row A: a judge that reads `n` fixed attempts of 73 names with the chance `n/73`. -/
theorem hidden_tight (A : Finset (Fin 73)) : Within #A (reads (T := 17) A) ∅ ∧
    73 * mean (onePass 17 73 8 pA) (fun x => named (fun _ => reads A) x.2) = #A := by
  refine ⟨within_reads A, ?_⟩
  have a (j : Fin 73) : mean (session 17 73 8 pA) (fun x => ind (Only j x.2) * named (fun _ => reads A) x.2) =
      ind (j ∈ A) * mean (session 17 73 8 pA) fun x => ind (Only j x.2) := by
    simp only [mean_session, ← mean_mul]
    refine mean_congr _ fun C hC => mean_congr _ fun s hs => ?_
    have l (i) := lies_iff pA_pos pA_lt (by norm_num) (by norm_num) (mem_subset (by simp) hC).2 (mem_each hs i)
    by_cases o : Only j s
    · rw [named, caught_reads, mul_comm]
      simp only [l]
      exact congrArg (· * _) (ind_congr ⟨fun ⟨i, m, h⟩ => (by_contra (o.2 i · h) : i = j) ▸ m, fun m => ⟨j, m, o.1⟩⟩)
    · simp [ind_neg o]
  have b := congrArg (some' 17 pA * ·) (single_mul (p := pA) (f := 8) fun x => named (fun _ => reads (T := 17) A) x.2)
  simp only [a, mul_sum, mul_left_comm _ (ind _), only_chance pA_lt.le, ← sum_mul, ← mul_assoc, single_chance pA_lt.le] at b
  rw [← (ENNReal.mul_left_inj (mul_ne_zero (pow_ne_zero 17 pA_pos.ne') (noPass_ne_zero (K := 73) (T := 17) pA_pos pA_lt (by norm_num)))
    (ENNReal.mul_ne_top (ENNReal.pow_ne_top pA_lt.ne_top) (mean_ind_ne_top _ _)))]
  have c : ∑ j, ind (j ∈ A) = #A := by
    rw [sum_congr rfl fun j _ => show ind (j ∈ A) = if j ∈ A then 1 else 0 by unfold ind; congr]
    simp
  rw [c] at b
  calc _ = (73 : ℕ) * pA ^ 17 * noPass 17 73 pA * mean (onePass 17 73 8 pA) fun x => named (fun _ => reads A) x.2 := by
        push_cast; ring
    _ = _ := by rw [b]; ring

/-- Control: part (b) fails for a judge that knows the cheaters. On ten attempts of row A it reads one, and it names with a
chance over the bound. -/
theorem hidden_needed : (∀ C (v : Fin 10 → Flags 17), Within 1 (reads (T := 17) (pick C v)) ∅) ∧
    (1 : ℕ) / ((10 : ℕ) * W 17 8 pA) < mean (onePass 17 10 8 pA) fun x => named (fun v => reads (pick x.1 v)) x.2 := by
  refine ⟨within_pick, ?_⟩
  have a (j : Fin 10) : pA ^ 17 * (1 - pA ^ 9) ^ 9 ≤
      mean (session 17 10 8 pA) fun x => ind (Only j x.2) * named (fun v => reads (pick x.1 v)) x.2 := by
    rw [mean_session]
    refine le_mean _ fun C hC => ?_
    have c := (mem_subset (by simp) hC).2
    refine le_trans (le_of_eq ?_) (mean_mono _ (g := fun s => ind (Only j s) * ind (∀ i ≠ j, ¬ refusers (s i).sent ⊆ C))
      fun s hs => ?_)
    · rw [only_eq pA_lt.le _ j fun v => ind (∀ i ≠ j, ¬ refusers (v i) ⊆ C)]
      refine congrArg _ ((mean_congr _ fun w _ => ?_).trans (mean_const _ _)).symm
      have e (t : Fin 10 → Flags 17) : ind (∀ i ≠ j, (refusers (t i)).Nonempty) * ind (∀ i ≠ j, ¬ refusers (update t j w i) ⊆ C) =
          ∏ i, ind (i ≠ j → ¬ refusers (t i) ⊆ C) := by
        rw [← ind_forall, ← ind_and]
        exact ind_congr ⟨fun h i hi => by simpa [hi] using h.2 i hi, fun h => ⟨fun i hi => nonempty_iff_ne_empty.2 fun z =>
          h i hi (by simp [z]), fun i hi => by simpa [hi] using h i hi⟩⟩
      have o : mean (flags 17 pA) (fun v => ind (¬ refusers v ⊆ C)) = 1 - pA ^ 9 := by
        rw [← mean_ind_add_not (flags 17 pA) fun v => refusers v ⊆ C, mean_ind _ fun v => refusers v ⊆ C, flags_outside pA_lt.le, c,
          ENNReal.add_sub_cancel_left (ENNReal.pow_ne_top pA_lt.ne_top)]
      rw [around, funext e, mean_each_prod _ fun i v => ind (i ≠ j → ¬ refusers v ⊆ C), ← mul_prod_erase _ _ (mem_univ j),
        prod_congr rfl fun i hi => show _ = 1 - pA ^ 9 by simpa [ne_of_mem_erase hi] using o]
      simp
    · by_cases o : Only j s ∧ ∀ i ≠ j, ¬ refusers (s i).sent ⊆ C
      · have h : ∃ i, refusers (s i).sent ⊆ C :=
          ⟨j, (mem_lieHidden pA_pos pA_lt (by norm_num) (by norm_num) c ((mem_attempt (mem_each hs j)).1 o.1.1)).2⟩
        have e : h.choose = j := by_contra fun n => o.2 _ n h.choose_spec
        rw [named, caught_reads, pick, dif_pos h, e, ind_pos o.2]
        exact mul_le_mul_right (ind_pos ⟨j, mem_singleton_self j,
          (lies_iff pA_pos pA_lt (by norm_num) (by norm_num) c (mem_each hs j)).2 o.1.1⟩).ge _
      · rw [← ind_and, ind_neg o]; simp
  have b : single 17 10 8 pA ≤ 10 * pA ^ 17 := by
    rw [single, ← mean_ind]
    simp only [ind_unique, mean_sum, mean_session]
    refine (sum_le_card_nsmul _ _ (pA ^ 17) fun j _ => mean_le _ fun C _ => ?_).trans (by simp)
    have := only_eq pA_lt.le (lieHidden pA 8 C) j fun _ => 1
    simp only [mul_one] at this
    rw [this]
    exact mul_le_of_le_one_right' (mean_le_one _ fun w => mean_le_one _ fun t => by simp [ind_le_one])
  have c : (1 - pA ^ 9) ^ 9 ≤ mean (onePass 17 10 8 pA) fun x => named (fun v => reads (pick x.1 v)) x.2 := by
    rw [← ENNReal.mul_le_mul_iff_right (a := 10 * pA ^ 17) (mul_ne_zero (by simp) (pow_ne_zero _ pA_pos.ne'))
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top pA_lt.ne_top))]
    refine le_trans ?_ (mul_le_mul_left b _)
    rw [single_mul]
    refine le_trans (le_of_eq ?_) (card_nsmul_le_sum _ _ _ fun j _ => a j)
    simp [mul_assoc]
  refine lt_of_lt_of_le ?_ c
  have w := figures.2.1.1
  have wt : W 17 8 pA ≠ ⊤ := event_ne_top _ _
  have w0 : W 17 8 pA ≠ 0 := fun z => by rw [z] at w; norm_num at w
  rw [← ENNReal.toReal_lt_toReal (by simp [w0]) (ENNReal.pow_ne_top (by simp)), ENNReal.toReal_pow, toReal_one_sub,
    ENNReal.toReal_div, ENNReal.toReal_mul, div_lt_iff₀ (by simp; linarith)]
  have : (1 / 2 : ℝ) ≤ (1 - (1024 / 1370) ^ 9) ^ 9 := by norm_num
  simp only [Nat.cast_one, ENNReal.toReal_one, Nat.cast_ofNat, ENNReal.toReal_ofNat]
  nlinarith

/-- Part (c) is met, and its cut at `f` is needed: if all eight cheaters refuse at each of 73 passes, a list with one of them
for each attempt names surely, and the empty list serves all attempts with at most seven refusers and names nobody. -/
theorem cut_needed (C : Finset (Fin 17)) (hC : #C = 8) (c : Fin 17) (hc : c ∈ C) :
    let s : Fin 73 → Attempt 17 := fun _ => ⟨flagsOf ∅, flagsOf C⟩
    (∀ j, ∀ l ∉ C, (s j).sent l = (s j).truth l) ∧ caught s (asks (List.ofFn fun j => (j, c))) = 1 ∧
      (∀ j, #(refusers (s j).sent) ∉ Icc 1 7) ∧ caught s (asks []) = 0 := by
  intro s
  have h : ∀ j, ∀ l ∉ C, (s j).sent l = (s j).truth l := fun j l hl => by simp [s, flagsOf, hl]
  refine ⟨h, (oneRefuserEach 17 73 8 C hC.le s h).2 _ (fun j _ => ⟨c, by simpa only [s, refusers_flagsOf] using hc,
    List.mem_ofFn.2 ⟨j, rfl⟩⟩) ⟨0, refusers_flagsOf _, ⟨c, by simpa only [s, refusers_flagsOf] using hc⟩⟩, fun j => ?_, rfl⟩
  simp only [s, refusers_flagsOf, hC]
  decide

/-- Control: the cheaters must see the honest flags. If eight of 17 form their flags from their own true flags alone, with no coins, they cannot
block each pass and lie at passes only. -/
theorem blind_fails (C : Finset (Fin 17)) (hC : #C = 8) (send : Flags 17 → Flags 17)
    (blind : ∀ v v', (∀ l ∈ C, v l = v' l) → ∀ l ∈ C, send v l = send v' l) : ¬ ∀ v, Attempt.Blocked C ⟨v, send v⟩ := by
  intro h
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := C) (t := univ) (by rw [hC]; simp)
  have a := h (flagsOf ∅)
  have b := h (flagsOf {x})
  rw [Attempt.Blocked, if_pos (by simp [Attempt.Pass])] at a
  rw [Attempt.Blocked, if_neg (by simp [Attempt.Pass])] at b
  obtain ⟨⟨l, hl⟩, s⟩ := a
  have ne (y) (hy : y ∈ C) : y ≠ x := fun e => hx (e ▸ hy)
  have := blind (flagsOf ∅) (flagsOf {x}) (fun y hy => by simp [flagsOf, ne y hy]) l (s hl)
  rw [show send _ l = false from mem_refusers.1 hl, show send _ = flagsOf {x} from b] at this
  simp [flagsOf, ne l (s hl)] at this

theorem pass_chance {p : ℝ≥0∞} (h1 : p < 1) (lie : PMF (Flags T)) :
    (each K fun _ => attempt p lie).toOuterMeasure {s | ∃ j, (s j).Pass} = 1 - (1 - p ^ T) ^ K := by
  have a : mean (attempt p lie) (fun a => ind (¬ a.Pass)) = 1 - p ^ T := by
    have e := flags_outside (T := T) h1.le ∅
    rw [card_empty, tsub_zero, ← mean_ind, ← mean_attempt_truth lie] at e
    simp only [subset_empty] at e
    rw [← mean_ind_add_not (attempt p lie) Attempt.Pass, show mean _ (fun a => ind (Attempt.Pass a)) = _ from e,
      ENNReal.add_sub_cancel_left (ENNReal.pow_ne_top h1.ne_top)]
  have b := mean_ind_add_not (each K fun _ => attempt p lie) fun s => ∀ j, ¬ (s j).Pass
  rw [mean_congr _ fun s _ => ind_forall _, mean_each_prod _ fun _ a => ind (¬ Attempt.Pass a), a, prod_const, card_univ,
    Fintype.card_fin] at b
  rw [← ENNReal.eq_sub_of_add_eq (ENNReal.pow_ne_top (by simp)) ((add_comm _ _).trans b), ← mean_ind]
  exact mean_congr _ fun s _ => ind_congr (by simp)

/-- Nobody lies in a session with no pass, so the chance of a name over all sessions is the chance of a pass times the chance of a
name given a pass. -/
theorem named_given {p : ℝ≥0∞} (h1 : p < 1) (lie : PMF (Flags T)) {α : Type} (judge : (Fin K → Flags T) → Judge K T α) :
    (1 - (1 - p ^ T) ^ K) * mean (given (each K fun _ => attempt p lie) fun s => ∃ j, (s j).Pass) (named judge) =
      mean (each K fun _ => attempt p lie) (named judge) := by
  rw [← pass_chance h1 lie, mul_mean_given]
  refine mean_congr _ fun s hs => ?_
  split
  · rfl
  next h =>
    refine (le_zero_iff.1 ((caught_le_lie s _).trans (ind_neg fun ⟨j, l, x, y⟩ => ?_).le)).symm
    rw [(mem_attempt (mem_each hs j)).2 fun c => h ⟨j, c⟩, y] at x
    cases x

/-- Part (a) on row A, given that the session holds a pass, which has the chance `c` and which the cheaters block. The bound is
`n p^f / c`. The list gives for each `f ≤ 8` the last `n` at which it is under 1. Control: beside eight cheaters the judge of
`known_tight` reads one attempt and names with 0.237 or more, over twice `p^8`, so `n p^f` itself fails in these sessions. -/
theorem known_given (C : Finset (Fin 17)) (hC : C.Nonempty) :
    let c := 1 - (1 - pA ^ 17) ^ 73
    let session := each 73 fun _ => attempt pA (lieKnown pA C)
    let blocked := given session fun s => ∃ j, (s j).Pass
    session.toOuterMeasure {s | ∃ j, (s j).Pass} = c ∧ c.toReal ∈ Set.Icc 0.405 0.406 ∧
    (∀ s ∈ blocked.support, (∃ j, (s j).Pass) ∧ ∀ j, (s j).Blocked C) ∧
    (∀ (n : ℕ) (α : Type) (judge : (Fin 73 → Flags 17) → Judge 73 17 α), (∀ v, Within n (judge v) ∅) →
      mean blocked (named judge) ≤ n * pA ^ #C / c) ∧
    (∀ x ∈ ([(1, 0), (2, 0), (3, 0), (4, 1), (5, 1), (6, 2), (7, 3), (8, 4)] : List (ℕ × ℕ)),
      x.2 * pA ^ x.1 / c < 1 ∧ 1 ≤ (x.2 + 1 : ℕ) * pA ^ x.1 / c) ∧
    pA ^ 8 / c ≤ 241 / 1000 ∧ 2 * pA ^ 8 < 237 / 1000 ∧ (∀ v : Fin 73 → Flags 17, Within 1 (reads (T := 17) (pick C v)) ∅) ∧
    (#C = 8 → 237 / 1000 ≤ mean blocked (named fun v => reads (pick C v))) := by
  intro c session blocked
  have ct : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have cr : c.toReal = 1 - (1 - (1024 / 1370) ^ 17) ^ 73 := by
    rw [ENNReal.toReal_sub_of_le (pow_le_one' tsub_le_self _) ENNReal.one_ne_top, ENNReal.toReal_pow, toReal_one_sub,
      ENNReal.toReal_one]
  have lo : (4052 / 10000 : ℝ) ≤ c.toReal := by rw [cr]; norm_num
  have hi : c.toReal ≤ 4053 / 10000 := by rw [cr]; norm_num
  have c0 : c ≠ 0 := fun z => by rw [z] at lo; norm_num at lo
  have e : session.toOuterMeasure {s | ∃ j, (s j).Pass} = c := pass_chance pA_lt _
  have known := knownCheaters 17 73
  have pt (k : ℕ) : pA ^ k ≠ ⊤ := ENNReal.pow_ne_top pA_lt.ne_top
  have pr (k : ℕ) : (pA ^ k).toReal = (1024 / 1370) ^ k := by simp [pA]
  have mt (a : ℝ≥0∞) (ha : a ≠ ⊤) (k : ℕ) : a * pA ^ k ≠ ⊤ := ENNReal.mul_ne_top ha (pt k)
  refine ⟨e, ⟨le_trans (by norm_num) lo, hi.trans (by norm_num)⟩, fun s hs => ⟨given_passes (test := fun s : Fin 73 → Attempt 17 => ∃ j, (s j).Pass) (e.trans_ne c0) hs, fun j => ?_⟩,
    fun n α judge hj => ?_, fun x hx => ?_, ?_, ?_, within_pick C, fun h => ?_⟩
  · exact (known 0 #C pA pA_pos pA_lt (card_pos.2 hC) C rfl).1 _ (mem_each (support_given_subset hs) j)
  · rw [ENNReal.le_div_iff_mul_le (.inl c0) (.inl ct), mul_comm, named_given pA_lt]
    exact ((known n #C pA pA_pos pA_lt (card_pos.2 hC) C rfl).2 α judge hj).1
  · rw [ENNReal.div_lt_iff (.inl c0) (.inl ct), ENNReal.le_div_iff_mul_le (.inl c0) (.inl ct), one_mul,
      ← ENNReal.toReal_lt_toReal (mt _ (by simp) _) ct, ← ENNReal.toReal_le_toReal ct (mt _ (ENNReal.natCast_ne_top _) _),
      ENNReal.toReal_mul, ENNReal.toReal_mul, pr, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨lt_of_lt_of_le (by norm_num) lo, hi.trans (by norm_num)⟩
  · rw [ENNReal.div_le_iff c0 ct, ← ENNReal.toReal_le_toReal (pt 8) (ENNReal.mul_ne_top (by simp [ENNReal.div_eq_top]) ct),
      ENNReal.toReal_mul, pr, ENNReal.toReal_div]
    have : ((1024 / 1370) ^ 8 : ℝ) ≤ 241 / 1000 * (4052 / 10000) := by norm_num
    simp only [ENNReal.toReal_ofNat]
    linarith
  · rw [← ENNReal.toReal_lt_toReal (mt _ (by simp) 8) (by simp [ENNReal.div_eq_top]), ENNReal.toReal_mul, pr, ENNReal.toReal_div]
    norm_num
  · rw [← ENNReal.mul_le_mul_iff_right c0 ct, named_given pA_lt]
    refine le_trans ?_ (known_tight C h).2
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ct (by simp [ENNReal.div_eq_top])) (mt _ (by simp [ENNReal.div_eq_top]) 8),
      ENNReal.toReal_mul, ENNReal.toReal_mul, pr, ENNReal.toReal_div, ENNReal.toReal_div]
    have : (4053 / 10000 * (237 / 1000) : ℝ) ≤ 99 / 100 * (1024 / 1370) ^ 8 := by norm_num
    simp only [ENNReal.toReal_ofNat]
    linarith

end RimeForced.Bounds.Witness
