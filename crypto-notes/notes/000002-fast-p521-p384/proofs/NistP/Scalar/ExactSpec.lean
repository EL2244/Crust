import NistP.Scalar.ExactScalars
import NistP.Scalar.ExactSound
import NistP.Scalar.CombSpec

/-!
# The exact test on scalars: theorems
-/
namespace NistP.Sched

theorem mem_insertNew {k x : ℕ} {l : List ℕ} : x ∈ insertNew k l ↔ x = k ∨ x ∈ l := by
  induction l with
  | nil => simp [insertNew]
  | cons a l ih =>
    simp only [insertNew, cond_eq_ite, Nat.beq_eq]
    split_ifs with h1 h2
    · simp
    · simp [h2]
    · simp only [List.mem_cons, ih]; tauto

theorem Recoding.mem_scalarsOf {r : Recoding} {n k₀ k : ℕ} {E : List ℕ} (h : r.ok n = true)
    (hn : 0 < n) : k ∈ r.scalarsOf n k₀ E ↔ k₀ ≤ k ∧ k < n ∧ r.x n k ∈ E := by
  have fold : ∀ l : List ℕ, k ∈ l.foldr insertNew [] ↔ k ∈ l := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [mem_insertNew, ih]
  simp only [Recoding.scalarsOf, fold, List.mem_filter, List.mem_flatMap, Nat.ble_eq]
  constructor
  · rintro ⟨⟨x, hx, h1⟩, h2⟩
    simp only [Recoding.scalars, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
      beq_iff_eq] at h1
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have lt : ∀ v : ℤ, (v % n).toNat < n := fun v => by
      have := Int.emod_lt_of_pos v hn'; omega
    exact ⟨h2, by rcases h1.1 with rfl | rfl <;> exact lt _, h1.2 ▸ hx⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨_, h3, Recoding.mem_scalars h h2⟩, h1⟩

/-- Every number of the interval is the recoding of a scalar. -/
def Recoding.full : Recoding → Bool
  | .triple .. | .avoid .. => false
  | _ => true

theorem Recoding.onto {r : Recoding} {n k₀ x : ℕ} (hf : r.full = true) (h : r.ok n = true) (h0 : k₀ ≤ 1)
    (h1 : r.lo n k₀ ≤ x) (h2 : x ≤ r.hi n k₀) (hn : 1 < n) : ∃ k, k₀ ≤ k ∧ k < n ∧ r.x n k = x := by
  cases r with
  | odd L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq h.2, makeOdd] at h1 h2 ⊢
    generalize 2 ^ (L - 1) = P at *
    refine ⟨n - (2 * (x - P) + 1), by omega, by omega, ?_⟩
    split <;> simp only <;> omega
  | high L =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, signBits_eq h.2, makeOddHigh] at h1 h2 ⊢
    generalize 2 ^ (L - 1) = P at *
    refine ⟨2 * (x - P) + 1 - n, by omega, by omega, ?_⟩
    split <;> simp only <;> omega
  | offset c =>
    simp only [Recoding.lo, Recoding.hi, Recoding.x] at *
    exact ⟨x - c, by omega, by omega, by omega⟩
  | shift L c =>
    simp only [Recoding.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    simp only [Recoding.lo, Recoding.hi, Recoding.x, Nat.shiftRight_eq_div_pow, pow_one] at *
    have : 2 ^ L % 2 = 0 := by
      obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le' h.1.1.2
      rw [pow_succ]; omega
    by_cases e : 2 ^ L < 2 * x + 1 + c
    · exact ⟨2 * x + 1 + c - 2 ^ L, by omega, by omega, by split <;> omega⟩
    · exact ⟨2 * x + 1 + c + n - 2 ^ L, by omega, by omega, by split <;> omega⟩
  | _ => cases hf

theorem Recoding.length_scalarsOf {r : Recoding} {n k₀ : ℕ} {E : List ℕ} (hf : r.full = true)
    (h : r.ok n = true) (h0 : k₀ ≤ 1) (hn : 1 < n) (hE : E.Pairwise (· < ·))
    (hR : ∀ x ∈ E, r.lo n k₀ ≤ x ∧ x ≤ r.hi n k₀) :
    E.length ≤ (r.scalarsOf n k₀ E).toFinset.card := by
  rw [← List.toFinset_card_of_nodup (hE.imp ne_of_lt)]
  refine le_trans (Finset.card_le_card fun x hx => ?_) (Finset.card_image_le (f := r.x n))
  rw [List.mem_toFinset] at hx
  obtain ⟨k, a, b, rfl⟩ := Recoding.onto hf h h0 (hR x hx).1 (hR x hx).2 hn
  exact Finset.mem_image_of_mem _
    (List.mem_toFinset.2 ((Recoding.mem_scalarsOf h (by omega)).2 ⟨a, b, hx⟩))

variable {S : Schedule} {n u cap : ℕ} {goal : Goal}

theorem decideAll_exact {l : List Range} {acc E : List ℕ} (h : decideAll S n u goal cap l acc = .exact E)
    {A : Type*} [AddCommGroup A] {H : A} (hH : addOrderOf H = n) {T : ℕ → ℕ → A} (hT : S.TablesOk H T)
    (x : ℕ) : (x ∈ E → x ∈ acc ∨ ¬ S.Safe T x) ∧ (x ∈ acc → x ∈ E) ∧
      ∀ R ∈ l, R.lo ≤ x → x ≤ R.hi → S.result T x = goal.eval x • H ∧ (x ∉ E → S.Safe T x) := by
  induction l generalizing acc with
  | nil => cases h; exact ⟨.inl, id, by simp⟩
  | cons R l ih =>
    rw [decideAll] at h
    split at h
    rotate_left
    · cases h
    · rename_i hv _
      split at h
      · cases h
      · exact absurd h (hv E)
    rename_i e he
    obtain ⟨h1, h2, h3⟩ := ih h
    refine ⟨fun hx => ?_, fun hx => h2 (List.mem_append_right _ hx), ?_⟩
    · refine (h1 hx).elim (fun hx => (List.mem_append.1 hx).elim (fun hx => .inr ?_) .inl) .inr
      obtain ⟨a1, a2, a3, fs, e', -⟩ := S.decide_spec.{0} (by rw [he]; simp)
      obtain ⟨lo, hi⟩ := solveAll_range a1 a2 a3 (e' ▸ he) (by simp) x hx
      exact fun hs => (Schedule.decide_exact he hH hT lo hi).2.1 hs hx
    · rw [List.forall_mem_cons]
      refine ⟨fun lo hi => ?_, h3⟩
      obtain ⟨h4, h5⟩ := Schedule.decide_exact he hH hT lo hi
      exact ⟨h4, fun hx => h5.2 fun hx' => hx (h2 (List.mem_append_left _ hx'))⟩

theorem decideAll_many {l : List Range} {acc E : List ℕ} (h : decideAll S n u goal cap l acc = .many E) :
    ∃ R ∈ l, S.decide n u R goal cap = .many E := by
  induction l generalizing acc with
  | nil => cases h
  | cons R l ih =>
    rw [decideAll] at h
    split at h
    · exact (ih h).imp fun R hR => ⟨List.mem_cons_of_mem _ hR.1, hR.2⟩
    · cases h
    · split at h
      · cases h
      · exact ⟨R, List.mem_cons_self, h⟩

theorem decideAll_value {l : List Range} {acc : List ℕ} (h : decideAll S n u goal cap l acc ≠ .value) :
    ∀ R ∈ l, S.decide n u R goal cap ≠ .value := by
  induction l generalizing acc with
  | nil => simp
  | cons R l ih =>
    rw [decideAll] at h
    rw [List.forall_mem_cons]
    split at h
    · exact ⟨by simp [*], ih h⟩
    · exact absurd rfl h
    · split at h
      · exact absurd rfl h
      · exact ⟨h, ih ‹_›⟩

variable {r : Recoding} {D k₀ : ℕ} {K : List ℕ}

/-- STATUS: If the exact test answers `exact K`, then for tables of multiples of a point `H` of order `n`
with `D H = G` and every `k₀ ≤ k < n`: with the group law for every step the result is `[k]G` (after the
final conditional negation), and some step is exceptional if and only if `k` is in `K`. -/
theorem Schedule.exceptions_exact (h : S.exceptions n r D k₀ cap = .exact K) {A : Type*}
    [AddCommGroup A] {G H : A} (hH : addOrderOf H = n) (hG : (D : ℤ) • H = G) {T : ℕ → ℕ → A}
    (hT : S.TablesOk H T) {k : ℕ} (hk₀ : k₀ ≤ k) (hk : k < n) :
    sgn (r.neg n k) • S.result T (r.x n k) = k • G ∧ (S.Safe T (r.x n k) ↔ k ∉ K) := by
  simp only [Schedule.exceptions, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
  split at h
  swap
  · cases h
  rename_i hc
  split at h
  rotate_left
  · cases h
  · rename_i hv _; exact absurd h (hv K)
  rename_i E hE
  cases h
  obtain ⟨h3, h4⟩ := Recoding.range hc.1.1 hc.1.2 hk₀ hk
  obtain ⟨R, hR, h5, h6⟩ := covers_mem hc.2 h3 h4
  obtain ⟨h0, -, h1⟩ := decideAll_exact hE hH hT (r.x n k)
  obtain ⟨h7, h8⟩ := h1 R hR h5 h6
  rw [Recoding.mem_scalarsOf hc.1.1 (by omega)]
  refine ⟨?_, fun hs hm => ?_, fun hm => h8 fun hx => hm ⟨hk₀, hk, hx⟩⟩
  swap
  · exact ((h0 hm.2.2).resolve_left (by simp)) hs
  have := Dvd.dvd.mul_left (Recoding.value hc.1.1 hk) D
  rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero, hH] at this
  rw [h7, Recoding.goal_eval, ← hG, ← natCast_zsmul _ k, ← mul_smul, ← mul_smul,
    ← sub_eq_zero, ← sub_smul, ← this]
  congr 1; ring

/-- STATUS: Unless the exact test answers `value`, the result is `[k]G` for every `k₀ ≤ k < n`, with the group
law for every step and after the final conditional negation. -/
theorem Schedule.exceptions_value (h : S.exceptions n r D k₀ cap ≠ .value) {A : Type*}
    [AddCommGroup A] {G H : A} (hH : addOrderOf H = n) (hG : (D : ℤ) • H = G) {T : ℕ → ℕ → A}
    (hT : S.TablesOk H T) {k : ℕ} (hk₀ : k₀ ≤ k) (hk : k < n) :
    sgn (r.neg n k) • S.result T (r.x n k) = k • G := by
  simp only [Schedule.exceptions, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
  split at h
  swap
  · exact absurd rfl h
  rename_i hc
  obtain ⟨h3, h4⟩ := Recoding.range hc.1.1 hc.1.2 hk₀ hk
  obtain ⟨R, hR, h5, h6⟩ := covers_mem hc.2 h3 h4
  have h7 := Schedule.decide_value (decideAll_value (fun e => h (by rw [e])) R hR) hH hT h5 h6
  have := Dvd.dvd.mul_left (Recoding.value hc.1.1 hk) D
  rw [← hH, addOrderOf_dvd_iff_zsmul_eq_zero, hH] at this
  rw [h7, Recoding.goal_eval, ← hG, ← natCast_zsmul _ k, ← mul_smul, ← mul_smul,
    ← sub_eq_zero, ← sub_smul, ← this]
  congr 1; ring

/-- STATUS: Whichever of the two answers with a list the exact test gives, the listed scalars lie in
`k₀ ≤ k < n` and meet an exceptional step, for every point of order `n` and right tables. -/
theorem Schedule.exceptions_fail
    (h : S.exceptions n r D k₀ cap = .exact K ∨ S.exceptions n r D k₀ cap = .many K) (hn : 0 < n)
    {k : ℕ} (hk : k ∈ K) : k₀ ≤ k ∧ k < n ∧ ∀ {A : Type*} [AddCommGroup A] (H : A) (T : ℕ → ℕ → A),
      addOrderOf H = n → S.TablesOk H T → ¬ S.Safe T (r.x n k) := by
  have h' := h
  simp only [Schedule.exceptions, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq] at h
  split at h
  swap
  · rcases h with h | h <;> cases h
  rename_i hc
  split at h
  · obtain h | h := h <;> cases h
    obtain ⟨h1, h2, -⟩ := (Recoding.mem_scalarsOf hc.1.1 hn).1 hk
    refine ⟨h1, h2, fun H T hH hT hs => ?_⟩
    rcases h' with h' | h'
    · exact (Schedule.exceptions_exact h' hH rfl hT h1 h2).2.1 hs hk
    · simp [Schedule.exceptions, *] at h'
  · rename_i E hE
    obtain h | h := h <;> cases h
    obtain ⟨h1, h2, h3⟩ := (Recoding.mem_scalarsOf hc.1.1 hn).1 hk
    obtain ⟨R, -, hR⟩ := decideAll_many hE
    exact ⟨h1, h2, ((Schedule.decide_many hR).2.2 _ h3).2.2⟩
  · rename_i h1 h2
    exact (h.elim (h1 K) (h2 K)).elim

/-- STATUS: If the exact test refuses a schedule, some scalar `k₀ ≤ k < n` meets an exceptional step, for
every point of order `n` and right tables. -/
theorem Schedule.exists_of_refuses (h : (S.exceptions n r D k₀ cap).refuses = true) (hn : 0 < n) :
    ∃ k, k₀ ≤ k ∧ k < n ∧ ∀ {A : Type*} [AddCommGroup A] (H : A) (T : ℕ → ℕ → A),
      addOrderOf H = n → S.TablesOk H T → ¬ S.Safe T (r.x n k) := by
  unfold Verdict.refuses at h
  split at h
  · exact ⟨_, Schedule.exceptions_fail (.inr ‹_›) hn List.mem_cons_self⟩
  · cases h

variable {C : Curve}

theorem failsFor_of_exceptions
    (h : S.exceptions C.n r D k₀ cap = .exact K ∨ S.exceptions C.n r D k₀ cap = .many K) {k : ℕ}
    (hk : k ∈ K) (h0 : 0 < k) : FailsFor C S r k := by
  obtain ⟨-, h2, h3⟩ := Schedule.exceptions_fail h C.n_prime.pos hk
  exact ⟨h0, h2, fun H T hH hT => h3 H T (C.addOrderOf_eq hH) hT⟩

/-- STATUS: An exact answer of the test and the side conditions `sideExact` give the full statement about a
schedule for `[k]G`. -/
theorem fixedSpec_of_exceptions (h : S.exceptions C.n r D k₀ cap = .exact K)
    (hs : sideExact S C.n r D K = true) : FixedSpec C S r D k₀ K := by
  simp only [sideExact, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Nat.blt_eq] at hs
  refine ⟨hs.1.1.1, hs.1.1.2, exists_tables C S hs.1.2, fun H T hG hT k hk₀ hk => ?_,
    fun k hk => failsFor_of_exceptions (.inl h) hk (hs.2 k hk)⟩
  exact (Schedule.exceptions_exact h (C.addOrderOf_eq (by
    rintro rfl; exact C.G_ne_zero (by rw [← hG]; exact zsmul_zero _))) hG hT hk₀ hk).imp_right (·.2)

/-- STATUS: An exact answer of the test and the side conditions `sideExact` give the full statement about a
schedule for `[k]P`. -/
theorem variableSpec_of_exceptions (h : S.exceptions C.n r 1 k₀ cap = .exact K)
    (hs : sideExact S C.n r 1 K = true) : VariableSpec C S r k₀ K := by
  simp only [sideExact, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Nat.blt_eq] at hs
  exact ⟨hs.1.1.1, hs.1.1.2, fun P T hP hT k hk₀ hk =>
    (Schedule.exceptions_exact h (C.addOrderOf_eq hP) (by simp) hT hk₀ hk).imp_right (·.2),
    fun k hk => failsFor_of_exceptions (.inl h) hk (hs.2 k hk)⟩

end NistP.Sched
