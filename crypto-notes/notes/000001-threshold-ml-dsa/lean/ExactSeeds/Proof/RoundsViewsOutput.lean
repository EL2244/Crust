import ExactSeeds.Statement.RoundsViewsRuns
import ExactSeeds.Proof.BatchLaw
/-! # The chance that a batch gives output

The number of kept lines of a stock has an exponential tail. A union bound over the seven stocks gives the chance of a short part. -/
noncomputable section
namespace ExactSeeds.Proof.Batch
open Classical Finset ExactSeeds.Lines ExactSeeds.Batch
open Common hiding shown law
open Protocol (partsOf newOf)
open scoped BigOperators ENNReal NNReal

section Tail
variable {α : Type} [Fintype α] [Nonempty α] (keep : α → Prop)
theorem mean_pow_kept {x ρ : ℝ≥0∞} (h : (mean (unif α) fun a => if keep a then x else 1) ≤ ρ) (n : ℕ) :
    (mean (unif (Fin n → α)) fun v => x ^ #{i | keep (v i)}) ≤ ρ ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e (a : α) (v : Fin n → α) : x ^ #{i | keep (Fin.cons (α := fun _ => α) a v i)} =
        (if keep a then x else 1) * x ^ #{i | keep (v i)} := by
      rw [Fin.card_filter_univ_succ']
      simp only [Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp [pow_add]
    rw [mean_unif_succ, pow_succ']
    simp only [e, mean_mul, mean_mul_const]
    exact mul_le_mul' h ih
/-- If each line is dropped for `a` of the `b` values, a weight of `100 / c` on kept lines bounds the chance of a shortfall. -/
theorem few_kept {a b c s t n N w : ℕ} (hb : Fintype.card α = b) (ha : #{x | keep x} + a = b) (hc : 100 ≤ c)
    (slope : (a * c + (b - a) * 100) ^ s * c ^ 1000 ≤ 100 ^ 1000 * (b * c) ^ s)
    (start : (a * c + (b - a) * 100) ^ t * w * 100 ≤ (b * c) ^ t * c) (hn : s * N + 1000 * t ≤ 1000 * n) :
    (mean (unif (Fin n → α)) fun v => ind (#{i | keep (v i)} < N)) ≤ 1 / w := by
  rcases N with _ | N
  · simp
  have b0 : 0 < b := hb ▸ Fintype.card_pos
  have c0 : (0 : ℝ≥0) < c := by exact_mod_cast (by omega : 0 < c)
  have bc : (0 : ℝ≥0) < (b * c : ℕ) := by exact_mod_cast Nat.mul_pos b0 (by omega)
  set x : ℝ≥0 := 100 / c with hx
  set ρ : ℝ≥0 := (a * c + (b - a) * 100 : ℕ) / (b * c : ℕ) with hρ
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 1 := (div_le_one c0).2 (by exact_mod_cast hc)
  have ρ1 : ρ ≤ 1 := (div_le_one bc).2 (Nat.cast_le.2 (by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ b by omega)
    rw [Nat.add_sub_cancel_left, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))
  have h₁ : ρ ^ s ≤ x ^ 1000 := by
    rw [hρ, hx, div_pow, div_pow, div_le_div_iff₀ (pow_pos bc _) (pow_pos c0 _)]
    exact_mod_cast slope
  have h₂ : ρ ^ t * w * x ≤ 1 := by
    rw [hρ, hx, div_pow, div_mul_eq_mul_div, div_mul_div_comm, div_le_one (mul_pos (pow_pos bc _) c0)]
    exact_mod_cast start
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show t ≤ n by omega)
  have h₃ : ρ ^ m ≤ x ^ (N + 1) := by
    refine (pow_le_pow_iff_left₀ (n := 1000) zero_le zero_le (by norm_num)).1 ?_
    rw [← pow_mul, ← pow_mul, mul_comm (N + 1), pow_mul x]
    exact (pow_le_pow_of_le_one zero_le ρ1 (by omega)).trans ((pow_mul ρ s (N + 1)).le.trans (pow_le_pow_left₀ zero_le h₁ _))
  have h₄ : ρ ^ (m + t) * w ≤ x ^ N := by
    refine le_of_mul_le_mul_right ?_ x0
    rw [pow_add, mul_assoc, mul_assoc, ← mul_assoc (ρ ^ t), ← pow_succ]
    exact (mul_le_mul' h₃ h₂).trans (mul_one _).le
  have one : (mean (unif α) fun a => if keep a then (x : ℝ≥0∞) else 1) ≤ ρ := by
    have hd := card_filter_add_card_filter_not (s := (univ : Finset α)) keep
    rw [card_univ, hb, ← ha, Nat.add_left_cancel_iff] at hd
    rw [mean_unif, sum_ite, sum_const, sum_const, hd, hb, show #{x | keep x} = b - a by omega, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    refine ENNReal.div_le_of_le_mul ?_
    have e : ((b - a : ℕ) : ℝ≥0) * x + a = ρ * b := by
      have : (b : ℝ≥0) ≠ 0 := by exact_mod_cast b0.ne'
      rw [hρ, hx, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
      field_simp
      ring
    simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast] using (congrArg ((↑) : ℝ≥0 → ℝ≥0∞) e).le
  have mk := (markov _ _ ((x : ℝ≥0∞) ^ N)).trans (mean_pow_kept keep one (m + t))
  have le : (mean (unif (Fin (m + t) → α)) fun v => ind (#{i | keep (v i)} < N + 1)) ≤
      mean (unif (Fin (m + t) → α)) fun v => ind ((x : ℝ≥0∞) ^ N ≤ x ^ #{i | keep (v i)}) :=
    mean_ind_mono _ fun v _ h => pow_le_pow_of_le_one zero_le (by exact_mod_cast x1) (by omega)
  refine le.trans ((ENNReal.le_div_iff_mul_le (by simp) (by simp)).2 ?_)
  refine (ENNReal.mul_le_mul_iff_right (a := (x : ℝ≥0∞) ^ N) (by simpa using fun h => absurd h x0.ne') (by simp)).1 ?_
  rw [← mul_assoc, mul_one]
  exact (mul_le_mul_left mk _).trans (by exact_mod_cast h₄)
end Tail

theorem kept_nonces {k : ℕ} (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) : #{s : Fq | window k s ≠ 0} + 1040385 = 8380417 := by
  have e : ∀ s : Fq, window k s ≠ 0 ↔ 2 ^ 20 ≤ s.val + k ∧ s.val + k < 2 ^ 23 := fun s => by
    have : s.val < 8380417 := ZMod.val_lt s
    unfold window; omega
  simp only [e]; rw [card_shift q k (2 ^ 20) (2 ^ 23) h2 (by show _ ≤ 8380417 + k; omega)]; norm_num
theorem few_nonces {k n N : ℕ} (h1 : 8191 ≤ k) (h2 : k ≤ 2 ^ 20) (h : Covers [(1196, 92), (1162, 214), (1151, 456)] n N) :
    (mean (unif (Fin n → Fq)) fun v => ind (#{i | window k (v i) ≠ 0} < N)) ≤ 1 / 2 ^ 70 := by
  obtain rfl | ⟨x, hx, h⟩ := h
  · simp
  have f {c s t} := @few_kept Fq _ _ (fun s : Fq => window k s ≠ 0) 1040385 8380417 c s t n N (2 ^ 70) (ZMod.card q)
    (by convert kept_nonces h1 h2)
  rw [Nat.cast_pow, Nat.cast_ofNat] at f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · convert f (c := 187) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 130) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 113) (by norm_num) (by decide +kernel) (by decide +kernel) h
theorem kept_digits (b : ℕ) : #{s : Fp | shown b (s.val + 3) ≠ none} + 61 = 1021 := by
  have e : ∀ s : Fp, shown b (s.val + 3) ≠ none ↔ 64 ≤ s.val + 3 ∧ s.val + 3 < 1024 := fun s => by
    have := ZMod.val_lt s
    unfold shown
    split_ifs <;> simp <;> omega
  simp only [e]; rw [card_shift 1021 3 64 1024 (by omega) (by omega)]
theorem few_digits {b n N : ℕ} (h : Covers [(1315, 21), (1168, 31), (1112, 50)] n N) :
    (mean (unif (Fin n → Fp)) fun v => ind (#{i | shown b ((v i).val + 3) ≠ none} < N)) ≤ 1 / 2 ^ 70 := by
  obtain rfl | ⟨x, hx, h⟩ := h
  · simp
  have f {c s t} := @few_kept Fp _ _ (fun s : Fp => shown b (s.val + 3) ≠ none) 61 1021 c s t n N (2 ^ 70) (ZMod.card 1021)
    (by convert kept_digits b)
  rw [Nat.cast_pow, Nat.cast_ofNat] at f
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · convert f (c := 1744) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 583) (by norm_num) (by decide +kernel) (by decide +kernel) h
  · convert f (c := 288) (by norm_num) (by decide +kernel) (by decide +kernel) h

variable {N : ℕ} {G : Program N}
theorem pick_ne_none {n t : ℕ} {keep : ℕ → Prop} {_ : DecidablePred fun i : Fin n => keep i} (h : t < #{i : Fin n | keep i}) :
    pick n keep t ≠ none := by
  have e : #{i : Fin n | keep i} = #{i ∈ range n | keep i} := by rw [card_filter, card_filter, sum_range]; congr!
  rw [pick, Ne, List.getElem?_eq_none_iff, not_le]
  exact h.trans_eq e
/-- With enough kept lines in each stock, the first parts and attempts give output. -/
theorem upTo_of_kept {o : Opened} {b m : ℕ} {r : BatchReq N} (names : Names b r m)
    (hl : 768 * r.kept + 512 * min m r.fresh ≤ #{i : Fin (G.lines r) | o.top i ≠ 0})
    (hd : ∀ u : Use, (G.lay u.1).slots * min m (made r u.1) ≤ #{i : Fin (G.digits r u) | o.digit u i ≠ none}) : o.UpTo G b r m := by
  have fills (P i) (hi : i < min m (made r P)) : o.Fills G r P i := by
    have hi' := hi.trans_le (min_le_right ..)
    refine ⟨hi', fun s j hj => ?_, fun hP t ht => ?_⟩
    · rw [digitAt, if_pos ⟨hi', hj⟩]
      exact pick_ne_none (((Nat.add_lt_add_left hj _).trans_le (Nat.mul_le_mul_left _ hi)).trans_le (hd (P, s)))
    · rw [lineAt, if_pos ⟨hi', ht⟩]
      have : first r P i + t < 768 * r.kept + 512 * min m r.fresh := by
        cases P <;> simp [first, made, Part.width, Part.height] at hP hi ht ⊢ <;> omega
      exact pick_ne_none (this.trans_le hl)
  refine fun P i hi => ⟨fills P i hi, fun e => ?_⟩
  subst e
  have mem : r.attempts.getD i default ∈ r.attempts.take m := by
    rw [List.getD_eq_getElem _ _ (hi.trans_le (min_le_right ..))]
    exact List.mem_take_iff_getElem.2 ⟨i, hi, rfl⟩
  exact ⟨fun e => fills _ _ (names .kept _ (List.map_take ▸ List.mem_map_of_mem mem) e),
    fun e => fills _ _ (names .fresh _ (List.map_take ▸ List.mem_map_of_mem mem) e)⟩
theorem mean_unif_at {ι : Type} [Fintype ι] {β : ι → Type} [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι) (g : β i → ℝ≥0∞) :
    (mean (unif (∀ i, β i)) fun v => g (v i)) = mean (unif (β i)) g := by
  rw [← mean_unif_congr (Equiv.piSplitAt i β).symm, mean_unif_prod]
  simp
/-- The union bound over the seven stocks. -/
theorem short_le_of {b m : ℕ} {r : BatchReq N} (names : Names b r m) {ε ε' : ℝ≥0∞}
    (nonces : (mean (unif (Fin (G.lines r) → Fq)) fun v => ind (#{i | window G.k (v i) ≠ 0} < 768 * r.kept + 512 * min m r.fresh)) ≤ ε)
    (digits : ∀ u : Use, (mean (unif (Fin (G.digits r u) → Fp)) fun v =>
      ind (#{i | shown u.bits ((v i).val + 3) ≠ none} < (G.lay u.1).slots * min m (made r u.1))) ≤ ε') :
    short G b r m ≤ ε + 6 * ε' := by
  rw [short, ← mean_ind]
  refine (mean_ind_mono _ (E' := fun o => #{i : Fin (G.lines r) | o.top i ≠ 0} < 768 * r.kept + 512 * min m r.fresh ∨
    ∃ u ∈ (univ : Finset Use), #{i : Fin (G.digits r u) | o.digit u i ≠ none} < (G.lay u.1).slots * min m (made r u.1))
    fun o _ c => ?_).trans
    ((mean_ind_or_le ..).trans ((add_le_add (b := ε) ?_ ((mean_ind_exists_le ..).trans (sum_le_card_nsmul _ _ ε' fun u _ => ?_))).trans ?_))
  · by_contra d
    push Not at d
    exact c (upTo_of_kept names d.1 fun u => d.2 u (mem_univ _))
  · simp only [openings, draw_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const, mean_many_unif, Fin.is_lt, if_true, spread,
      dif_pos]
    exact nonces
  · simp only [openings, draw_eq, mean_bind', mean_bind, mean_pure', mean_pure, mean_const, Fin.is_lt, if_true, spread, dif_pos]
    refine le_trans (le_of_eq ?_) (digits u)
    rw [← mean_unif_at (β := fun u : Use => Fin (G.digits r u) → Fp) u]
    congr!
  · rw [show #(univ : Finset Use) = 6 from rfl, nsmul_eq_mul, Nat.cast_ofNat]
theorem short_le (hG : G.Sound) {b m : ℕ} {r : BatchReq N} (names : Names b r m) (h : Stocked G r m) :
    short G b r m ≤ 7 / 2 ^ 70 := by
  refine (short_le_of names (few_nonces hG.1.1 hG.1.2.1 h.1) fun u => few_digits (h.2 u)).trans_eq ?_
  rw [← mul_div_assoc, ← ENNReal.add_div]
  norm_num
end ExactSeeds.Proof.Batch

namespace ExactSeeds.Proof
open Common ExactSeeds.Batch Batch
theorem roundsOutput : Output := fun N G s m hG names h => ⟨Batch.short_le hG names h, fun rule picks => by
  have := congrArg (mean · fun y => ind (¬ y.1.UpTo G s.b s.r m)) (batchLaw N G s rule hG picks)
  simp only [mean_bind', mean_pure', mean_const] at this
  rw [← mean_ind]
  simp only [mean_bind', mean_pure']
  exact this.le.trans ((mean_ind ..).le.trans (Batch.short_le hG names h))⟩
theorem roundsCounts : Counts := fun N G b r hG slots x hx size names lines digits => by
  have l : (G.lay .low).slots = 26 := congrArg (·.low.slots) slots
  have k : (G.lay .kept).slots = 17 := congrArg (·.kept.slots) slots
  have f : (G.lay .fresh).slots = 15 := congrArg (·.fresh.slots) slots
  have a : r.attempts.length ≤ x.k := size .low
  have a' : r.kept ≤ x.k := size .kept
  have a'' : r.fresh ≤ x.k := size .fresh
  have : Stocked G r x.m := by
    simp only [stockRows, Stocked, Covers, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left] at hx ⊢
    refine ⟨by rcases hx with rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega, fun ⟨P, s⟩ => ?_⟩
    have := digits s
    cases P <;> simp only [l, k, f, made] <;> rcases hx with rfl | rfl | rfl | rfl <;> dsimp only at * <;> omega
  exact ⟨this, Batch.short_le hG names this⟩
end ExactSeeds.Proof
