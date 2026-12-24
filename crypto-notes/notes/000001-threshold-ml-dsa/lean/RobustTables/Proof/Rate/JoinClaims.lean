import RobustTables.Proof.Rate.JoinMaster
import MoulinTables.Proof.Spread

/-! # The claims on the rate, from the steps -/
noncomputable section
namespace RobustTables.Rate
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm
open MoulinCores (bits)
open MoulinTables.Honest (bits_pos bits_nat)
open scoped ENNReal
namespace Join
variable {p : Profile} {X : Firm p} {Q β n₁ : ℕ} {B : Books p} {ε : ℝ}

/-! ## Counts -/
theorem count_le {c c' : ℕ → Ending p → ℕ} (h : ∀ y ∈ B.lists, c y.1.positions.length y.2.2 ≤ c' y.1.positions.length y.2.2) : B.count c ≤ B.count c' :=
  List.sum_le_sum h
theorem spent_le_length (n : ℕ) (e : Ending p) : e.spent n ≤ n := by cases e <;> simp [Ending.spent]
theorem spent_le (t : Tidy Q β n₁ B) : B.count Ending.spent ≤ Q := by
  have e := t.split.length_eq
  rw [List.length_append, List.length_flatMap, List.length_map] at e
  have : B.count Ending.spent = (B.lists.map fun y => (taken y).length).sum :=
    congrArg List.sum (List.map_congr_left fun y _ => by simp [taken, spent_le_length])
  have := t.cap
  omega
theorem tested_le (t : Tidy Q β n₁ B) : B.count Ending.tested ≤ Q :=
  (count_le fun y _ => by cases y.2.2 <;> simp [Ending.spent, Ending.tested]).trans (spent_le t)
theorem blank_le (t : Tidy Q β n₁ B) : B.count Ending.blank ≤ Q := (count_le fun y hy => by
  have := (t.sizes y hy).1
  cases y.2.2 <;> simp [Ending.spent, Ending.blank, this]).trans (spent_le t)
/-- The books under the least of the cap and `β n`. -/
theorem tidy_at {n : ℕ} (t : Tidy Q β n₁ B) (h : B.given.length + β * failed B ≤ β * n) : Tidy (min Q (β * n)) β n₁ B :=
  { t with cap := le_min t.cap (le_self_add.trans h) }
theorem ledger_at {n : ℕ} {C : Finset p.Party} {K : Book p} (l : Ledger C Q β B K) (h : B.given.length + β * failed B ≤ β * n) : Ledger C (min Q (β * n)) β B K :=
  { l with cap := le_min l.cap (by
      obtain ⟨D, d, all⟩ := l.dropped
      have sub : K.committed ⊆ ↑((B.given.map (·.attempt)).toFinset ∪ D) := fun a ha => by simpa only [mem_coe, mem_union, List.mem_toFinset] using all a ha
      have a := (Set.ncard_le_ncard sub (finite_toSet _)).trans_eq (Set.ncard_coe_finset _)
      have b := (List.toFinset_card_le (B.given.map (·.attempt))).trans_eq (List.length_map _)
      exact (a.trans (card_union_le ..)).trans ((add_le_add b d).trans h)) }
theorem count_nil (h : B.lists = []) (c) : B.count c = 0 := by simp [Books.count, h]

/-! ## Numbers -/
theorem slip_nonneg (e : 0 ≤ ε) (h' m : ℕ) : 0 ≤ X.slip ε h' m := by unfold slip bits; positivity
theorem eps_nonneg (ok : X.Ok ε) : 0 ≤ ε := (bits_pos _).le.trans ok.salts
theorem drift_nonneg (e : 0 ≤ ε) (h h' m : ℕ) : 0 ≤ X.drift ε h h' m := by
  have := slip_nonneg (X := X) e h' m; have := bits_pos 335
  unfold drift; positivity
theorem bits_370 : bits 370 = bits 335 / 2 ^ 35 := by
  rw [show (370 : ℝ) = (370 : ℕ) by norm_num, show (335 : ℝ) = (335 : ℕ) by norm_num, bits_nat, bits_nat, div_div, ← pow_add]
theorem bits_340 : bits 340 = bits 335 / 2 ^ 5 := by
  rw [show (340 : ℝ) = (340 : ℕ) by norm_num, show (335 : ℝ) = (335 : ℕ) by norm_num, bits_nat, bits_nat, div_div, ← pow_add]
/-- The small terms of the master bound lie under the drift. -/
theorem small_le (e : 0 ≤ ε) (Q h h' m : ℕ) : Q * (ENNReal.ofReal (2 * (X.slip ε h' m + (3 * h' + 34 * m) * ε)) + stale (2 * (h + 40688 * m)) +
    (h + 40688 * m : ℕ) * (18 * .ofReal (bits 340))) ≤ .ofReal (Q * X.drift ε h h' m) := by
  have s := slip_nonneg (X := X) e h' m; have b := bits_pos 335; have := bits_pos 370; have := bits_pos 340
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine mul_le_mul_right ?_ _
  rw [stale, ← ENNReal.ofReal_natCast (h + 40688 * m), ← ENNReal.ofReal_ofNat 18, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hh : 0 ≤ (h : ℝ) * bits 335 := by positivity
  have hm : 0 ≤ (m : ℝ) * bits 335 := by positivity
  rw [drift, bits_370, bits_340]
  push_cast
  nlinarith
/-- Where fresh points cost more than 1, the bound is empty. -/
theorem cap_le (e : 0 ≤ ε) (Q : ℕ) {h m : ℕ} (h' : ℕ) (s : ¬ stale (2 * (h + 40688 * m)) ≤ 1) : (Q : ℝ≥0∞) ≤ .ofReal (Q * X.drift ε h h' m) := by
  refine le_trans ?_ (small_le (X := X) e Q h h' m)
  exact le_mul_of_one_le_right' ((not_le.1 s).le.trans (le_add_right le_add_self))
theorem split_two (Q : ℕ) {x : ℕ} (h : x ≤ Q) : ENNReal.ofReal 0.56 * x + .ofReal 1.44 * Q ≤ 2 * Q := by
  calc _ ≤ ENNReal.ofReal 0.56 * Q + .ofReal 1.44 * Q := by gcongr
    _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
theorem rate_sum (key : Key) (N Q : ℕ) : Q * ((rateGauge p key N).a + (rateGauge p key N).b) ≤ .ofReal 1.44 * Q + Q * stale N := by
  have : ENNReal.ofReal 1.44 = .ofReal 0.44 + 1 := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  rw [this]; simp only [rateGauge]; exact le_of_eq (by ring)
theorem worth_le (w : Worths) (ok : p.Ok) {key : Key} (u : Usable key) (k : KeyTest key.2) (x) : worth p key.2 x ≤ 1 :=
  mean_le_one _ ((w p key.2 ok u.2.1 u.2.2 k).1 x)
theorem share_le : ENNReal.ofReal 0.56 ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)

variable (ma : Master) (ro : RateOk) (wo : Worths) (ti : Tidies) (le : Ledgers) (be : Beneath)
  {C C' : Finset p.Party} {Z : X.Cheats} {ν : Shares → PMF Pair} {key : Key} {next : Books p → Turn p} {n h h' m : ℕ}
  (fine : X.Fine C C' ε) (calls : (together C Z Q next n).Calls h h' m) (sized : X.Sized next β n₁)
include ti fine sized in
theorem tidy_ends (H) : ∀ r ∈ (ends C Z C' Q H ν key next n).support, Tidy (min Q (β * n)) β n₁ r.1.1 := fun r hr =>
  have x := ti p X C C' Z Q ε H ν key next n β n₁ fine.ok sized r hr
  tidy_at x.1 x.2.2.2.2
include ti le fine sized in
theorem ledger_ends (H) : ∀ r ∈ (ends C Z C' Q H ν key next n).support, Ledger C (min Q (β * n)) β r.1.1 r.2.1.2.1.desk.book := fun r hr =>
  ledger_at (le p X C C' Z Q ε H ν key next n β n₁ fine sized r hr) (ti p X C C' Z Q ε H ν key next n β n₁ fine.ok sized r hr).2.2.2.2
include ti fine sized in
theorem tidy_ran : ∀ B ∈ (ran C Z C' Q ν key next n).support, Tidy (min Q (β * n)) β n₁ B :=
  ran_support C Z C' Q ν key next n (tidy_ends ti fine sized)
include ma ro wo ti le fine calls sized in
/-- A count under `L = min Q (β n)`, at the rate 0.56. -/
theorem rated (us : Usable key) {L : ℕ} (hL : L = min Q (β * n)) (c : ℕ → Ending p → ℕ) (hc : ∀ B, Tidy L β n₁ B → B.count c ≤ L) (v : Books p → ℝ≥0∞)
    (hv : ∀ N H B K V, Tidy L β n₁ B → Ledger C L β B K → (∀ y ∈ B.lists, y.2.2.Sound C H key V y.1 y.2.1) → B.events ≤ p.f → (∀ x, worth p key.2 x ≤ 1) →
      ∀ t ∈ (rateGauge p key N).values C L H K V, ENNReal.ofReal 0.56 * B.count c + .ofReal 1.44 * L ≤ t + v B) :
    ENNReal.ofReal 0.56 * meanCount (ran C Z C' Q ν key next n) (·.count c) ≤ mean (ran C Z C' Q ν key next n) v + .ofReal (L * X.drift ε h h' m) := by
  subst hL
  have e := eps_nonneg fine.ok
  by_cases k : KeyTest key.2
  swap
  · have := ran_support C Z C' Q ν key next n (t := fun B => B.lists = []) fun H r hr =>
      (ti p X C C' Z Q ε H ν key next n β n₁ fine.ok sized r hr).2.2.2.1 k
    rw [meanCount, mean_congr _ (g' := fun _ => 0) fun B hB => by rw [count_nil (this B hB), Nat.cast_zero], mean_const, mul_zero]
    exact zero_le
  by_cases s : stale (2 * (h + 40688 * m)) ≤ 1
  swap
  · refine le_add_left (le_trans ?_ (cap_le e _ h' s))
    exact (mul_le_of_le_one_left' share_le).trans (mean_le _ fun B hB => Nat.cast_le.2 (hc B (tidy_ran ti fine sized B hB)))
  have := ma p X C C' Z Q (min Q (β * n)) ε ν key next n h h' m (rateGauge p key (2 * (h + 40688 * m))) (fun B => .ofReal 0.56 * B.count c) v (.ofReal 1.44 * (min Q (β * n) : ℕ)) _ fine calls
    (ro p key _ fine.ok.profile us k s) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)) (rate_sum key _ _) fun H r hr => by
      have t := tidy_ends ti fine sized H r hr
      exact ⟨le_add_right (split_two _ (hc _ t)), fun so => hv _ H _ _ _ t (ledger_ends ti le fine sized H r hr) so.lists so.events
        (worth_le wo fine.ok.profile us k)⟩
  rw [mean_mul] at this
  exact this.trans (add_le_add_right (small_le e _ h h' m) _)
end Join
open Join

theorem testedPass_of (ma : Master) (ro : RateOk) (wo : Worths) (ti : Tidies) (le : Ledgers) (be : Beneath) : TestedPass := by
  intro p X C C' Z Q ε ν key next n h h' m β n₁ fine calls us sized
  have := rated ma ro wo ti le fine calls sized (ν := ν) us rfl Ending.tested (fun _ => tested_le) _ fun N H B K V a b c d e t ht =>
    ((be p C _ β n₁ N H key B K V a b c d).1 e t ht).1
  simpa only [mean_add, mean_mul, mean_const, meanCount] using this

theorem stockLeft_of (ti : Tidies) : StockLeft := fun p X C C' Z Q ν key next n β n₁ σ ε ok sized starts =>
  ran_support C Z C' Q ν key next n fun H r hr => (ti p X C C' Z Q ε H ν key next n β n₁ ok sized r hr).2.1 σ starts

/-- The count of listed attempts, where the passes lie under `s` and a further count. -/
theorem listed_of (ma : Master) (ro : RateOk) (wo : Worths) (ti : Tidies) (le : Ledgers) (be : Beneath) {p : Profile} {X : Firm p} {C C' : Finset p.Party}
    {Z : X.Cheats} {Q : ℕ} {ε : ℝ} {ν : Shares → PMF Pair} {key : Key} {next : Books p → Turn p} {n h h' m β n₁ σ s : ℕ} (fine : X.Fine C C' ε)
    (calls : (together C Z Q next n).Calls h h' m) (us : Usable key) (sized : X.Sized next β n₁) (starts : X.Starts next σ) (c c' : ℕ → Ending p → ℕ)
    (one : ∀ n e, c n e ≤ 1) (sum : ∀ B : Books p, B.count Ending.passed ≤ B.count c + B.count c') (stops : ∀ B l plan, next B = .list l plan → B.count c < s) :
    let μ := ran C Z C' Q ν key next n
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ ENNReal.ofReal (s + 0.44 * (σ + β) + p.f * max (0.44 * β : ℝ) n₁ + (min Q (β * n) : ℕ) * X.drift ε h h' m) +
      meanCount μ (·.count c') + meanCount μ (·.count Ending.skipped) := by
  intro μ
  have := rated ma ro wo ti le fine calls sized (ν := ν) us rfl Ending.spent (fun _ => spent_le) _ fun N H B K V a b c d e t ht =>
    ((be p C _ β n₁ N H key B K V a b c d).1 e t ht).2
  simp only [mean_add, mean_mul, mean_const] at this
  have few := ran_support C Z C' Q ν key next n (t := fun B => B.attempts.length ≤ σ + β ∧ B.count c ≤ s) fun H r hr =>
    let x := ti p X C C' Z Q ε H ν key next n β n₁ fine.ok sized r hr
    ⟨x.2.1 σ starts, x.2.2.1 c one s stops⟩
  have a : mean μ (fun B => (B.count Ending.passed : ℝ≥0∞)) ≤ .ofReal s + meanCount μ (·.count c') := by
    rw [meanCount, add_comm, ← mean_add_const]
    refine mean_mono _ fun B hB => ?_
    rw [ENNReal.ofReal_natCast, ← Nat.cast_add]
    exact Nat.cast_le.2 (by have := sum B; have := (few B hB).2; omega)
  have b : mean μ (fun B => (B.attempts.length : ℝ≥0∞)) ≤ .ofReal (σ + β) :=
    mean_le _ fun B hB => by rw [← Nat.cast_add, ENNReal.ofReal_natCast]; exact Nat.cast_le.2 (few B hB).1
  have d := drift_nonneg (X := X) (eps_nonneg fine.ok) h h' m
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := 0.44) (by norm_num)]
  refine (this.trans (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add a (mul_le_mul_right b _)) _) _) _)).trans_eq ?_
  simp only [meanCount]; ring
theorem count_add {p : Profile} (B : Books p) (c c' : ℕ → Ending p → ℕ) : B.count (fun n e => c n e + c' n e) = B.count c + B.count c' := List.sum_map_add
theorem listedAttempts_of (ma : Master) (ro : RateOk) (wo : Worths) (ti : Tidies) (le : Ledgers) (be : Beneath) : ListedAttempts := by
  intro p X C C' Z Q ε ν key next n h h' m β n₁ σ s fine calls us sized starts stops μ
  have := listed_of ma ro wo ti le be (ν := ν) fine calls us sized starts Ending.passed (fun _ _ => 0) (fun _ e => by cases e <;> simp [Ending.passed])
    (fun _ => Nat.le_add_right ..) stops
  simpa [meanCount, Books.count, mean_const, μ] using this
theorem listedSigned_of (ma : Master) (ro : RateOk) (wo : Worths) (ti : Tidies) (le : Ledgers) (be : Beneath) : ListedSigned :=
  fun p X C C' Z Q ε ν key next n h h' m β n₁ σ s fine calls us sized starts stops =>
    listed_of ma ro wo ti le be fine calls us sized starts Ending.wins Ending.misses (fun _ e => by cases e <;> simp [Ending.wins])
      (fun B => (count_le fun y _ => by cases y.2.2 <;> simp [Ending.passed, Ending.wins, Ending.misses]).trans_eq (count_add B ..)) stops
theorem skippedFew_of (ti : Tidies) : SkippedFew := fun p X C C' Z Q ν key next n β n₁ ε ok sized =>
  ran_support C Z C' Q ν key next n fun H r hr => by
    have t := (ti p X C C' Z Q ε H ν key next n β n₁ ok sized r hr).1
    refine (count_le (c' := fun n e => n₁ * e.blank n) fun y hy => ?_).trans_eq (List.sum_map_mul_left ..)
    have := (t.sizes y hy).2.1.trans (min_le_left ..)
    cases y.2.2 <;> simp [Ending.skipped, Ending.blank]
    omega

theorem fewBlank_of (ma : Master) (bo : BlankOk) (ti : Tidies) (le : Ledgers) (be : Beneath) : FewBlank := by
  intro p X C C' Z Q ε ν key next n h h' m β n₁ fine calls sp sized μ
  have e := eps_nonneg fine.ok
  by_cases s : stale (2 * (h + 40688 * m)) ≤ 1
  swap
  · exact le_add_left (le_trans (mean_le _ fun B hB => Nat.cast_le.2 (blank_le (tidy_ran ti fine sized B hB))) (cap_le e _ h' s))
  set b := min 1 (ENNReal.ofReal (n₁ * (1 - challengeShare) ^ 16)) with hb
  have b1 : b ≤ 1 := min_le_left _ _
  have := ma p X C C' Z Q (min Q (β * n)) ε ν key next n h h' m (blankGauge p key n₁ (2 * (h + 40688 * m))) (fun B => B.count Ending.blank) (fun B => b * B.lists.length) (b * (min Q (β * n) : ℕ)) (stale (2 * (h + 40688 * m)))
    fine calls (bo p key n₁ _ fine.ok.profile sp s) (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top b1) (ENNReal.natCast_ne_top _))
    (le_of_eq (by simp only [blankGauge, ← hb]; ring)) fun H r hr => by
      have t := tidy_ends ti fine sized H r hr
      refine ⟨le_add_right ?_, fun so => (be p C _ β n₁ _ H key _ _ _ t (ledger_ends ti le fine sized H r hr) so.lists so.events).2⟩
      rw [two_mul]
      exact add_le_add (Nat.cast_le.2 (blank_le t)) (mul_le_of_le_one_left' b1)
  rw [mean_mul] at this
  exact this.trans (add_le_add (mul_le_mul_left (min_le_right _ _) _) (small_le e _ h h' m))

theorem testedPassDrawn_of (tp : TestedPass) (ti : Tidies) : TestedPassDrawn := by
  intro p X C C' Z Q ε ν next n h h' m β n₁ fine all μ
  have d := drift_nonneg (X := X) (eps_nonneg fine.ok) h h' m
  have bad : mean (ideal Stock.key) (fun k => ind (¬ Spread k.1.2)) ≤ .ofReal (bits 300) := by
    have := mostSpread
    rw [MostSpread, ← mean_ind] at this
    simp only [ideal, mean_bind', mean_pure', mean_const]
    rw [mean_unif_prod]
    simpa only [mean_const] using this
  have short : ∀ k ∈ (ideal Stock.key).support, size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4 := fun k hk => by
    obtain ⟨a, -, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
    obtain ⟨s, hs, hk⟩ := (PMF.mem_support_bind_iff ..).1 hk
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hk
    exact Stock.key_short hs
  rw [mul_add ((min Q (β * n) : ℕ) : ℝ), ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg _) (bits_pos _).le), ← add_assoc,
    ENNReal.ofReal_mul (q := bits 300) (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  refine le_trans ?_ (add_le_add_right (mul_le_mul_right bad _) _)
  simp only [meanCount, μ, mean_bind]
  rw [← mean_mul, ← mean_mul, ← mean_const (ideal Stock.key) (p.f * max β n₁ : ℝ≥0∞), ← mean_add, ← mean_add, ← mean_mul, ← mean_add, ← mean_add_const, ← mean_add]
  refine mean_mono _ fun k hk => ?_
  by_cases s : Spread k.1.2
  · exact le_add_right (tp p X C C' (Z k) Q ε ν k (next k) n h h' m β n₁ fine (all k).1 ⟨s, short k hk⟩ (all k).2)
  · rw [ind_pos s, mul_one]
    exact le_add_left ((mul_le_of_le_one_left' share_le).trans (mean_le _ fun B hB => Nat.cast_le.2 (tested_le (tidy_ran ti fine (all k).2 B hB))))

end RobustTables.Rate
