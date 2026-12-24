import RobustTables.Witness.VerifiedCaps
import RobustTables.Witness.RateRun
import RobustTables.Proof.Rate.JoinClaims
import RobustTables.Proof.Rate.Tidy

/-! # Signatures but for hints, read on the rows

The rule has lists of three positions, the key loses at most 0.03 of the rate, and the sampler costs a factor of at most 1.001 for all holders. The counts of calls are those of the other
witnesses on the rows. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables Finset Function Classical Firm Silent Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

namespace Rows
/-- The number that is added at the end of a run does not change the books. -/
theorem books_eq (C : Finset p.Party) (Z : X.Cheats) (C' : Finset p.Party) (Q ν key next n) :
    (ranVerified C Z C' Q ν key next n).map (·.1) = ran C Z C' Q ν key next n := ext_mean fun φ => by
  rw [mean_map, ranVerified, ran, law_eq_lazy, law_eq_lazy, lazy_seq, lazy_map, lazy_one]
  exact mean_congr _ fun r _ => (lazy_map ..).trans (mean_const _ (φ r.1.1.1))
/-- Each batch of 36 attempts gives 35 or ends with an event. -/
theorem session_tries (h : Laid X) {next : Books p → Turn p} (one : ∀ B b a, next B = .batch b a → a = 1) (key : Public) (Q n : ℕ) :
    Holds free (fun B => 35 * B.tries ≤ 36 * B.given.length + 1260 * B.events ∧ B.events ≤ n) (session (X := X) key Q next n {}) := by
  rw [← Nat.zero_add n]
  refine (Nat.zero_add n).symm ▸ session_keeps h (I := fun t B => 35 * B.tries ≤ 36 * B.given.length + 1260 * B.events ∧ B.events ≤ t)
    (fun t B _ i => ⟨i.1, i.2.trans (Nat.le_succ _)⟩) (fun t B b size r e a i hr => ?_) (fun t B l plan r e a i => ?_) key n (t := 0) ⟨le_rfl, le_rfl⟩
  · obtain rfl := one B b size e
    have len : (X.attempts b).length = 36 := by simp [h.attempts]
    obtain ⟨a₁, a₂⟩ := i
    rcases r with y | x
    · exact ⟨show 35 * (B.tries + _) ≤ 36 * B.given.length + 1260 * (B.events + 1) by omega, Nat.succ_le_succ a₂⟩
    · obtain ⟨K, sub, one, y⟩ := hr x rfl
      have := (length_gives h sub one y).2.2
      refine ⟨show 35 * (B.tries + _) ≤ 36 * (x ++ B.given).length + 1260 * B.events from ?_, a₂.trans (Nat.le_succ _)⟩
      rw [List.length_append]; omega
  · have ⟨b₁, b₂, b₃, b₄⟩ : (B.afterList l r).tries = B.tries ∧ (B.afterList l r).given = B.given ∧ B.events ≤ (B.afterList l r).events ∧
        (B.afterList l r).events ≤ B.events + 1 := by
      cases r <;> first | exact ⟨rfl, rfl, le_rfl, Nat.le_succ _⟩ | exact ⟨rfl, rfl, Nat.le_succ _, le_rfl⟩
    rw [b₁, b₂]; omega
/-- The attempts that batches have given are spent or in stock, and each list spends one or more. -/
theorem given_eq {Q β n₁ : ℕ} {B : Books p} (t : Rate.Tidy Q β n₁ B) :
    B.given.length = B.count Ending.spent + B.attempts.length ∧ B.lists.length ≤ B.count Ending.spent := by
  have e := t.split.length_eq
  rw [List.length_append, List.length_flatMap, List.length_map, List.length_map] at e
  have s : B.count Ending.spent = (B.lists.map fun y => (Rate.taken y).length).sum :=
    congrArg List.sum (List.map_congr_left fun y _ => by simp [Rate.taken, Rate.Join.spent_le_length])
  refine ⟨by omega, le_trans (le_of_eq ?_) (Rate.Join.count_le (c := fun _ _ => 1) fun y hy => ?_)⟩
  · simp [Books.count]
  · have := (t.sizes y hy).1
    cases y.2.2 <;> simp [Ending.spent, this]
theorem tiny {n : ℕ} (hn : n ≤ 2 ^ 30) : (n : ℝ≥0∞) * .ofReal (bits 61) ≤ .ofReal 0.001 := by
  have a := Rows.bits_nat 61
  push_cast at a
  have n' : (n : ℝ) ≤ 2 ^ 30 := by exact_mod_cast hn
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul n.cast_nonneg]
  exact ENNReal.ofReal_le_ofReal (by rw [a]; nlinarith)
end Rows

variable (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
  {Q : ℕ} (hQ : Q ≤ 2 ^ 65) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) {ν : Shares → PMF Pair} {key : Key}
section
variable {next : Books p → Turn p} (calls : (together C Z Q next n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61)) (one : ∀ B b a, next B = .batch b a → a = 1)
include h hf fine hn calls one
/-- The mean number of events. -/
theorem Rows.events_le (hP : Progress) : meanCount (ran C Z C' Q ν key next n) (·.events) ≤ .ofReal 8.001 := by
  have slip := ((slip_numbers h.laid.field hf (2 ^ 61) (2 ^ 61)).1 (by norm_num)).2.1 le_rfl
  have rare := ran_rare (fun B : Books p => ¬ B.events ≤ p.f) (δ := .ofReal (bits 61)) (C := C) (C' := C') (Z := Z) (Q := Q) (n := n) (ν := ν) (key := key)
    (next := next) fun H => by
      have unsound := (hP p X C C' Z Q _ H ν key _ n _ _ _ fine calls).trans (ENNReal.ofReal_le_ofReal slip.le)
      rw [← mean_ind] at unsound
      exact (mean_ind_mono _ fun r _ bad sound => bad sound.events).trans unsound
  have all := ran_holds ⟨le_rfl, Nat.zero_le _⟩ (fun c => session_tries h.laid one c Q n) C C' Z ν key
  calc _ ≤ mean (ran C Z C' Q ν key next n) fun B => n * ind (¬ B.events ≤ p.f) + 8 := mean_mono _ fun B hB => by
        by_cases g : B.events ≤ p.f
        · exact le_add_left (by exact_mod_cast g.trans hf)
        · rw [ind_pos g, mul_one]; exact le_add_right (Nat.cast_le.2 (all B hB).2)
    _ ≤ .ofReal 0.001 + 8 := by rw [mean_add_const, mean_mul]; exact add_le_add_left ((mul_le_mul_right rare _).trans (tiny hn)) _
    _ = _ := by rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
include hQ in
/-- The count for any rule that audits one attempt of a batch and leaves at most 37 in stock, at a price `t` of wide noise. -/
theorem Rows.spent_gives (hP : Progress) (hV : VerifiedOften) (hk : Usable key) (near : lowMiss key ≤ 0.03) {F : ℝ} (narrow : X.Capped ν F) (hF : F ^ p.N ≤ 1.001)
    {n₁ : ℕ} (n16 : n₁ ≤ 16) (sized : X.Sized next 35 n₁) (audited : X.Audited next 35 36)
    (left : ∀ B ∈ (ran C Z C' Q ν key next n).support, B.attempts.length ≤ 37) {t r c : ℝ} (loss : wideLoss p ≤ t) (r0 : 0 ≤ r) (hr : r ≤ 0.53 - 1.03 * t)
    (hc : 430 + 327 * t ≤ c) : let μ := ran C Z C' Q ν key next n
    ENNReal.ofReal r * meanCount μ (·.count Ending.spent) ≤
      mean (ranVerified C Z C' Q ν key next n) (·.2) + meanCount μ (·.count Ending.skipped) + .ofReal c := by
  intro μ
  have w0 : 0 ≤ wideLoss p := le_trans (by norm_num) (wideLoss_mem p).1
  have t0 : 0 ≤ t := w0.trans loss
  have c0 : 0 ≤ c := by linarith
  obtain ⟨luck, foul⟩ := foul_numbers h.laid.field hf (L := 0) (R := 0) (h' := 0) (m := 0) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
  have main := (hV p X C C' Z Q _ 35 F ν key _ n _ _ _ 35 n₁ 36 fine calls hk sized narrow luck (by norm_num) audited).2
  rw [books_eq] at main
  have m0 : 0 ≤ lowMiss key := ENNReal.toReal_nonneg
  have f8 : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have drift := cap_drift h.laid.field hf (Q := Q) hn
  have rest := levy_le ((Nat.sub_le Q (35 * n)).trans hQ) (h' := 2 ^ 61) (m := 2 ^ 61) (by norm_num) (by norm_num)
  have tidy := Rate.Join.tidy_ran Rate.tidies fine sized (Z := Z) (Q := Q) (ν := ν) (key := key) (n := n)
  have all := ran_holds ⟨le_rfl, Nat.zero_le _⟩ (fun c => session_tries h.laid one c Q n) C C' Z ν key
  have s₁ : meanCount μ (·.attempts.length) ≤ 37 := mean_le _ fun B hB => by exact_mod_cast left B hB
  have s₂ : 35 * meanCount μ (·.tries) ≤ 36 * meanCount μ (·.count Ending.spent) + 1260 * meanCount μ (·.events) + 1332 := by
    simp only [meanCount]
    rw [← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_add_const]
    refine mean_mono _ fun B hB => ?_
    have a := (all B hB).1; have b := (given_eq (tidy B hB)).1; have c := left B hB
    exact_mod_cast (by omega : 35 * B.tries ≤ 36 * B.count Ending.spent + 1260 * B.events + 1332)
  have s₃ := events_le h hf fine hn calls one hP (ν := ν) (key := key)
  have s₄ : meanCount μ (·.count Ending.spent) ≤ Q := mean_le _ fun B hB => Nat.cast_le.2 ((Rate.Join.spent_le (tidy B hB)).trans (min_le_left ..))
  have wide : wideLoss p * F ^ p.N ≤ 1.001 * t := by linarith [mul_le_mul_of_nonneg_left hF w0]
  generalize wideLoss p * F ^ p.N = z at main wide
  replace main : ENNReal.ofReal 0.53 * meanCount μ (·.count Ending.spent) ≤ mean (ranVerified C Z C' Q ν key next n) (·.2) +
      .ofReal (1.001 * t) * meanCount μ (·.tries) + .ofReal 280.41 + .ofReal 0.47 * 37 + .ofReal 131.6 + meanCount μ (·.count Ending.skipped) := by
    refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _).trans (main.trans ?_)
    gcongr
    · simp only [Nat.cast_zero, zero_mul, add_zero] at foul; linarith
    · linarith
    · have : max ((1 - (0.56 - lowMiss key)) * (35 : ℕ)) (n₁ : ℝ) ≤ 16.45 :=
        max_le (by push_cast; linarith) ((Nat.cast_le.2 n16).trans (by norm_num))
      exact (mul_le_mul f8 this (le_max_of_le_right n₁.cast_nonneg) (by norm_num)).trans (by norm_num)
  generalize meanCount μ (·.count Ending.spent) = S, meanCount μ (·.tries) = T, meanCount μ (·.count Ending.skipped) = K,
    meanCount (ran C Z C' Q ν key next n) (·.events) = E, mean (ranVerified C Z C' Q ν key next n) (·.2) = V at *
  cases V with | top => simp | coe V =>
  cases K with | top => simp | coe K =>
  lift S to NNReal using ne_top_of_le_ne_top (ENNReal.natCast_ne_top Q) s₄
  lift E to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top s₃
  lift T to NNReal using fun e => by
    rw [e, ENNReal.mul_top (by norm_num), top_le_iff] at s₂
    exact absurd s₂ (by finiteness)
  have real {a b : ℝ≥0∞} (hb : b ≠ ⊤) (e : a ≤ b) := ENNReal.toReal_mono hb e
  replace s₂ := real (by finiteness) s₂
  replace s₃ := real (by finiteness) s₃
  replace main := real (by finiteness) main
  refine (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).1 ?_
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat]
    at s₂ s₃ main ⊢
  linarith [mul_le_mul_of_nonneg_left (show 35 * (T : ℝ) ≤ 36 * S + 11414 by linarith) t0, mul_le_mul_of_nonneg_right hr S.coe_nonneg, mul_nonneg t0 S.coe_nonneg]
end
include h hf fine hZ hQ hn
/-- **About two listed attempts give one signature but for hints,** beside lists with no pick. At the price 0.026 of wide noise the rate is 0.503, and cheaters take at most 440 from the
mean. By the proved share of admitted challenges alone, the skipped attempts can take all of this. -/
theorem verified_numbers_of (hP : Progress) (hV : VerifiedOften) (hk : Usable key) (near : lowMiss key ≤ 0.03) {F : ℝ} (narrow : X.Capped ν F) (hF : F ^ p.N ≤ 1.001)
    {t r c : ℝ} (loss : wideLoss p ≤ t) (r0 : 0 ≤ r) (hr : r ≤ 0.53 - 1.03 * t) (hc : 430 + 327 * t ≤ c) : let μ := ran C Z C' Q ν key (rule X 1 msg) n
    ENNReal.ofReal r * meanCount μ (·.count Ending.spent) ≤
      mean (ranVerified C Z C' Q ν key (rule X 1 msg) n) (·.2) + meanCount μ (·.count Ending.skipped) + .ofReal c :=
  spent_gives h hf fine hQ hn (progress_met h hf C ((card_le_card fine.sub).trans fine.card.le) Z hZ Q 1 msg hn).2.1
    (fun B b a e => (rule_batches h.laid msg B b a e).2.1) hP hV hk near narrow hF (by norm_num) (rule_sized h.laid 1 msg) (rule_audited h.laid 1 msg)
    (fun B hB => (stock_small h.laid h.ok (fun _ => .inl rfl) C C' Z Q ν key n B hB).1) loss r0 hr hc
/-- **The mean number of such signatures grows with the number of steps,** if the share of admitted challenges is 0.6 or more, as programs show. The proved share of 0.135 does not give this. -/
theorem verified_grow_of (hP : Progress) (hV : VerifiedOften) (hB : FewBlank) (cap : 36 * n ≤ Q) (ht : KeyTest key.2) (hk : Usable key) (near : lowMiss key ≤ 0.03)
    {F : ℝ} (narrow : X.Capped ν F) (hF : F ^ p.N ≤ 1.001) (loss : wideLoss p ≤ 0.026) (share : 0.6 ≤ challengeShare) :
    ENNReal.ofReal (0.251 * n - 443) ≤ mean (ranVerified C Z C' Q ν key (rule X 1 msg) n) (·.2) := by
  have main := verified_numbers_of h hf fine hZ hQ msg hn hP hV hk near narrow hF loss (r := 0.503) (c := 440) (by norm_num) (by norm_num) (by norm_num)
  have rare := lists_run_of h hf fine hZ msg hn cap ν ht hP le_rfl (by norm_num)
  obtain ⟨blank, -⟩ := blank_numbers_of (Q := Q) h hf fine hZ msg hn ν hB hk.1 share
  have all := ran_holds (P := fun B => B.lists.length ≤ n ∧ B.count Ending.skipped ≤ 3 * B.count Ending.blank) ⟨Nat.zero_le _, Nat.zero_le _⟩
    (fun c => (session_busy h.laid h.ok le_rfl (by norm_num) msg c Q n).mono fun B i => ⟨i.few, i.skipped⟩) C C' Z ν key
  have tidy := Rate.Join.tidy_ran Rate.tidies fine (rule_sized h.laid 1 msg) (Z := Z) (Q := Q) (ν := ν) (key := key) (n := n)
  dsimp only at main blank
  set μ := ran C Z C' Q ν key (rule X 1 msg) n
  rw [← mean_ind] at rare
  have s₁ : (n : ℝ≥0∞) ≤ 2 * meanCount μ (·.lists.length) + 9 + .ofReal 0.001 := by
    refine le_trans ?_ (add_le_add_right ((mul_le_mul_right rare _).trans (tiny hn)) _)
    rw [meanCount, ← mean_mul, ← mean_add_const, ← mean_mul, ← mean_add]
    refine le_mean _ fun B _ => ?_
    by_cases g : Halved n B
    · exact le_add_right (by exact_mod_cast (by have := g.1; omega : n ≤ 2 * B.lists.length + 9))
    · rw [ind_pos g, mul_one]; exact le_add_self
  have s₂ : meanCount μ (·.lists.length) ≤ meanCount μ (·.count Ending.spent) := mean_mono _ fun B hB => Nat.cast_le.2 (given_eq (tidy B hB)).2
  have s₃ : meanCount μ (·.count Ending.skipped) ≤ 3 * meanCount μ (·.count Ending.blank) := by
    rw [meanCount, meanCount, ← mean_mul]; exact mean_mono _ fun B hB => by exact_mod_cast (all B hB).2
  have s₄ : meanCount μ (·.lists.length) ≤ n := mean_le _ fun B hB => Nat.cast_le.2 (all B hB).1
  replace blank := blank.trans (add_le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (show _ ≤ 0.00001 by rw [max_eq_left (by norm_num)]; norm_num)) _) _)
  replace main := ((mul_le_mul_right s₂ _).trans main).trans (add_le_add_left (add_le_add_right (s₃.trans (mul_le_mul_right blank _)) _) _)
  generalize meanCount μ (·.lists.length) = L, mean (ranVerified C Z C' Q ν key (rule X 1 msg) n) (·.2) = V at *
  cases V with | top => exact le_top | coe V =>
  lift L to NNReal using ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) s₄
  have real {a b : ℝ≥0∞} (hb : b ≠ ⊤) (e : a ≤ b) := ENNReal.toReal_mono hb e
  replace s₁ := real (by finiteness) s₁
  replace main := real (by finiteness) main
  refine ENNReal.ofReal_le_of_le_toReal ?_
  simp (disch := first | finiteness | positivity) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] at s₁ main ⊢
  linarith [L.coe_nonneg]

end RobustTables.Witness
