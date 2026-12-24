import MoulinCores.Proof.Rate.AtKey
import MoulinCores.Proof.Honest.Run
import Common.OracleGames.Proof.WholeTop
import Common.Tools.Encoding
import Common.Tools.Norm

/-! # The rate from key generation on, with the hash as a random oracle -/
noncomputable section
namespace MoulinCores.Rate
open Common Common.KeyOnly Function Classical Honest
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {N : Counts}

/-- If all tests pass on the values in the vault, the honest run gives a signature. -/
def RunWins : Prop := ∀ (p : Profile) (H : Bytes → Out) (key : Key) (N : Counts) (v : Choices p) (msg : Bytes), Runs key N v →
  mean (lawWith (Vault.answer key) (prepare v) {}) (fun r => ind (Wins H key msg r.2)) ≤
    mean (honestRun H key N v msg) fun r => ind (r.1.1 ≠ none)
theorem valid_of_formed {H : Bytes → Out} {k : Public} {msg : Bytes} {w : High} {z : Vec 5 Fq} (h : Formed k (challengeAt H k.pk msg w) w z) :
    Valid H k.pk msg (signature k (commitment H k.pk msg w) (challengeAt H k.pk msg w) w z) := by
  set σ := signature k (commitment H k.pk msg w) (challengeAt H k.pk msg w) w z with hσ
  have hv := verify_fixed (Q := Bytes) (R := fun _ => Out) H k.pk msg σ
  have hw : w1At k.pk σ (H σ.ct) = w := by
    have e := h.2.1
    simp only [signature, challengeAt] at e
    exact (w1At_signature k (commitment H k.pk msg w) (H (commitment H k.pk msg w)) w z).trans e
  have hz : size (centred σ.z) < 524288 - 196 := h.1
  have hh : weight σ.h ≤ 55 := h.2.2
  rw [hw] at hv
  unfold Valid accepts
  rw [hv]
  exact congrArg Prog.ret (eq_true ⟨⟨hz, rfl⟩, hh⟩)
theorem runWins : RunWins := by
  intro p H key N v msg runs
  obtain ⟨tail, e, h⟩ := run_law runs H msg
  rw [e, mean_bind]
  refine mean_mono _ fun r _ => le_mean _ fun x hx => ind_mono fun w => ?_
  rw [(h _ x hx).2.2 ⟨w.1, w.2.1, w.2.2.1, valid_of_formed w.2.2.2⟩]
  simp
/-- The chances of the verdict and of the window, and the price of the step from the blind vault. -/
def ahead (p : Profile) : ℝ≥0∞ := .ofReal (1023 / 1024) * (.ofReal (leastPass p) * .ofReal 0.2882)
theorem ahead_le : ahead p ≤ 1 := mul_le_one' (ENNReal.ofReal_le_one.2 (by norm_num))
  (mul_le_one' (ENNReal.ofReal_le_one.2 (by unfold leastPass; split_ifs <;> norm_num)) (ENNReal.ofReal_le_one.2 (by norm_num)))

theorem atKey (shows : Shows) (format : FormatFails) (window : WindowShare) (run : RunWins) (v : Choices p) (rows : Rows p) {key : Key}
    (runs : Runs key N v) (hb : ∑ j ∈ crew v, v.points.base j = 0) (good : GoodKey key) (fine : Fine key.1.2) (H : Bytes → Out) (msg : Bytes) :
    mean (unif High) (fun w => ahead p * (ind (Admitted (challengeAt H key.pub.pk msg w)) * margin p key.pub.2 (challengeAt H key.pub.pk msg w))) ≤
      mean (honestRun H key N v msg) (fun r => ind (r.1.1 ≠ none)) + 1 / 2 ^ 60 := by
  have a := trial_blind (N := ⟨1, 1⟩) v format runs.1 rows le_rfl le_rfl runs.2.2.2.1 hb H (k := key.pub) fine msg (leastPass_le rows)
  have b := trial_true (N := ⟨1, 1⟩) v runs.1 le_rfl le_rfl runs.2.2.2.1 H key msg
  have c := true_of_blind shows runs.1 good (trial v H key.pub msg)
  have d := mean_ind_add_not (lawWith (Vault.answer key) (prepare v) {}) fun r => Wins H key msg r.2
  refine le_trans ?_ (add_le_add_left (run p H key N v msg runs) _)
  refine ENNReal.le_of_add_le_add_right (mean_ind_ne_top (lawWith (Vault.answer key) (prepare v) {}) fun r => ¬ Wins H key msg r.2) ?_
  rw [add_right_comm, d]
  refine le_trans (add_le_add ?_ b) c
  rw [mean_mul, ahead, mul_assoc, mul_assoc]
  exact mul_le_mul_right ((mul_le_mul_right (mul_le_mul_left (window p rows.1) _) _).trans a) _

/-! ## The random oracle -/
/-- A bound at each function holds for the random oracle. -/
theorem lazy_le_of_fixed {Z α β : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β)
    (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (ε : ℝ≥0∞) (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F' + ε) :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' + ε := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  refine (MeasureTheory.lintegral_mono h).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
theorem law_le_of_fixed {α β : Type} (c : P α) (c' : P β) (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (ε : ℝ≥0∞)
    (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F' + ε) : mean (law c fun _ => none) F ≤ mean (law c' fun _ => none) F' + ε := by
  rw [law_eq_lazy, law_eq_lazy]; exact lazy_le_of_fixed _ c c' F F' ε h
theorem two_over_card : ((2 : ℕ) : ℝ≥0∞) / Fintype.card High ≤ 1 / 2 ^ 60 := by
  have c : 2 ^ 60 * 2 ≤ Fintype.card High := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; decide +kernel
  have c' : (2 ^ 60 * (2 : ℕ) : ℝ≥0∞) ≤ Fintype.card High := by exact_mod_cast c
  refine ENNReal.div_le_of_le_mul (le_trans (le_of_eq ?_) (mul_le_mul_right c' _))
  rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
/-- The challenge at a uniform `w₁`. -/
def chosen (mu : Bytes) : P Chal :=
  .draw (unif High) fun w => .ask (mu ++ w1Encode w) fun o => .ask (take 48 o) fun o' => .ret (sampleInBall o')
def chosenFor (pk : PK) (msg : Bytes) : P Chal := .ask pk.encode fun o => .ask (take 64 o ++ msg) fun o' => chosen (take 64 o')
theorem fixed_chosenFor (g : Bytes → Out) (pk : PK) (msg : Bytes) (φ : Chal → ℝ≥0∞) :
    mean (fixed g (chosenFor pk msg)) φ = mean (unif High) fun w => φ (challengeAt g pk msg w) := by
  simp only [chosenFor, chosen, fixed, mean_bind, mean_pure, challengeAt, commitment]
theorem law_fresh {α : Type} {x : Bytes} {T : Bytes → Option Out} (h : T x = none) (k : Out → P α) :
    law (.ask x k) T = (unif Out).bind fun o => law (k o) (update T x (some o)) := by rw [law, h]
theorem chosen_fresh {mu a b : Bytes} (hm : mu.length = 64) (ha : 64 ≤ a.length) (hb : 64 ≤ b.length) {T : Bytes → Option Out}
    (hT : ∀ x, x ≠ a → x ≠ b → T x = none) {φ : Chal → ℝ≥0∞} (h1 : ∀ c, φ c ≤ 1) :
    mean ballLaw φ ≤ mean (law (chosen mu) T) φ + 1 / 2 ^ 60 := by
  let S : Set High := {w | mu ++ w1Encode w = a} ∪ {w | mu ++ w1Encode w = b}
  have one (x : Bytes) : {w : High | mu ++ w1Encode w = x}.encard ≤ 1 :=
    Set.encard_le_one_iff.2 fun w w' e e' => (commitment_inj (e.trans e'.symm)).2
  have few := mean_unif_set S 2 ((Set.encard_union_le ..).trans (add_le_add (one a) (one b)))
  rw [← mean_const (unif High) (mean ballLaw φ)]
  refine (mean_le_add_bad (B := (· ∈ S)) (g' := fun w => mean (law (.ask (mu ++ w1Encode w) fun o => .ask (take 48 o) fun o' =>
      .ret (sampleInBall o')) T) φ) _
    (fun _ => mean_le_one _ h1) fun w _ hw => le_of_eq ?_).trans (add_le_add (mean_bind ..).ge (few.trans two_over_card))
  · simp only [S, Set.mem_union, Set.mem_setOf_eq, not_or] at hw
    refine Eq.symm ((congrArg (mean · φ) (law_fresh (hT _ hw.1 hw.2) _)).trans ?_)
    rw [mean_bind, ← mean_const (unif Out) (mean ballLaw φ)]
    refine mean_congr _ fun o _ => (congrArg (mean · φ) (law_fresh ?_ _)).trans ?_
    · have l := length_take48 o
      rw [update_of_ne fun e => by have := congrArg List.length e; simp [l, hm, length_w1Encode] at this]
      exact hT _ (fun e => by rw [← e] at ha; omega) fun e => by rw [← e] at hb; omega
    · rw [mean_bind, ballLaw, mean_map']
      simp only [law, mean_pure]
theorem digest_chosen (pk : PK) (msg : Bytes) {φ : Chal → ℝ≥0∞} (h1 : ∀ c, φ c ≤ 1) :
    mean ballLaw φ ≤ mean (law (chosenFor pk msg) fun _ => none) φ + 1 / 2 ^ 60 := by
  suffices ∀ k : Bytes, 64 ≤ k.length → mean ballLaw φ ≤ mean (law (.ask k fun o => .ask (take 64 o ++ msg) fun o' =>
    chosen (take 64 o')) fun _ => none) φ + 1 / 2 ^ 60 from this _ (by rw [PK.length_encode]; norm_num)
  intro k a
  refine le_of_le_of_eq ?_ (congrArg (mean · φ + 1 / 2 ^ 60) (law_fresh (x := k) rfl _).symm)
  simp only [mean_bind]
  rw [← mean_add_const]
  refine le_mean _ fun o _ => ?_
  have b : 64 ≤ (take 64 o ++ msg).length := by simp [length_take64]
  rw [law]
  split
  · exact chosen_fresh (length_take64 _) a b (fun x e _ => update_of_ne e ..) h1
  · rw [mean_bind, ← mean_add_const]
    exact le_mean _ fun o' _ => chosen_fresh (length_take64 _) a b (fun x e e' => by rw [update_of_ne e', update_of_ne e]) h1

theorem atKey_random (shows : Shows) (format : FormatFails) (window : WindowShare) (run : RunWins) (v : Choices p) (rows : Rows p) {key : Key}
    (runs : Runs key N v) (hb : ∑ j ∈ crew v, v.points.base j = 0) (good : GoodKey key) (fine : Fine key.1.2) (msg : Bytes) :
    mean ballLaw (fun c => ahead p * (ind (Admitted c) * margin p key.pub.2 c)) ≤
      mean (law ((around ∅ N (coordinate v msg)).serve (keeper key) {}) fun _ => none) (fun r => ind (r.1.1 ≠ none)) + 1 / 2 ^ 60 + 1 / 2 ^ 60 := by
  refine (digest_chosen key.pub.pk msg fun _ => mul_le_one' ahead_le (mul_le_one' (ind_le_one _) (margin_le ..))).trans (add_le_add_left ?_ _)
  refine law_le_of_fixed _ _ _ _ _ fun g => ?_
  rw [fixed_chosenFor]
  exact atKey shows format window run v rows runs hb good fine g msg

/-! ## The mean over the key -/
/-- The bound of `MeanFailing`. -/
def failCap (p : Profile) : ℝ := if p.T = 17 then 0.39 else 0.6
theorem margin_mean (fails : MeanFailing) (ok : p.Ok) (rows : Rows p) {c : Chal} (fit : Fit c) :
    .ofReal (1 - failCap p) ≤ mean (unif (Vec 6 Fq)) fun t => margin p t c := by
  have cap : 0 ≤ failCap p := by unfold failCap; split_ifs <;> norm_num
  rw [ENNReal.ofReal_sub _ cap, ENNReal.ofReal_one, tsub_le_iff_right]
  refine le_trans (le_of_eq ?_) (add_le_add_right (fails p c ok rows fit) _)
  rw [← mean_add, ← mean_const (unif (Vec 6 Fq)) 1]
  refine mean_congr _ fun t _ => ?_
  rw [margin, ← mean_add]
  exact ((mean_congr _ fun d _ => tsub_add_cancel_of_le (min_le_left ..)).trans (mean_const _ _)).symm

theorem rate_rows (shows : Shows) (format : FormatFails) (window : WindowShare) (run : RunWins) (fails : MeanFailing) (span : KeysSpan)
    (fineM : FineMatrices) (goodM : GoodMatrices) (v : Choices p) (msg : Public → Bytes) (ok : p.Ok) (rows : Rows p) (h1 : 1 ≤ N.tries)
    (h2 : 1 ≤ N.tests) (hu : ∑ j ∈ crew v, v.points.unit j = 1) (hb : ∑ j ∈ crew v, v.points.base j = 0) :
    ahead p * .ofReal (1 - failCap p) * mean Stock.key (fun s => ind (KeyTest s.1)) * mean ballLaw (fun c => ind (Admitted c)) ≤
      law (signs N v msg) (fun _ => none) True + 1 / 2 ^ 20 := by
  let G (t : Vec 6 Fq) := mean ballLaw fun c => ahead p * (ind (Admitted c) * margin p t c)
  let L := ahead p * .ofReal (1 - failCap p) * mean ballLaw fun c => ind (Admitted c)
  let W (key : Key) := mean (law ((around ∅ N (coordinate v (msg key.pub))).serve (keeper key) {}) fun _ => none) fun r => ind (r.1.1 ≠ none)
  have G1 (t) : G t ≤ 1 := mean_le_one _ fun _ => mul_le_one' ahead_le (mul_le_one' (ind_le_one _) (margin_le ..))
  have LG : L ≤ mean (unif (Vec 6 Fq)) G := by
    simp only [L, G]
    rw [mean_comm, ← mean_mul]
    refine mean_mono _ fun c hc => ?_
    rw [mean_mul, mean_mul, mul_assoc, mul_comm (ENNReal.ofReal _)]
    by_cases adm : Admitted c
    swap; · simp [ind_neg adm]
    obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact mul_le_mul_right (mul_le_mul_right (margin_mean fails ok rows (fit_sampleInBall o adm)) _) _
  have key (s : Pair) (hs : s ∈ Stock.key.support) (test : KeyTest s.1) (sp : Spans s.1) :
      L ≤ mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 21 := by
    have short := Stock.key_short hs
    have e : mean (unif (Vec 6 Fq)) G = mean (unif (Rho × Mat)) fun a => G (image a.2 s) := by
      rw [← span.2 s sp, mean_map, mean_unif_prod]; simp only [mean_const]
    have bad : mean (unif (Rho × Mat)) (fun a => ind (¬ Good a.2 ∨ ¬ Fine a.2)) ≤ 1 / 2 ^ 217 + 1 / 2 ^ 100 := by
      rw [mean_unif_prod]; simp only [mean_const]
      exact (mean_ind_or_le ..).trans (add_le_add goodM fineM)
    refine LG.trans (e.le.trans ((mean_le_add_bad (B := fun a => ¬ Good a.2 ∨ ¬ Fine a.2)
      (g' := fun a => W (a, s) + 1 / 2 ^ 60 + 1 / 2 ^ 60) _ (fun _ => G1 _) fun a _ ha => ?_).trans ?_))
    · exact atKey_random shows format window run v rows (key := (a, s)) ⟨ok, h1, h2, hu, short.1, short.2, test⟩ hb
        ⟨not_not.1 (not_or.1 ha).1, short.1, short.2, test⟩ (not_not.1 (not_or.1 ha).2) _
    · rw [mean_add_const, mean_add_const, add_assoc, add_assoc]
      refine add_le_add_right ((add_le_add_right (add_le_add_right bad _) _).trans ?_) _
      simp only [← Smoothing.ofReal_half_pow]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : law (signs N v msg) (fun _ => none) True = mean Stock.key fun s => mean (unif (Rho × Mat)) fun a => W (a, s) := by
    rw [← mean_ind_true, mean_comm]
    have e1 (key : Key) : mean (law ((around ∅ N (coordinate v (msg key.pub))).serve (keeper key) {} >>= fun r => pure (r.1.1 ≠ none))
        fun _ => none) ind = W key := by
      simp only [W, law_eq_lazy, lazy_eq_lawWith, mean_map]
      exact (mean_lawWith_seq ..).trans (mean_congr _ fun _ _ => mean_pure _ _)
    exact (mean_bind ..).trans ((mean_congr _ fun key _ => e1 key).trans (by simp only [ideal, mean_bind', mean_pure']))
  have L1 : L ≤ 1 := LG.trans (mean_le_one _ G1)
  rw [e, mul_right_comm, ← mean_mul]
  refine (mean_le_add_bad (B := fun s => ¬ Spans s.1) (g' := fun s => mean (unif (Rho × Mat)) (fun a => W (a, s)) + 1 / 2 ^ 21) _
    (fun _ => mul_le_one' L1 (ind_le_one _)) fun s hs sp => ?_).trans ?_
  · by_cases test : KeyTest s.1
    · rw [ind_pos test, mul_one]; exact key s hs test (not_not.1 sp)
    · simp [ind_neg test]
  · rw [mean_add_const, add_assoc]
    refine add_le_add_right ((add_le_add_right span.1 _).trans ?_) _
    simp only [← Smoothing.ofReal_half_pow]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem rate_of (shows : Shows) (format : FormatFails) (window : WindowShare) (run : RunWins) (fails : MeanFailing) (span : KeysSpan)
    (fineM : FineMatrices) (goodM : GoodMatrices) : MoulinCores.Rate := by
  intro p N v msg ok priced h1 h2 hu hb
  have main (rows : Rows p) {x : ℝ} (hx : x ≤ 1023 / 1024 * (leastPass p * 0.2882) * (1 - failCap p)) (l : 0 ≤ leastPass p)
      (f : failCap p ≤ 1) : x * keyShare * challengeShare - bits 20 ≤ Pr (signs N v msg) := by
    have h := toReal_le_add (PMF.apply_ne_top _ _) (by simp) (rate_rows shows format window run fails span fineM goodM v msg ok rows h1 h2 hu hb)
    simp only [ahead, ENNReal.toReal_mul, mean_ind] at h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal l, ENNReal.toReal_ofReal (by norm_num),
      ENNReal.toReal_ofReal (by linarith), ← Smoothing.ofReal_half_pow, ENNReal.toReal_ofReal (by positivity)] at h
    rw [Join.bits_ofNat, sub_le_iff_le_add]
    refine le_trans ?_ h
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  exact ⟨fun r => main ⟨priced, .inl r⟩ (by norm_num [leastPass, failCap, r.1]) (by norm_num [leastPass, r.1]) (by norm_num [failCap, r.1]),
    fun r => main ⟨priced, .inr r⟩ (by norm_num [leastPass, failCap, r.1]) (by norm_num [leastPass, r.1]) (by norm_num [failCap, r.1])⟩

end MoulinCores.Rate
