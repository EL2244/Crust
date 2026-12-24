import Sylvanite.Solution.Hardening
/-! The bounds of `Claim.hidden` at numbers: 2^42 calls and 2^80 hash queries in the random-oracle model, 2^32 calls and 2^64
queries in the quantum one, and the library's limit on errors. A login is two calls against the service alone and four on accounts. -/
namespace Sylvanite.Witness.PwHidden
open Final Final.Uc Suites Pw Impl Impl.Pw Impl.Code Quantum Headline Claim ENNReal
set_option maxRecDepth 8000
set_option exponentiation.threshold 600

def many : Budget := ⟨2 ^ 80, 1, 0, 2 ^ 42, 2 ^ 42⟩
def fewer : Budget := ⟨2 ^ 64, 1, 0, 2 ^ 32, 2 ^ 32⟩
/-- The counts for the OPRF, which are the same in all games against the service. -/
def count (b : Budget) : Count := Harden.Blind.weights.count b

theorem fits (κ) : (freePlain (L := Option Bool) κ 0).fits (count many) (4 * 2 ^ 42, 0) (2 ^ 133) ∧
    (freeVer (L := Option Bool) κ 0).fits (count many) (4 * 2 ^ 42, 0) (2 ^ 133) :=
  ⟨show _ ≤ _ by decide, show _ ≤ _ by decide⟩
theorem qfits' (κ M v) : (qfreeOprf (Leak := Option Bool) M κ v).fits (count fewer) (4 * 2 ^ 32, 0) (2 ^ 75) := ⟨by decide, by decide⟩

theorem svc_le (s : PwId) : ucStat s.row.plain (count many) (2 ^ 133) ≤ (2 ^ 50)⁻¹ := by
  cases s <;> simp only [ucStat, Numbers.client, count, Weights.count, Harden.Blind.weights, many] <;>
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)

/-- Behind the failure counts the larger term grows with the number `R` of errors allowed, not with the number of responses. -/
theorem capped_le {R : ℕ} (e : R ≤ 2 ^ 24) {G RG α} (g : Pw.Game G RG α) (A) :
    ((freeVer (L := Option Bool) PwId.V192T.row.plain 0).cap R).err g A (count many) (4 * 2 ^ 42, 0) (2 ^ 133) ≤ (2 ^ 15)⁻¹ + (2 ^ 50)⁻¹ := by
  refine (add_le_add (svc_le .V192T) ?_).trans_eq (add_comm ..)
  have : ((min R (count many).finish : ℕ) : ℝ≥0∞) ≤ (2 ^ 24 : ℕ) := by exact_mod_cast (min_le_left ..).trans e
  exact le_trans (b := ((2 ^ 24 : ℕ) : ℝ≥0∞) / 2 ^ 39) (ENNReal.div_le_div_right this _) (by
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num))

theorem rom_le {q : ℕ} (h : q ≤ 2 ^ 42) : romErr q (Harden.rogueWork (2 ^ 31) (2 ^ 42) many) ≤ (2 ^ 98)⁻¹ := by
  refine le_trans (b := romErr (2 ^ 42) (Harden.rogueWork (2 ^ 31) (2 ^ 42) many)) (by unfold romErr; gcongr) ?_
  simp only [romErr, Harden.rogueWork, many]
  (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)

theorem qrom_le {q : ℕ} (h : q ≤ 2 ^ 32) : qromErr q (Harden.rogueWork 57 (2 ^ 47) fewer) ≤ (2 ^ 26)⁻¹ := by
  have r : rt ((q : ℝ≥0∞) + 1) ≤ 2 ^ 16 + 1 := rt_le_of_le_sq (le_trans (b := ((2 ^ 32 : ℕ) : ℝ≥0∞) + 1) (by gcongr) (by
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)))
  have : (q : ℝ≥0∞) ≤ (2 ^ 32 : ℕ) := by exact_mod_cast h
  unfold qromErr
  grw [r, this]
  simp only [Harden.rogueWork, fewer]
  (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)

theorem qsvc_le (s : PwId) (M) {G RG α} (g : Pw.Game G RG α) (A) :
    (qfreeOprf (Leak := Option Bool) M s.row.plain false).err g A (count fewer) (4 * 2 ^ 32, 0) (2 ^ 75) ≤ (2 ^ 27)⁻¹ := by
  simp only [qfreeOprf, spread, Bool.false_eq_true, if_false, add_zero]
  generalize hh : withKeys _ _ = h
  obtain rfl : h = 18446840847912669184 := hh ▸ (by decide)
  have a : s.row.plain.qinnerLite (count fewer).start 18446840847912669184 (2 ^ 75) ≤ (2 ^ 55)⁻¹ := by
    cases s <;> simp only [Numbers.qinnerLite, count, Weights.count, Harden.Blind.weights, fewer] <;>
      (rw [← ENNReal.toReal_le_toReal (by simp [ENNReal.div_eq_top, ENNReal.mul_eq_top]) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)
  have d : qextract 18446840847912669184 ≤ (2 ^ 29)⁻¹ + (2 ^ 40)⁻¹ := by
    have : rt ((18446840847912669184 : ℕ) : ℝ≥0∞) ≤ 2 ^ 33 := rt_le_of_le_sq (by
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num))
    unfold qextract
    grw [this]
    (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)
  have o : s.row.plain.qouterLite { count fewer with key := 0 } (qlight (count fewer) (4 * 2 ^ 32, 0)) (2 ^ 75) ≤ (2 ^ 48)⁻¹ := by
    cases s <;> simp only [Numbers.qouterLite, withProvers, withKeys, qlight, qmixLight, count, Weights.count, Harden.Blind.weights, fewer] <;>
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)
  have r := rt_le_of_le_sq (y := (2 ^ 27)⁻¹) (a.trans (by
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)))
  grw [r, a, d, o]
  (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)

/-- A thousand web servers at four errors and one more every six hours, for ten years. -/
theorem errors_le : units 1 ⟨4, 21600000⟩ 1000 0 (10 * 366 * 86400000) ≤ 2 ^ 24 := by decide

theorem hidden_numbers (s : PwId) : ∃ f : s.row.Follows, ∀ g : Given, let X := s.row.pw f g
    (∀ (l : Limit) A, (Harden.Blind.weights.timed l.n l.t₀ l.t₁).Bounds A many →
      let c := LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ none
      gap (wins .rom (c false) A) (wins .rom (c true) A) ≤ (2 ^ 48)⁻¹) ∧
    (∀ (l : Limit) M A, (Harden.Blind.weights.timed l.n l.t₀ l.t₁).Bounds A fewer →
      let c := LimitBlind.onBlind X l.J l.rate l.zero l.n l.t₀ l.t₁ none
      gap (wins (slicesQ M) (c false) A) (wins (slicesQ M) (c true) A) ≤ (2 ^ 25)⁻¹) ∧
    (s.row.verifiable → ∀ (l : Limit) A, l.errors ≤ 2 ^ 24 → (Harden.Rogue.weights.timed l.n l.t₀ l.t₁).Bounds A many →
      wins .rom (LimitPlay.onRogue X l.J l.rate l.zero l.n l.t₀ l.t₁ fun s => (Harden.denying X.shapes).judge (SK := Unit) () s) A ≤
        (2 ^ 15)⁻¹ + (2 ^ 50)⁻¹) ∧
    (∀ A O, Account.weights.Bounds A many → gap (wins .rom (AccountPlay.onPorter X) A)
      (X.played (Account.actor X.shapes).game ((AccountPlay.onPorter X O).clip A) true) ≤ (2 ^ 48)⁻¹) ∧
    ∀ M A O, Account.weights.Bounds A fewer → gap (wins (slicesQ M) (AccountPlay.onPorter X) A)
      (X.played (Account.actor X.shapes).game ((AccountPlay.onPorter X O).clip A) true) ≤ (2 ^ 24)⁻¹ := by
  obtain ⟨f, h⟩ := Claim.hidden s
  refine ⟨f, fun g => ?_⟩
  obtain ⟨a, -, b, c, -⟩ := h g
  have two : (2 ^ 50 : ℝ≥0∞)⁻¹ + (2 ^ 50)⁻¹ + (2 ^ 98)⁻¹ ≤ (2 ^ 48)⁻¹ := by 
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)
  refine ⟨fun l A x => ?_, fun l M A x => ?_, fun v l A e x => ?_, fun A O x => ?_, fun M A O x => ?_⟩
  · exact ((a l).1.1.oblivious A many (2 ^ 133) (Classical.arbitrary _) ⟨x, (fits s.row.plain).1⟩).trans
      ((add_le_add (add_le_add (svc_le s) (svc_le s)) (rom_le (Nat.zero_le _))).trans two)
  · exact (((a l).2.2 M).1.1.oblivious A fewer (2 ^ 75) (Classical.arbitrary _) ⟨x, qfits' s.row.plain M false⟩).trans
      ((add_le_add (add_le_add (qsvc_le s ..) (qsvc_le s ..)) (qrom_le (Nat.zero_le _))).trans (by
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)))
  · cases s
    · cases v
    · exact ((a l).2.1 v A many (2 ^ 133) (Classical.arbitrary _) ⟨x, (fits PwId.V192T.row.plain).2⟩).trans (capped_le e ..)
  · refine (b.obs A many (2 ^ 133) O ⟨x, (fits s.row.plain).1⟩).trans
      ((add_le_add (add_le_add (svc_le s) (svc_le s)) (add_le_add (rom_le le_rfl) (add_le_add (rom_le (Nat.zero_le _)) le_rfl))).trans ?_)
    simp only [many]
    (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)
  · refine ((c M).obs A fewer (2 ^ 75) O ⟨x, qfits' s.row.plain M false⟩).trans
      ((add_le_add (add_le_add (qsvc_le s ..) (qsvc_le s ..)) (add_le_add (qrom_le le_rfl) (add_le_add (qrom_le (Nat.zero_le _)) le_rfl))).trans ?_)
    simp only [fewer]
    (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]; simp (disch := finiteness) only [toReal_add, toReal_mul, toReal_div, toReal_pow, toReal_inv, toReal_natCast, toReal_ofNat, toReal_one]; norm_num)

end Sylvanite.Witness.PwHidden
