import MoulinTables.Statement.Two.Honest
import MoulinTables.Proof.Honest.Reach

/-! # The values of one point lie in the supports of the ideal steps, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Honest
open Common Common.KeyOnly Common.Gauss Function Classical
open Finset hiding image
open MoulinCores (Chal bits)
open MoulinTables.Honest (mem_indep honest_member quiet zero_signed)
variable {p : Profile} {r : Row} {m : ℕ}

/-! ## Commit -/
theorem dev_ne (ok : p.Ok) : p.dev.1 ≠ 0 ∧ p.dev.2 ≠ 0 := by
  obtain ⟨-, -, a, b⟩ := ok.widths
  have s1 : 0 ≤ p.row.smooth₁ := by unfold Row.smooth₁; split <;> positivity
  have s2 : 0 ≤ p.row.smooth₂ := by unfold Row.smooth₂; split <;> positivity
  exact ⟨fun e => by rw [e] at a; nlinarith, fun e => by rw [e] at b; nlinarith⟩
/-- Each total noise is possible. -/
theorem commit_reaches (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (y : Pair) :
    ((modq y.1 - (V.attempts a).mask, modq y.2 + key.1.2.app (V.attempts a).mask), V) ∈ (Vault.answer key (.commit a C s) V).support := by
  choose g hg using fun i => honest_member (p := p.toProfile) (S := p.wide a i) (((ok.panels a).1 i).symm ▸ ok.sizes.2.2.1) hC
  choose g' hg' using fun i => honest_member (p := p.toProfile) (S := p.narrow a i) (((ok.panels a).2 i).symm ▸ ok.sizes.2.2.2) hC
  let z (j : p.Party) : Pair := (fun i => if j = g i then y.1 i else 0, fun i => if j = g' i then y.2 i else 0)
  have total : ∑ j, z j = y := Prod.ext (funext fun i => by simp [z, Prod.fst_sum]) (funext fun i => by simp [z, Prod.snd_sum])
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨z, LowBits.mem_support_each.2 fun j => ?_, (PMF.mem_support_pure_iff _ _).2 (by rw [total])⟩
  split_ifs with h
  · refine (PMF.mem_support_pure_iff _ _).2 (Prod.ext (funext fun i => if_neg ?_) (funext fun i => if_neg ?_))
    · rintro rfl; exact (hg i).2 h
    · rintro rfl; exact (hg' i).2 h
  · refine mem_indep (fun i => ?_) fun i => ?_ <;> split_ifs with m
    · exact mem_support_gauss (dev_ne ok).1 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg i).1))
    · exact mem_support_gauss (dev_ne ok).2 _ _
    · exact (PMF.mem_support_pure_iff _ _).2 (if_neg (by rintro rfl; exact m (hg' i).1))
/-- Beside each noise of the corrupt parties, the sums of the point are possible. -/
theorem commit_quiet (ok : p.Ok) {C : Finset p.Party} (hC : #C ≤ p.f) (key : Key) (a : Name) (s : Split p) (V : Vault p) (help : Pair) :
    ∃ e : Sums, (e, V) ∈ (Vault.answer key (.commit a C s) V).support ∧ e + (modq help.1, modq help.2) = quiet key.1.2 (V.attempts a).mask :=
  ⟨_, commit_reaches ok hC key a s V (centred (-offset 0) - help.1, -help.2), by
    simp only [quiet, modq_sub, modq_neg, modq_centred, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> abel⟩

/-! ## The nonce zero, on each row -/
theorem zero_table (r : Row) : 0 ∈ r.table.support :=
  mem_indep (fun _ => zero_signed (s := √r.v₁) (by cases r <;> norm_num [Row.v₁, Row.v₂]) fun _ => le_rfl)
    fun _ => zero_signed (s := √r.v₂) (by cases r <;> norm_num [Row.v₂]) fun _ => by cases r <;> first | exact le_rfl | exact Nat.sub_le ..
theorem level_mem (r : Row) : 0.5314 ≤ r.level ∧ r.level ≤ 0.5648 ∧ (r ≠ .twoSmall → r.level ≤ 0.5322) := by
  have a : 1.63299 ≤ √(8 / 3 : ℝ) ∧ √(8 / 3 : ℝ) ≤ 1.633 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 (by norm_num)⟩
  have b : 1.50554 ≤ √(6.8 / 3 : ℝ) ∧ √(6.8 / 3 : ℝ) ≤ 1.50555 := ⟨Real.le_sqrt_of_sq_le (by norm_num), Real.sqrt_le_iff.2 (by norm_num)⟩
  have f {k s d lo hi x y : ℝ} (h : x ≤ s ∧ s ≤ y) (x0 : 0 < x) (d0 : 0 < d) (k0 : 0 ≤ k) (l : lo ≤ k * (3140 / (y * d))) (u : k * (3140 / (x * d)) ≤ hi) :
      lo ≤ k * (3140 / (s * d)) ∧ k * (3140 / (s * d)) ≤ hi := by
    have := h.1; have := h.2; have : 0 < s := by linarith
    exact ⟨l.trans (by gcongr), le_trans (by gcongr) u⟩
  have g (h : r ≠ .twoSmall) : 0.5314 ≤ r.level ∧ r.level ≤ 0.5322 := by
    cases r <;> first | exact absurd rfl h | simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
    all_goals refine f a ?_ ?_ ?_ ?_ ?_ <;> norm_num
  by_cases h : r = .twoSmall
  · subst h
    suffices s : 0.5314 ≤ Row.twoSmall.level ∧ Row.twoSmall.level ≤ 0.5648 from ⟨s.1, s.2, fun h => absurd rfl h⟩
    simp only [Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
    refine f b ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · exact ⟨(g h).1, (g h).2.trans (by norm_num), fun _ => (g h).2⟩
theorem zero_ratio (r : Row) {ν : Pair} (h : ShortShift ν) : -0.002 ≤ logRatio r ν 0 ∧ logRatio r ν 0 ≤ 0 := by
  have a0 : (0 : ℝ) ≤ (∑ i, ν.1 i ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have b0 : (0 : ℝ) ≤ (∑ i, ν.2 i ^ 2 : ℤ) := Int.cast_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
  have c : ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) + 12 * (∑ i, ν.2 i ^ 2 : ℤ) ≤ 3140 ^ 2 := by exact_mod_cast h.1
  simp only [logRatio, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add]
  generalize ((∑ i, ν.1 i ^ 2 : ℤ) : ℝ) = a at *
  generalize ((∑ i, ν.2 i ^ 2 : ℤ) : ℝ) = b at *
  cases r <;> norm_num [Row.step₁, Row.step₂, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q] at * <;> constructor <;> linarith
theorem bits_small {x : ℝ} (h : 10 ≤ x) : 0 < bits x ∧ bits x ≤ 0.001 := ⟨Real.rpow_pos_of_pos two_pos _,
  (Real.rpow_le_rpow_of_exponent_le one_le_two (show -x ≤ -10 by linarith)).trans (by rw [Real.rpow_neg two_pos.le]; norm_num)⟩
theorem test_small (r : Row) : 0 < bits r.testBits ∧ bits r.testBits ≤ 0.001 := bits_small (by cases r <;> norm_num [Row.testBits])
/-- The nonce zero lies in the range of the first two bounds of the verdict. -/
theorem zero_inside (r : Row) {ν : Pair} (h : ShortShift ν) {ω : ℝ} (hω : ω ≤ r.mostWide) :
    -r.farEnd ω ≤ logRatio r ν 0 ∧ logRatio r ν 0 ≤ r.level - bits 15 := by
  obtain ⟨l0, l1, -⟩ := level_mem r; obtain ⟨θ0, θ1⟩ := zero_ratio r h
  have a := (bits_small (x := 14) (by norm_num)).2; have b := (bits_small (x := 15) (by norm_num)).2
  have c : 1.3 ≤ r.top * r.circle / r.cells := by
    cases r <;> norm_num [Row.top, Row.cells, Row.k₀, Row.circle, Row.step₁, Row.k₁, Row.k₂, Row.n, Row.v₁, Row.v₂, q]
  have d : r.mostWide ≤ 0.5 := by cases r <;> norm_num [Row.mostWide]
  exact ⟨by rw [Row.farEnd]; linarith, by linarith⟩

/-- The attempt with the nonce `x`, the hidden pieces `h` and true replies. -/
def made (s x : Pair) (known υ : Fin m → Piece r m) (h : Piece r m) (e : Dial) (μ : Vec 5 Fq) : Attempt r m :=
  ⟨⟨known, υ, ((fun i : Fin 256 => (product x s i : Ring r)) - ∑ U, (known U).1 - h.1,
    (fun i : Fin 128 => (r.gain * gram s (i.castLE (by norm_num)) : Fp)) - ∑ U, (known U).2.1 - h.2.1, e)⟩, x, h, 0, 0, μ⟩
theorem made_true (s x : Pair) (known υ : Fin m → Piece r m) (h e μ) : (made s x known υ h e μ).True s := ⟨rfl, rfl⟩
theorem at_value (t : Attempt r m) (c : Chal) (v : Fm m) (υ : Piece r m) (E) : (t.at c v υ E).value c = v := by
  show t.part c + t.hidden.share υ c + (v - t.part c - t.hidden.share υ c) = v
  ring
theorem exists_small (hk : KnownErrors) {c : Chal} (hc : Fit c) (known : Fin m → Piece r m) : ∃ υ, ∀ e, Cover.Small ⟨known, υ, e⟩ c := by
  by_contra h
  have := (hk r m c hc).1 known 0
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ {υ : Fin m → Piece r m | ¬ Cover.Small ⟨known, υ, 0⟩ c}).2 fun υ _ e => h ⟨υ, fun _ => e⟩,
    ENNReal.one_le_ofReal] at this
  linarith [(bits_small (x := 340) (by norm_num)).2]

/-- At a fit challenge, a new attempt with the mask zero may pass and may refuse. -/
theorem attempt_reaches (hv : Verdict) (hk : KnownErrors) (ok : p.Ok) (key : Key) {c : Chal} (hc : Fit c) (hs : ShortShift (shift c key.2))
    (a : Name) (known : Fin p.seeds → Piece p.row p.seeds) (V : Vault p) (pass : Prop) :
    ∃ (e : (Fin p.seeds → Piece p.row p.seeds) × Opened p.row) (t : Attempt p.row p.seeds),
      (e, { V with attempts := update V.attempts a t }) ∈ (Vault.answer key (.attempt a known) V).support ∧ t.mask = 0 ∧
      (t.Passes (arc p.row p.digit (t.value c)) ↔ pass) := by
  obtain ⟨υ, hυ⟩ := exists_small hk hc known
  set t := made key.2 0 known υ 0 0 0 with ht
  obtain ⟨wide, ⟨-, top⟩, rest⟩ := hv p.row p.seeds p.digit key.2 c t 0 ok.sizes.2.1 hc hs (hυ _) (made_true ..)
  obtain ⟨i0, i1⟩ := zero_inside p.row hs wide
  obtain ⟨up, lo, -⟩ := rest i0
  replace lo := lo i1
  obtain ⟨e0, e1⟩ := test_small p.row
  set μ : PMF (Piece p.row p.seeds × ℕ × ℕ) := (do pure (← unif (Piece p.row p.seeds), ← p.row.coin)) with hμ
  set G : Set (Piece p.row p.seeds × ℕ × ℕ) := {y | (t.at c 0 y.1 y.2).Passes (arc p.row p.digit (0 : Fm p.seeds))} with hG
  obtain ⟨y, hy, e⟩ : ∃ y ∈ μ.support, (y ∈ G ↔ pass) := by
    by_contra none
    by_cases h : pass
    · rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun y a g => none ⟨y, a, iff_of_true g h⟩)] at lo
      exact absurd lo (not_le.2 (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (by linarith)))
    · rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun y a => by_contra fun g => none ⟨y, a, iff_of_false g h⟩] at up
      have l := (level_mem p.row).1
      have e2 : Real.exp (-p.row.level) ≤ 0.7 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [Real.add_one_le_exp p.row.level]
      have e3 := Real.exp_le_one_iff.2 (zero_ratio p.row hs).2
      have e4 := mul_le_mul (mul_le_mul (top.trans e2) e3 (Real.exp_pos _).le (by norm_num)) (add_le_add_right e1 1) (by linarith) (by norm_num)
      simp only [ENNReal.toReal_one] at up
      exact absurd (up.trans e4) (by norm_num)
  obtain ⟨d, -, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain ⟨E, hE, hy⟩ := (PMF.mem_support_bind_iff _ _ _).1 hy
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
  refine ⟨(υ, t.reply), t.at c 0 d E, ?_, rfl, by rw [at_value]; exact e⟩
  have u {α : Type} [Fintype α] [Nonempty α] (x : α) : x ∈ (unif α).support := PMF.mem_support_uniformOfFintype _
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, zero_table _, (PMF.mem_support_bind_iff _ _ _).2 ⟨υ, u _, (PMF.mem_support_bind_iff _ _ _).2
    ⟨(t.at c 0 d E).hidden, u _, (PMF.mem_support_bind_iff _ _ _).2 ⟨d, u _, (PMF.mem_support_bind_iff _ _ _).2 ⟨E, hE,
      (PMF.mem_support_bind_iff _ _ _).2 ⟨E.1 + (∑ U, (known U).turn (υ U) + (t.at c 0 d E).hidden.turn d), u _,
        (PMF.mem_support_bind_iff _ _ _).2 ⟨0, u _, (PMF.mem_support_pure_iff _ _).2 ?_⟩⟩⟩⟩⟩⟩⟩
  simp only [add_sub_cancel_left, sub_self]
  rfl

end MoulinTables.Two.Honest
