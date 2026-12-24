import DepthBound.Instances
import DepthBound.Salted
import DepthBound.SaltedRun
/-! Theorem 2 for attackers that add the oracle's values to their answer registers. -/
open Finset Classical Matrix
noncomputable section
namespace DepthBound

variable {Pos X Sym Dg Y Last Wit M K : Type} {h R k n : ℕ} [Fintype Pos] [Fintype X] [Fintype Y] [AddCommGroup Y]
  [Fintype M] {F : Format Pos X Sym Dg Y h R} {P : Iop F Last Wit} {A : Attacker M X Y k} {T D L Q : ℕ} {p ε δ : ℝ}

theorem four_weight (E : M → Prop) (v : St M X Y k → ℂ) {i : DecidablePred fun w : St M X Y k => E w.1} :
    ∑ w with E w.1, ‖(four *ᵥ v) w‖ ^ 2 = ∑ w with E w.1, ‖v w‖ ^ 2 := by
  have a := four_con.adj (four *ᵥ cut (fun w => E w.1) v)
  rw [mulVec_mulVec, four_iso, one_mulVec] at a
  have b := congrArg (· ^ 2) (le_antisymm (four_con _) a)
  simp only [four_cut E, cut_sq] at b
  simp only [sum_filter]
  convert b
theorem core_mem {t : ℕ} {w' w : St M X Y k} (ne : A.core.stage t w' w ≠ 0) :
    ∃ a b, A.stage t a b ≠ 0 ∧ w'.1 = a.1 ∧ w.1 = b.1 := by
  obtain ⟨b, k1, k2⟩ := mul_ne ne
  obtain ⟨a, k0, k1⟩ := mul_ne k1
  exact ⟨a, b, k1, four_mem k0, four_mem (w' := w) (w := b) (by simpa using k2)⟩
/-- The same log, for the attacker in the Fourier basis. -/
def Ledger.core {Rec : Type} (Λ : Ledger Prod.fst A.stage K Rec n δ) : Ledger Prod.fst A.core.stage K Rec n δ where
  salt := Λ.salt
  recs := Λ.recs
  keep_salt t w' w ne := by obtain ⟨a, b, c, e, e'⟩ := core_mem ne; rw [e, e']; exact Λ.keep_salt t a b c
  keep_recs t w' w ne := by obtain ⟨a, b, c, e, e'⟩ := core_mem ne; rw [e, e']; exact Λ.keep_recs t a b c
  fresh t l ρ v := by
    simp only [Attacker.core, ← mulVec_mulVec]
    rw [four_weight fun m => Λ.salt l m = some (t, ρ), four_weight fun m => ∃ ρ', Λ.salt l m = some (t, ρ')]
    exact Λ.fresh t l ρ _

theorem short_salted (Λ : Ledger Prod.fst A.stage K (Record Pos X Y Last) n δ) (σ : Salting F K) {ct : Pos → Y → Y}
    (ht : ∀ a y, F.dig (ct a y) = F.dig y) (re : (P.wide ct).RoundErrors ε) (fl : F.Flat p) (qs : A.Queries T)
    (small : T * p ≤ 1 / 2 ^ 20) (δ0 : 0 ≤ δ) (d : A.Depth L) (D0 : 0 < D) (rq : Λ.Records A.S Q)
    (log : M → Finset (X × Y)) (l : A.Logged log) (lc : ∀ m, (log m).card ≤ T) :
    compressed (fun H => A.final (F.short ct H)) (fun w Γ => Λ.Lost σ P A.S D (log w.1) w.1 (F.shortDB ct Γ))
      ≤ boundS (Fintype.card Pos) h D T L Q n ε p δ := by
  have := core_salted (A.core.comp fun x => ct (F.pos x)) fl small (fun w => qs w.1) Λ.core σ ht δ0 (fun w => d w.1) re D0
    rq log lc (A.short_logged log l ct)
  rw [A.short_final] at this
  exact (compressed_four _ fun m Γ => Λ.Lost σ P A.S D (log m) m (F.shortDB ct Γ)).trans this
theorem salted (Λ : Ledger Prod.fst A.stage K (Record Pos X Y Last) n δ) (σ : Salting F K) (re : P.RoundErrors ε)
    (fl : F.Flat p) (qs : A.Queries T) (small : T * p ≤ 1 / 2 ^ 20) (δ0 : 0 ≤ δ) (d : A.Depth L) (D0 : 0 < D)
    (rq : Λ.Records A.S Q) (log : M → Finset (X × Y)) (l : A.Logged log) (lc : ∀ m, (log m).card ≤ T) :
    compressed A.final (fun w Γ => Λ.Lost σ P A.S D (log w.1) w.1 Γ) ≤ boundS (Fintype.card Pos) h D T L Q n ε p δ := by
  simpa only [shortDB_id, short_id] using short_salted Λ σ (ct := fun _ y => y) (fun _ _ => rfl) re fl qs small δ0 d D0 rq log l lc

section run
variable {Y Dg C : Type} [Fintype Y] [AddCommGroup Y] [Fintype Dg] (u : ℕ) (dig : Y → Dg) (rel : Y → Y → Prop) (t : Y → C)
  (s v : Y)
theorem proverS_counts {m Γ} (a : rel s v ∨ t (m.2.2 0) = t v)
    (f : (twoSIop u dig rel t).Fail (twoSalting u dig).Names (proofS u dig s v m) Γ) :
    (ledgerS u dig s v).Lost (twoSalting u dig) (twoSIop u dig rel t) 2 2 (logS u dig s v m) m Γ :=
  ⟨2, le_rfl, _, mem_singleton_self _, proofS_acc u dig rel t s v _ a, fun _ b => mem_image_of_mem _ b,
    ⟨0, 0, _, rfl, by omega, le_rfl, proofS_under u dig s v _⟩, f⟩
theorem proverS_budget : (proverS u dig s v).Queries 6 ∧ (proverS u dig s v).Depth 2 ∧ (ledgerS u dig s v).Records 2 1 :=
  ⟨fun _ => by simp [proverS], fun _ => (card_filter_le _ _).trans (by simp [proverS]),
    fun _ => by simp [ledgerS, sum_range_succ]⟩
section
variable {ε p : ℝ} (fl : (twoS u dig).Flat p) (small : (6 : ℕ) * p ≤ 1 / 2 ^ 20)
include fl small
theorem proverS_reads : compressed (proverS u dig s v).final (fun w Γ =>
    ¬ (twoS u dig).Complete (twoSalting u dig).Names Γ ((proofS u dig s v w.1).x (.inl none)) ∨
      (twoSIop u dig rel t).extract (twoSalting u dig).Names (proofS u dig s v w.1) Γ ≠ v)
    ≤ boundS (u + 4) (u + 2) 2 6 2 1 1 (1 / Fintype.card Y) p (1 / Fintype.card Y) := by
  have := salted (ledgerS u dig s v) (twoSalting u dig) (twoSIop_errors u dig (fun _ x => x = v) point_thin) fl
    (proverS_budget u dig s v).1 small (by positivity) (proverS_budget u dig s v).2.1 two_pos (proverS_budget u dig s v).2.2
    _ (proverS_logged u dig s v) fun m => card_image_le.trans (card_le_four.trans (by norm_num))
  rw [show Fintype.card (SPos u) = u + 4 by simp; omega] at this
  exact (compressed_mono _ fun w _ n => proverS_counts u dig (fun _ x => x = v) id s v (Or.inl rfl) n).trans this
theorem proverS_lost (k : ¬ rel s v) (ft : ((univ.filter fun y => t y = t v).card : ℝ) = ε * Fintype.card Y) :
    ε - boundS (u + 4) (u + 2) 2 6 2 1 1 (1 / Fintype.card Y) p (1 / Fintype.card Y) ≤
      compressed (proverS u dig s v).final fun w Γ => (ledgerS u dig s v).Lost (twoSalting u dig) (twoSIop u dig rel t)
        2 2 (logS u dig s v w.1) w.1 Γ := by
  rw [sub_le_iff_le_add, ← proverS_pr u dig rel t s v k ft, ← compressed_view]
  refine (compressed_or _ fun w Γ c => ?_).trans (add_le_add le_rfl (proverS_reads u dig rel t s v fl small))
  by_cases e : (twoSIop u dig rel t).extract (twoSalting u dig).Names (proofS u dig s v w.1) Γ = v
  · exact Or.inl (proverS_counts u dig rel t s v (Or.inr c) (Or.inr (by rw [e]; exact k)))
  · exact Or.inr (Or.inr e)
end
theorem proofS_empty (m) : (twoSIop u dig (fun _ _ => True) t).Fail (twoSalting u dig).Names (proofS u dig s v m)
    fun _ => none := Or.inl fun c => by
  have top : (twoSalting u dig).c ((twoSalting u dig).u + 1) = .inl none := dif_neg (by simp [twoSalting])
  obtain ⟨x, r, e⟩ := c.2 (.inr 0) (by simp [twoS]) _ _ .top (Or.inr ⟨top.symm, (saltPos_succ u 0).symm, rfl⟩)
  cases r with
  | top => cases e
  | down _ a => cases a
theorem proverS_late (m Γ) : ¬ (ledgerS u dig s v).Lost (twoSalting u dig) (twoSIop u dig rel t) 2 1
    (logS u dig s v m) m Γ := by
  rintro ⟨s', -, π, a, -, -, ⟨l, s0, ρ, e, -, c, -⟩, -⟩
  obtain ⟨rfl, -⟩ : 0 = s0 ∧ _ := Prod.mk.inj (Option.some.inj e)
  simp [ledgerS, show s' ≠ 2 by omega] at a
end run

set_option exponentiation.threshold 400 in
theorem boundS_days {N h : ℕ} (hN : N ≤ 92 * 10 ^ 6) (hh : h ≤ 45 * 10 ^ 6) : boundS N h (2 ^ 50) (2 ^ 128) (2 ^ 62) (2 ^ 48)
    (2 ^ 32) (1 / 2 ^ 184) (1 / 2 ^ 344) (1 / 2 ^ 256) ≤ 0.6 := by
  have n : (N : ℝ) ≤ 92 * 10 ^ 6 := by exact_mod_cast hN
  have k : (h : ℝ) ≤ 45 * 10 ^ 6 := by exact_mod_cast hh
  unfold boundS
  push_cast
  have a : √(24 * 2 ^ 50 * 2 ^ 128 * (1 / 2 ^ 184) : ℝ) ≤ 0.6124 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b : √(4 * (6.03 * N + 27 * h) * 2 ^ 50 * (2 ^ 128) ^ 2 * (1 / 2 ^ 344) : ℝ) ≤ 0.1605 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have c : √(2 ^ 128 * (1 / 2 ^ 256) : ℝ) ≤ 1 / 2 ^ 64 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have d : √((6.03 * N + 27 * h) * 2 ^ 48 * 2 ^ 62 * 2 ^ 128 * (1 / 2 ^ 344) : ℝ) ≤ 0.0001 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have e : √(12 * 2 ^ 62 * (2 ^ 128) ^ 2 * (1 / 2 ^ 344) : ℝ) ≤ 0.0005 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have s := pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add (add_le_add (add_le_add a b)
    (mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ 2 ^ 32 by positivity))) d) e) 2
  norm_num at s ⊢
  linarith

set_option exponentiation.threshold 400 in
theorem days_small : ((2 ^ 128 : ℕ) : ℝ) * (1 / 2 ^ 344) ≤ 1 / 2 ^ 20 := by norm_num

end DepthBound
