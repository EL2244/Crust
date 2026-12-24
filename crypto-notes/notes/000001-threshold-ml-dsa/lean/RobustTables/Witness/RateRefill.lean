import RobustTables.Witness.RateRun
import RobustTables.Proof.Rate

/-! # A rule on starts that does not halt

The coordinator lists as the written rule does. If kits or coins are short while enough attempts are in stock, it audits all 36 attempts of the next batch, so that this batch gives kits and
coins alone. The rule meets the premise on starts at the value of proofs/frazil-robust.md, and goes on with lists of 3 to 15 positions. The audited attempts
count against the cap. Such a batch
stands in for a batch of kits alone. The specification, specs/frazil-robust.md, audits eight attempts at most. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Silent Rows
open MoulinCores (bits)
open scoped ENNReal
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- The rule, for lists of `3 k` positions. It rests from `s` passes on. -/
def refill (X : Firm p) (k s : ℕ) (msg : Books p → Bytes) (B : Books p) : Turn p :=
  if s ≤ B.count Ending.passed then .rest else if Enough X B k ∨ B.attempts.length < 3 * k then rule X k msg B else .batch (fresh X B) 36

section
variable {k s Q : ℕ} {msg : Books p → Bytes} {B : Books p}
theorem Rows.refill_batch {b a} (e : refill X k s msg B = .batch b a) :
    ¬ Enough X B k ∧ b = fresh X B ∧ (a = 1 ∧ B.attempts.length < 3 * k ∨ a = 36 ∧ 3 * k ≤ B.attempts.length) := by
  unfold refill rule at e
  split_ifs at e with c u v <;> cases e
  · exact ⟨v, rfl, .inl ⟨rfl, u.resolve_left v⟩⟩
  · exact ⟨fun z => u (.inl z), rfl, .inr ⟨rfl, not_lt.1 fun z => u (.inr z)⟩⟩
theorem Rows.refill_list {l plan} (e : refill X k s msg B = .list l plan) : B.count Ending.passed < s ∧ rule X k msg B = .list l plan := by
  unfold refill at e
  split_ifs at e with c u
  exact ⟨not_le.1 c, e⟩
end
/-- **The rule meets the premises on sizes, on starts at `σ = n₁ - 1`, on the number of passes and on the audit,** and its batches have 200 items. -/
theorem refill_meets (h : Laid X) (k s : ℕ) (msg : Books p → Bytes) : X.Sized (refill X k s msg) 35 (3 * k) ∧ X.Starts (refill X k s msg) (3 * k - 1) ∧
    (∀ B l plan, refill X k s msg B = .list l plan → B.count Ending.passed < s) ∧ ∀ B b a, refill X k s msg B = .batch b a → (X.items b).length ≤ 200 ∧
      let n := (X.attempts b).length; n ≤ 36 ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ 35 * a := by
  refine ⟨⟨fun B b a e => ?_, fun B l plan e => (rule_sized h k msg).2 B l plan (refill_list e).2⟩, fun B b a e lt => ?_, fun B l plan e => (refill_list e).1,
    fun B b a e => ⟨by simp [h.items], ?_⟩⟩
  · have := (refill_batch e).2.2
    rw [h.attempts, List.length_range']; omega
  · have := (refill_batch e).2.2
    rw [h.attempts, List.length_range'] at lt; omega
  · rcases (refill_batch e).2.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [h.attempts]
/-- **The books admit the rule at each turn** while fewer than `s` positions have passed and `T` active parties are left, as long as a new batch fits under the cap. -/
theorem refill_admitted (h : Laid X) {k s Q : ℕ} (k1 : 1 ≤ k) (k5 : k ≤ 5) (msg : Books p → Bytes) (B : Books p) (hT : p.T ≤ #B.active)
    (few : B.count Ending.passed < s) (cap : ¬ Enough X B k → B.tries + 36 ≤ Q) : B.Admits X Q (refill X k s msg B) := by
  unfold refill
  rw [if_neg (not_le.2 few)]
  split_ifs with e
  · exact rule_admitted h k1 k5 msg B hT cap
  · have := fresh_mem h hT
    exact ⟨this.1, this.2.subset, by simp [h.attempts], by simpa [h.attempts] using cap fun z => e (.inl z)⟩

namespace Rows
/-- What `t` steps of the rule leave in the books. -/
structure Refilled (X : Firm p) (Q k s t : ℕ) (B : Books p) : Prop where
  stocked : Stocked X B
  tries : B.tries ≤ 36 * t
  few : B.lists.length ≤ t
  many : 36 * t ≤ Q → p.T ≤ #B.active → s ≤ B.count Ending.passed ∨ t ≤ B.events + 2 * B.lists.length + if Enough X B k then 1 else 0
theorem session_refilled {ε : ℝ} (h : Laid X) (ok : X.Ok ε) {k : ℕ} (k1 : 1 ≤ k) (k5 : k ≤ 5) (s : ℕ) (msg : Books p → Bytes) (key : Public) (Q n : ℕ) :
    Holds free (Refilled X Q k s n) (session (X := X) key Q (refill X k s msg) n {}) := by
  rw [← Nat.zero_add n]
  refine (Nat.zero_add n).symm ▸ session_keeps h (I := Refilled X Q k s) (fun t B a i => ?_) (fun t B b size r e a i hr => ?_) (fun t B l plan r e a i => ?_) key n
    (t := 0) (B := {}) ⟨⟨⟨List.nodup_nil, nofun⟩, ⟨List.nodup_nil, nofun⟩, List.nodup_nil, nofun⟩, le_rfl, le_rfl, fun _ _ => .inr (Nat.zero_le _)⟩
  · have := i.tries
    exact ⟨i.stocked, by omega, i.few.trans (Nat.le_succ _), fun c hT => .inl (not_lt.1 fun few => a (refill_admitted h k1 k5 msg B hT few fun _ => by omega))⟩
  · obtain ⟨short, rfl, kind⟩ := refill_batch e
    have st := i.stocked.afterBatch h ok a.1 (fresh_mem h ((ok.crews _).trans (card_le_card a.2.1))).2.ge fun x z => let ⟨K, _, _, y⟩ := hr x z; ⟨K, y⟩
    obtain ⟨-, a₁, a₃, a₂⟩ := i
    rw [if_neg short] at a₂
    have len : (X.attempts (fresh X B)).length = 36 := by simp [h.attempts]
    rcases r with y | x
    · refine ⟨st, show B.tries + _ ≤ _ by omega, a₃.trans (Nat.le_succ _), fun c hT => (a₂ (by omega) (hT.trans (card_le_card (suffer_active B y)))).imp id fun z => ?_⟩
      show _ ≤ B.events + 1 + 2 * B.lists.length + _
      omega
    · refine ⟨st, show B.tries + _ ≤ _ by omega, a₃.trans (Nat.le_succ _), fun c hT => (a₂ (by omega) hT).imp id fun z => ?_⟩
      have att : 3 * k ≤ (B.attempts ++ x).length := by
        rw [List.length_append]
        rcases kind with ⟨rfl, -⟩ | ⟨-, many⟩
        · obtain ⟨K, sub, one, y⟩ := hr x rfl
          have := (length_gives h sub one y).2.2
          omega
        · omega
      rw [if_pos]
      · show _ ≤ B.events + 2 * B.lists.length + 1
        omega
      refine ⟨?_, ?_, ?_⟩
      · rw [st.1.serving, List.length_map]; exact att
      · rw [st.2.1.serving]
        simp [Books.afterBatch, h.items, List.filterMap_append, List.filterMap_map]
        omega
      · rw [st.2.2.serving]
        simp [Books.afterBatch, h.items, List.filterMap_append, List.filterMap_map]
  · obtain ⟨st, a₁, a₃, a₂⟩ := i
    have act : (B.afterList l r).active ⊆ B.active := by
      cases r
      case event e _ => exact suffer_active { B with attempts := _, kits := _, coins := _, lists := _ } e
      all_goals exact Subset.rfl
    have ⟨b₁, b₂, b₃⟩ : (B.afterList l r).tries = B.tries ∧ (B.afterList l r).lists.length = B.lists.length + 1 ∧ B.events ≤ (B.afterList l r).events := by
      cases r <;> first | exact ⟨rfl, rfl, le_rfl⟩ | exact ⟨rfl, rfl, Nat.le_succ _⟩
    refine ⟨st.afterList l r, by omega, by omega, fun c hT => (a₂ (by omega) (hT.trans (card_le_card act))).imp (fun z => ?_) fun z => ?_⟩
    · rw [count_afterList]; omega
    · split_ifs at z <;> omega
end Rows

section
variable (h : Met p d X) (hf : p.f ≤ 8) {C C' : Finset p.Party} (fine : X.Fine C C' (bits 256)) {Z : X.Cheats} (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20))
  {Q k : ℕ} (s : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) (ν : Shares → PMF Pair) {key : Key}
include h hf hZ hn in
theorem Rows.refill_calls (C : Finset p.Party) (Q k : ℕ) : (together C Z Q (refill X k s msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) :=
  counts_in_numbers C Z Q _ n (by rw [h.ok.holders.1]; omega) hn hZ fun B b a e => ((refill_meets h.laid k s msg).2.2.2 B b a e).1
include h hf fine hZ hn
/-- **The run reaches `s` passes, or about half of all steps were lists.** This fails with a chance of at most `2^-61`, under each key that passes its test. -/
theorem refill_runs_of (hP : Progress) (k1 : 1 ≤ k) (k5 : k ≤ 5) (cap : 36 * n ≤ Q) (ht : KeyTest key.2) :
    (ran C Z C' Q ν key (refill X k s msg) n).toOuterMeasure {B | ¬ (s ≤ B.count Ending.passed ∨ n ≤ p.f + 2 * B.lists.length + 1)} ≤ .ofReal (bits 61) := by
  have small := (card_le_card fine.sub).trans fine.card.le
  have slip := ((slip_numbers h.laid.field hf (2 ^ 61) (2 ^ 61)).1 (by norm_num)).2.1 le_rfl
  rw [← mean_ind]
  refine ran_rare (fun B => ¬ (s ≤ B.count Ending.passed ∨ n ≤ p.f + 2 * B.lists.length + 1)) fun H => ?_
  have unsound := (hP p X C C' Z Q _ H ν key _ n _ _ _ fine (refill_calls h hf hZ s msg hn C Q k)).trans (ENNReal.ofReal_le_ofReal slip.le)
  rw [← mean_ind] at unsound
  have kept := ends_holds (P := Refilled X Q k s n) (fun c => session_refilled h.laid h.ok k1 k5 s msg c Q n) C C' Z H ν ht
  generalize ends C Z C' Q H ν key (refill X k s msg) n = law at unsound kept ⊢
  have : ∀ r ∈ law.support, ¬ (s ≤ r.1.1.count Ending.passed ∨ n ≤ p.f + 2 * r.1.1.lists.length + 1) →
      ¬ Sound C (refill X k s msg) H key r.1.1 r.1.2 r.2.1 r.2.2 := fun r hr bad sound => by
    have c := sound.events
    refine bad (((kept r hr).many cap (enough_active h.ok small sound.blame)).imp id fun a => ?_)
    split_ifs at a <;> omega
  exact (mean_ind_mono _ this).trans unsound
/-- **Listed attempts under the rule.** With lists of at most 15 positions, `s` passes spend at most `(s + 146)/0.56` listed attempts in the mean, and `1/0.56` more for each attempt that a
list with no pick skips. -/
theorem refill_listed_of (hL : ListedAttempts) (k5 : k ≤ 5) (hk : Usable key) : let μ := ran C Z C' Q ν key (refill X k s msg) n
    ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ .ofReal (s + 146) + meanCount μ (·.count Ending.skipped) := by
  intro μ
  obtain ⟨sized, starts, stops, -⟩ := refill_meets h.laid k s msg
  refine (hL p X C C' Z Q _ ν key _ n _ _ _ 35 (3 * k) (3 * k - 1) s fine (refill_calls h hf hZ s msg hn C Q k) hk sized starts stops).trans
    (add_le_add_left (ENNReal.ofReal_le_ofReal ?_) _)
  have a := cap_drift h.laid.field hf (Q := Q) hn
  have f : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have k' : ((3 * k : ℕ) : ℝ) ≤ 15 := by exact_mod_cast (by omega : 3 * k ≤ 15)
  have σ : ((3 * k - 1 : ℕ) : ℝ) ≤ 14 := by exact_mod_cast (by omega : 3 * k - 1 ≤ 14)
  have b : max (0.44 * (35 : ℕ) : ℝ) (3 * k : ℕ) ≤ 15.4 := max_le (by norm_num) (by linarith)
  have c := mul_le_mul f b (le_max_of_le_left (by norm_num)) (by norm_num)
  have e : ((35 : ℕ) : ℝ) = 35 := by norm_num
  linarith
/-- **Few attempts are skipped if the share of admitted challenges is 0.6 or more,** as programs show. The proved share of 0.135 does not give this. -/
theorem refill_skipped_of (hB : FewBlank) (hS : SkippedFew) (k1 : 1 ≤ k) (k5 : k ≤ 5) (hk : Usable key) (share : 0.6 ≤ challengeShare) :
    meanCount (ran C Z C' Q ν key (refill X k s msg) n) (·.count Ending.skipped) ≤ .ofReal (0.0001 * n + 0.015) := by
  have sized := (refill_meets h.laid k s msg).1
  have skip := hS p X C C' Z Q ν key _ n 35 (3 * k) _ h.ok sized
  have blank := hB p X C C' Z Q _ ν key _ n _ _ _ 35 (3 * k) fine (refill_calls h hf hZ s msg hn C Q k) hk.1 sized
  have all := ran_holds (P := fun B => B.lists.length ≤ n) (Nat.zero_le _) (fun c => (session_refilled h.laid h.ok k1 k5 s msg c Q n).mono fun B i => i.few) C C' Z ν key
  have top : challengeShare ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [← mean_ind, ENNReal.ofReal_one]; exact mean_le_one _ fun _ => ind_le_one _)
  have y : ((3 * k : ℕ) : ℝ) * (1 - challengeShare) ^ 16 ≤ 15 * (1 - 0.6) ^ 16 :=
    mul_le_mul (by exact_mod_cast (by omega : 3 * k ≤ 15)) (pow_le_pow_left₀ (by linarith) (by linarith) _) (pow_nonneg (by linarith) _) (by norm_num)
  dsimp only at blank
  set μ := ran C Z C' Q ν key (refill X k s msg) n
  have s₁ : meanCount μ (·.count Ending.skipped) ≤ 15 * meanCount μ (·.count Ending.blank) := by
    rw [meanCount, meanCount, ← mean_mul]
    exact mean_mono _ fun B hB => by exact_mod_cast (skip B hB).trans (Nat.mul_le_mul_right _ (by omega : 3 * k ≤ 15))
  have s₂ : meanCount μ (·.lists.length) ≤ .ofReal n := mean_le _ fun B hB => by rw [ENNReal.ofReal_natCast]; exact Nat.cast_le.2 (all B hB)
  refine s₁.trans ((mul_le_mul_right (blank.trans (add_le_add (mul_le_mul' (ENNReal.ofReal_le_ofReal y) s₂)
    (ENNReal.ofReal_le_ofReal (cap_drift h.laid.field hf hn)))) _).trans ?_)
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (mul_nonneg (by norm_num) n0) (by norm_num), ← ENNReal.ofReal_ofNat 15, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  norm_num
  linarith
end

/-- **On both rows the rule on starts is met by a rule that goes on.** Take 4 holders beside 1 or 25 beside 8 at `ε = 2^-256`, lists of 3, 6, 9, 12 or 15 positions, any cheaters with at most `2^20` calls of each
kind for each word, any sampler, a usable key that passes its test, and `n ≤ 2^30` steps under a cap of `36 n` or more attempts. The rule starts a batch that gives attempts only while fewer than
`n₁` are in stock. But for `2^-61` the run reaches `s` passes or about half of its steps are lists. In the mean, 0.56 times the spent attempts is at most `s + 146` and the skipped attempts, and
these are at most `0.0001 n + 0.015` if the share of admitted challenges is 0.6 or more, which programs show and Lean does not prove. -/
def RefillOnRows : Prop := ∀ x ∈ [(4, 1, 2, 3, 11), (25, 8, 12, 17, 12)], ∃ (p : Profile) (d : MoulinTables.Chains) (X : Firm p),
  (p.N, p.f, p.T₁, p.T₂, X.digits) = x ∧ Met p d X ∧ ∀ (k s : ℕ) (msg : Books p → Bytes), 1 ≤ k → k ≤ 5 →
    X.Sized (refill X k s msg) 35 (3 * k) ∧ X.Starts (refill X k s msg) (3 * k - 1) ∧
    ∀ (C C' : Finset p.Party) (Z : X.Cheats) (Q n : ℕ) (ν : Shares → PMF Pair) (key : Key),
      X.Fine C C' (bits 256) → EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20) → n ≤ 2 ^ 30 → 36 * n ≤ Q → Usable key → KeyTest key.2 →
      let μ := ran C Z C' Q ν key (refill X k s msg) n
      μ.toOuterMeasure {B | ¬ (s ≤ B.count Ending.passed ∨ n ≤ p.f + 2 * B.lists.length + 1)} ≤ .ofReal (bits 61) ∧
      ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ .ofReal (s + 146) + meanCount μ (·.count Ending.skipped) ∧
      (0.6 ≤ challengeShare → meanCount μ (·.count Ending.skipped) ≤ .ofReal (0.0001 * n + 0.015))
theorem refill_on_rows_of (hP : Progress) (hL : ListedAttempts) (hB : FewBlank) (hS : SkippedFew) : RefillOnRows := by
  intro x hx
  obtain ⟨p, d, X, e, h⟩ := premises_met x hx
  have hf : p.f ≤ 8 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [Prod.mk.injEq] at e <;> omega
  refine ⟨p, d, X, e, h, fun k s msg k1 k5 => ⟨(refill_meets h.laid k s msg).1, (refill_meets h.laid k s msg).2.1, fun C C' Z Q n ν key fine hZ hn cap hk ht => ?_⟩⟩
  exact ⟨refill_runs_of h hf fine hZ s msg hn ν hP k1 k5 cap ht, refill_listed_of h hf fine hZ s msg hn ν hL k5 hk,
    refill_skipped_of h hf fine hZ s msg hn ν hB hS k1 k5 hk⟩
theorem refill_on_rows : RefillOnRows := refill_on_rows_of progress listedAttempts fewBlank skippedFew

end RobustTables.Witness
