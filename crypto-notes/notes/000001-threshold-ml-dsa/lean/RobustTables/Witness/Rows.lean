import RobustTables.Witness.Rows.Numbers
import RobustTables.Witness.Rows.RuleRun
import RobustTables.Witness.Rows.Lost
import RobustTables.Witness.Rows.Counts
import RobustTables.Witness.Rows.Silent

/-! # The witnesses on the rows

The rule, the counts, the numbers, the silent cheater and the lost game, on each setting that meets `Met`. The rows of `premises_met` are cases. -/
noncomputable section
namespace RobustTables.Witness
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm Rows
open MoulinCores (bits)
variable {p : Profile} {d : MoulinTables.Chains} {X : Firm p}

/-- **All premises of the claims on progress hold together,** beside at most 8 cheaters with at most `2^20` calls of each kind for each word, under the rule, for at most `2^30` steps. -/
theorem progress_met (h : Met p d X) (hf : p.f ≤ 8) (C : Finset p.Party) (hC : #C ≤ p.f) (Z : X.Cheats) (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) (Q k : ℕ)
    (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) : (∃ C', X.Fine C C' (bits 256)) ∧
    (together C Z Q (rule X k msg) n).Calls (2 ^ 61) (2 ^ 61) (2 ^ 61) ∧ X.slip (bits 256) (2 ^ 61) (2 ^ 61) < bits 61 ∧ X.luck (bits 256) < 1 ∧
    ∀ B b a, rule X k msg B = .batch b a → let n := (X.attempts b).length; n ≤ 36 ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ 35 * a :=
  ⟨h.sets C hC, counts_in_numbers C Z Q _ n (by rw [h.ok.holders.1]; omega) hn hZ fun B b a e => (rule_batches h.laid msg B b a e).1.le,
    ((slip_numbers h.laid.field hf _ _).1 (by norm_num)).2.1 le_rfl, (foul_numbers h.laid.field hf (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).1,
    fun B b a e => (rule_batches h.laid msg B b a e).2.2.2⟩
/-- **The claims on progress, read on the rows.** A run is not sound with a chance of at most `2^-61`, and at a cap of at most `2^65` attempts at most `35 f + 0.4` attempts that are not
clean are given for lists in the mean. -/
theorem progress_numbers_of (hP : Progress) (hF : FewFoul) (h : Met p d X) (hf : p.f ≤ 8) (C C' : Finset p.Party) (fine : X.Fine C C' (bits 256)) (Z : X.Cheats)
    (hZ : EachWord Z (2 ^ 20) (2 ^ 20) (2 ^ 20)) {Q : ℕ} (hQ : Q ≤ 2 ^ 65) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : n ≤ 2 ^ 30) (H : Bytes → Out)
    (ν : Shares → PMF Pair) (key : Key) : let law := ends C Z C' Q H ν key (rule X k msg) n
    law.toOuterMeasure {r | ¬ Sound C (rule X k msg) H key r.1.1 r.1.2 r.2.1 r.2.2} ≤ .ofReal (bits 61) ∧
    mean law (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤ .ofReal (35 * p.f + 0.4) := by
  obtain ⟨-, calls, slip, luck, batches⟩ := progress_met h hf C ((card_le_card fine.sub).trans fine.card.le) Z hZ Q k msg hn
  exact ⟨(hP p X C C' Z Q _ H ν key _ n _ _ _ fine calls).trans (ENNReal.ofReal_le_ofReal slip.le),
    (hF p X C C' Z Q _ 35 36 H ν key _ n _ _ _ fine calls luck (by norm_num) batches).trans
      (ENNReal.ofReal_le_ofReal (foul_numbers h.laid.field hf ((min_le_right ..).trans (by omega)) ((Nat.sub_le ..).trans hQ) (by norm_num) le_rfl).2)⟩
set_option exponentiation.threshold 600 in
/-- **How far the count of attempts that are not clean reaches under the cap `2^65`.** Under the rule, beside cheaters that make no call, `2^51` steps (`2^56.17` attempts) add less than 1 to
`35 f`. Beside cheaters with `2^80` calls and moves in all, the calls of the coordinator among them, so do `2^36` steps. -/
theorem foul_reach_of (hF : FewFoul) (h : Met p d X) (hf : p.f ≤ 8) (C C' : Finset p.Party) (fine : X.Fine C C' (bits 256)) (Z : X.Cheats) {Q : ℕ} (hQ : Q ≤ 2 ^ 65) (k : ℕ)
    (msg : Books p → Bytes) {n : ℕ} (few : EachWord Z 0 0 0 ∧ n ≤ 2 ^ 51 ∨ (∃ c, (together C Z Q (rule X k msg) n).Calls c (2 ^ 80) (2 ^ 80)) ∧ n ≤ 2 ^ 36) (H : Bytes → Out)
    (ν : Shares → PMF Pair) (key : Key) : mean (ends C Z C' Q H ν key (rule X k msg) n)
      (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤ .ofReal (35 * p.f + 1) := by
  have l : X.luck (bits 256) ≤ 1 / 2 ^ 63 := by rw [Rows.luck_eq h.laid.field]; norm_num
  have l0 : 0 ≤ X.luck (bits 256) := by rw [Rows.luck_eq h.laid.field]; positivity
  have f : (p.f : ℝ) ≤ 8 := by exact_mod_cast hf
  have u : p.f * (35 + (36 : ℕ) * X.luck (bits 256)) / (1 - X.luck (bits 256)) ≤ 35 * p.f + 0.0001 := by
    rw [div_le_iff₀ (by linarith [show (1 : ℝ) / 2 ^ 63 < 1 by norm_num])]
    push_cast
    nlinarith [mul_le_mul f l l0 (by norm_num), p.f.cast_nonneg (α := ℝ)]
  have main {c h' m a b s : ℕ} (calls : (together C Z Q (rule X k msg) n).Calls c h' m) (x : h' ≤ a) (y : m ≤ b) (hn : n ≤ s) (big : a ≤ 2 ^ 100 ∧ b ≤ 2 ^ 100)
      (small : (36 * s * ((a + 17 * b) / 2 ^ 127 + (10 * a + 38 * b) / 2 ^ 256 + 8 * a / 8380417 ^ 11 + (a + 1) ^ 2 / 2 ^ 510) : ℝ) ≤ 0.999) :
      mean (ends C Z C' Q H ν key (rule X k msg) n)
        (fun r => (r.1.1.given.countP fun y => decide (¬ Clean C r.1.2 y.attempt (r.2.2 y.attempt)) : ℕ)) ≤ .ofReal (35 * p.f + 1) := by
    refine (hF p X C C' Z Q _ 35 36 H ν key _ n _ _ _ fine calls (l.trans_lt (by norm_num)) (by norm_num)
      fun B b a e => (rule_batches h.laid msg B b a e).2.2.2).trans (ENNReal.ofReal_le_ofReal ?_)
    have v := Rows.levy_le ((Nat.sub_le Q (36 * n)).trans hQ) (x.trans big.1) (y.trans big.2)
    have w : ((min Q (36 * n) : ℕ) : ℝ) ≤ 36 * s := by exact_mod_cast (min_le_right ..).trans (Nat.mul_le_mul_left 36 hn)
    have x : (h' : ℝ) ≤ a := by exact_mod_cast x
    have y : (m : ℝ) ≤ b := by exact_mod_cast y
    have t : (min Q (36 * n) : ℕ) * X.slip (bits 256) h' m ≤ 0.999 := by
      rw [Rows.slip_eq h.laid.field]; exact le_trans (by gcongr) small
    linarith
  rcases few with ⟨none, hn⟩ | ⟨⟨c, calls⟩, hn⟩
  · have N : p.N ≤ 25 := by rw [h.ok.holders.1]; omega
    refine main (a := 2 ^ 51 * 137227) (b := 2 + 2 ^ 51 * 46425) (counts_met C Z Q _ n 200 0 0 0 none fun B b a e => (rule_batches h.laid msg B b a e).1.le) ?_ ?_ hn
      (by norm_num) (by norm_num)
    · exact le_trans (by gcongr) (show 2 * 0 + 2 ^ 51 * ((7 * 200 + 39) * 0 + (200 * (25 + 1) ^ 2 + 81 * 25 + 2)) ≤ _ by norm_num)
    · exact le_trans (by gcongr) (show 2 * 0 + 2 + 2 ^ 51 * ((7 * 200 + 39) * 0 + (200 * (9 * 25 + 2) + 39 * 25 + 50)) ≤ _ by norm_num)
  · exact main calls le_rfl le_rfl hn (by norm_num) (by norm_num)
/-- **Under the rule each silent cheater is late.** All holders prepare the first batch. The cheaters that answer nothing make no call. -/
theorem silent_on_rows (h : Met p d X) (C C' : Finset p.Party) {Q : ℕ} (hQ : 36 ≤ Q) (k : ℕ) (msg : Books p → Bytes) {n : ℕ} (hn : 1 ≤ n) (H : Bytes → Out)
    (ν : Shares → PMF Pair) {key : Key} (hk : KeyTest key.2) : EachWord (mute X) 0 0 0 ∧
    ∀ r ∈ (ends C (mute X) C' Q H ν key (rule X k msg) n).support, C ⊆ r.1.1.late ∧ (C.Nonempty → 1 ≤ r.1.1.events) := by
  have all : ({} : Books p).active = univ := by simp [Books.active]
  have e : rule X k msg {} = .batch (fresh X {}) 1 := if_neg fun e => e.2.2 rfl
  have hT : p.T ≤ #({} : Books p).active := enough_active h.ok (C := ∅) (Nat.zero_le _) (by simp)
  have crew := (fresh_mem h.laid hT).2
  have late (j) (hj : j ∈ C) := silent_late X C C' (mute X) Q _ H ν key (rule X k msg) n _ 1 j h.ok hk hn e
    ⟨List.not_mem_nil, crew.subset, by simp [h.laid.attempts], by simpa [h.laid.attempts] using hQ⟩
    (mem_inter.2 ⟨by rw [crew, all]; exact mem_univ j, hj⟩) (mute_quiet j)
  exact ⟨fun _ _ => ⟨trivial, trivial, trivial⟩, fun r hr => ⟨fun j hj => (late j hj r hr).1, fun ⟨j, hj⟩ => (late j hj r hr).2.2⟩⟩
/-- **The premises of `lost` on batch and signers are met** by each set of `T` holders, with the first attempt, kit and coin of a batch that it prepares. -/
theorem lost_met (h : Met p d X) (S : Finset p.Party) (hS : #S = p.T) : ∃ b, Plays.Fit X S b (36 * b) (128 * b) (36 * b) :=
  let ⟨b, e⟩ := (h.laid.often S hS.ge).nonempty
  ⟨b, by simp [h.laid.items], e.ge, hS⟩

end RobustTables.Witness
