import RobustTables.Proof.Chosen

/-! # Controls for the count with the cheaters' choice

All attempts of a batch are worth 0 or all are worth 1, with equal chance. A first player tests the batches that are worth nothing and drops the first good one. It spends more
than the bound of `Spends` at the mean chance, and more than the bound of `Chosen` without the batches that events end. A second player strikes only lists of good attempts,
and drops the newest batch in the same event when this batch is good too. It spends more than the bound of `Chosen` with `f n₁` in place of `f n₁/p_f`. -/
noncomputable section
namespace RobustTables.Witness
open Common Finset Function Classical
open scoped ENNReal NNReal
namespace Picky

/-- The given number of events and length of lists, one message, half of each batch audited, and a mean chance of one half. -/
def rates (f longest : ℕ) : Rates := ⟨1, f, longest, 1, 1, 1 / 2⟩
/-- The worths of a batch: all 0 or all 1. -/
def worths : PMF (ℕ → ℝ≥0) := (fun b : Bool => fun _ => if b then 1 else 0) <$> unif Bool
/-- Tests `k` attempts, none of which passes, and goes on. -/
def tests (next : Prog Choice Choice.Reply Unit) : ℕ → Prog Choice Choice.Reply Unit
  | 0 => next
  | k + 1 => do let _ ← call (R := Choice.Reply) (.test (pure (false, false))); tests next k
/-- Asks for a batch of `2 m` clean attempts with `m` audited, and goes on in one way if it is good and in another if it is worth nothing. -/
def ask (m : ℕ) (good bad : Prog Choice Choice.Reply Unit) : Prog Choice Choice.Reply Unit := do
  let y ← call (R := Choice.Reply) (.batch (range (m + m)) ∅ m worths)
  if y.2 0 = 0 then bad else good
/-- An event that takes back no signature. -/
def strikes (drop : Bool) (lost : ℕ) (next : Prog Choice Choice.Reply Unit) : Prog Choice Choice.Reply Unit := do
  let _ ← call (R := Choice.Reply) (.strike drop lost false); next
/-- Asks for `k` batches that leave 24 attempts after the audit. It tests those that are worth nothing and drops the others. -/
def player : ℕ → Prog Choice Choice.Reply Unit
  | 0 => pure ()
  | k + 1 => ask 24 (strikes true 0 (player k)) (tests (player k) 24)
/-- Plays `k` rounds with batches that leave 100 attempts after the audit. A batch that is worth nothing is tested. Behind a good batch a second one is asked for, and then the good one is struck. The
second one is dropped in the same event if it is good, and tested if it is worth nothing. -/
def striker : ℕ → Prog Choice Choice.Reply Unit
  | 0 => pure ()
  | k + 1 => ask 100 (ask 100 (strikes true 100 (striker k)) (strikes false 100 (tests (striker k) 100))) (tests (striker k) 100)
variable {f L m spare : ℕ}
/-- The mean number of spent attempts after the play of `A` from the state `s`. -/
def spent (f L m spare : ℕ) (A : Prog Choice Choice.Reply Unit) (s : Shelf) : ℝ≥0∞ := mean (lawWith ((rates f L).choice m spare) A s) (·.2.spent)

/-- A mean over the worths is the mean of two values. -/
theorem mean_worths (g : (ℕ → ℝ≥0) → ℝ≥0∞) : mean worths g = (g (fun _ => 1) + g fun _ => 0) / 2 := by
  rw [worths, mean_map', mean_unif]; simp
/-- No move lowers the number of spent attempts. -/
theorem spent_grows (A : Prog Choice Choice.Reply Unit) (s : Shelf) : s.spent ≤ spent f L m spare A s := by
  refine le_mean _ fun y hy => Nat.cast_le.2 (lawWith_inv (Inv := fun t => s.spent ≤ t.spent) (fun x t ht z hz => ht.trans ?_) _ le_rfl y hy)
  cases x with
  | batch A U a v =>
    rw [Rates.choice] at hz
    split_ifs at hz
    · obtain ⟨K, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      obtain ⟨y, -, hz⟩ := (PMF.mem_support_bind_iff _ _ _).1 hz
      rw [(PMF.mem_support_pure_iff _ _).1 hz]; dsimp only; split_ifs <;> rfl
    · rw [(PMF.mem_support_pure_iff _ _).1 hz]
  | strike drop lost undo => rw [(PMF.mem_support_pure_iff _ _).1 hz]; dsimp only; split_ifs <;> simp
  | test o =>
    obtain ⟨_, _, _, _ | ⟨x, rest⟩, _⟩ := t
    · rw [(PMF.mem_support_pure_iff _ _).1 hz]
    · simp only [Rates.choice] at hz
      split_ifs at hz
      · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz; exact le_self_add
      · rw [(PMF.mem_support_pure_iff _ _).1 hz]
/-- Attempts that are worth nothing are all spent. -/
theorem tests_run (A : Prog Choice Choice.Reply Unit) (e g : ℕ) : ∀ k t, spent f L m spare (tests A k) ⟨0, e, t, .replicate k (true, 0), g⟩ =
    spent f L m spare A ⟨0, e, t + k, [], g⟩
  | 0, _ => rfl
  | k + 1, t => by
    rw [tests, spent, mean_lawWith_call_seq, List.replicate_succ]
    simp only [Rates.choice]
    rw [if_pos (by simp [rates]), mean_map', mean_pure']
    simpa [spent, add_assoc, add_comm 1] using tests_run A e g k (t + 1)
/-- With equal chance a batch puts `m` good attempts or `m` attempts that are worth nothing behind the stock. -/
theorem ask_run (hm : 1 ≤ m) (good bad : Prog Choice Choice.Reply Unit) (e t g : ℕ) {l : List (Bool × ℝ≥0)} (hl : l.length ≤ spare) :
    2 * spent f L m spare (ask m good bad) ⟨0, e, t, l, g⟩ =
      spent f L m spare good ⟨0, e, t, l ++ .replicate m (true, 1), m⟩ + spent f L m spare bad ⟨0, e, t, l ++ .replicate m (true, 0), m⟩ := by
  rw [spent, ask, mean_lawWith_call_seq, Rates.choice, if_pos, mean_bind', ← mean_mul]
  · refine (mean_congr _ fun K hK => ?_).trans (mean_const _ _)
    obtain ⟨u, c⟩ := Luck.mem_subsets (by simp) hK
    have n : #(range (m + m) \ K) = m := by rw [card_sdiff_of_subset u, c, card_range]; omega
    simp only [mean_bind', mean_pure', if_pos (disjoint_empty_right K), mean_worths, notMem_empty, not_false_eq_true, decide_true,
      List.map_const', length_toList, n, if_true, one_ne_zero, if_false]
    rw [ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
    rfl
  · refine ⟨empty_subset _, hm, by simp, by simp [rates], by simp, .inl rfl, hl, fun i _ => ?_, fun y hy i => ?_⟩
    · rw [mean_worths]; simp [rates]
    · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      cases b <;> simp [rates]
/-- An event within the rules drops the newest batch if asked, and spends the oldest attempts. -/
theorem strikes_run (drop : Bool) {lost e : ℕ} (hl : lost ≤ L) (he : e < f) (A : Prog Choice Choice.Reply Unit) (t g : ℕ) (l : List (Bool × ℝ≥0)) :
    spent f L m spare (strikes drop lost A) ⟨0, e, t, l, g⟩ = spent f L m spare A
      ⟨0, e + 1, t + min lost (if drop then l.take (l.length - g) else l).length, (if drop then l.take (l.length - g) else l).drop lost, if drop then 0 else g⟩ := by
  rw [spent, strikes, mean_lawWith_call_seq, Rates.choice, mean_pure']
  dsimp only
  rw [if_pos ⟨hl, he⟩]
  rfl
/-- A lower bound on the mean of two values. -/
theorem half {x y z : ℝ≥0∞} {a b c : ℕ} (h : 2 * z = x + y) (ha : a ≤ x) (hb : b ≤ y) (hc : 2 * c ≤ a + b) : c ≤ z :=
  (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 (le_trans (by exact_mod_cast hc) ((add_le_add ha hb).trans h.ge))

/-- What the first player spends at least in `k` rounds, with `j` events left. -/
def picks : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, 0 => (24 + picks k 0) / 2
  | k + 1, j + 1 => (picks k j + (24 + picks k (j + 1))) / 2
/-- The first player spends at least `picks k j` more attempts in the mean. -/
theorem picks_le : ∀ k j e t g, e + j = 1 → (t + picks k j : ℕ) ≤ spent 1 1 24 0 (player k) ⟨0, e, t, [], g⟩
  | 0, _, _, _, _, _ => le_of_eq_of_le (by rfl) (spent_grows _ _)
  | k + 1, j, e, t, g, h => by
    have bad : (t + 24 + picks k j : ℕ) ≤ spent 1 1 24 0 (tests (player k) 24) ⟨0, e, t, [] ++ .replicate 24 (true, 0), 24⟩ :=
      (picks_le k j e _ _ h).trans (tests_run _ _ _ _ _).ge
    rcases j with _ | j
    · exact half (ask_run (by norm_num) _ _ e t g le_rfl) (a := t) (le_of_eq_of_le (by rfl) (spent_grows _ _)) bad (by rw [picks]; omega)
    · refine half (ask_run (by norm_num) _ _ e t g le_rfl) (a := t + picks k j) ?_ bad (by rw [picks]; omega)
      rw [strikes_run true zero_le_one (by omega)]
      simpa using picks_le k j (e + 1) t 0 (by omega)
/-- What the second player spends at least in `k` rounds, with `j` events left. -/
def struck : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, 0 => (100 + struck k 0) / 2
  | k + 1, j + 1 => (150 + struck k j + (100 + struck k (j + 1))) / 2
/-- The second player spends at least `struck k j` more attempts in the mean. -/
theorem struck_le : ∀ k j e t g, e + j = 3 → (t + struck k j : ℕ) ≤ spent 3 100 100 100 (striker k) ⟨0, e, t, [], g⟩
  | 0, _, _, _, _, _ => le_of_eq_of_le (by rfl) (spent_grows _ _)
  | k + 1, j, e, t, g, h => by
    have bad : (t + 100 + struck k j : ℕ) ≤ spent 3 100 100 100 (tests (striker k) 100) ⟨0, e, t, [] ++ .replicate 100 (true, 0), 100⟩ :=
      (struck_le k j e _ _ h).trans (tests_run _ _ _ _ _).ge
    rcases j with _ | j
    · exact half (ask_run (by norm_num) _ _ e t g (Nat.zero_le _)) (a := t) (le_of_eq_of_le (by rfl) (spent_grows _ _)) bad (by rw [struck]; omega)
    · refine half (ask_run (by norm_num) _ _ e t g (Nat.zero_le _)) (a := t + 150 + struck k j) ?_ bad (by rw [struck]; omega)
      have len (x : Bool × ℝ≥0) : (List.replicate 100 x).length = 100 := List.length_replicate
      refine half (ask_run (by norm_num) _ _ e t 100 (len _).le) (a := t + 100 + struck k j) (b := t + 100 + 100 + struck k j) ?_ ?_ (by omega)
      · rw [strikes_run true le_rfl (by omega), if_pos rfl, if_pos rfl, List.nil_append, List.length_append, len, Nat.add_sub_cancel, List.take_left' (len _), len, min_self,
          List.drop_of_length_le (len _).le]
        exact struck_le k j (e + 1) _ 0 (by omega)
      · rw [strikes_run false le_rfl (by omega), if_neg Bool.false_ne_true, if_neg Bool.false_ne_true, List.nil_append, List.length_append, len, len,
          List.drop_left' (len _), tests_run]
        exact struck_le k j (e + 1) _ 100 (by omega)
end Picky
open Picky

/-- In three batches the first player spends at least 33 attempts in the mean. At these rates the bound of `Spends` is 7, the bound of `Chosen` without the batches that
events end is 32, and the bound of `Chosen` itself is 56. -/
theorem picky_spends : let r := rates 1 1; let head := (r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept)
    33 ≤ mean (lawWith (r.choice 24 0) (player 3) {}) (·.2.spent) ∧ head + r.f * r.longest = 7 ∧
      head + r.f * r.longest / r.accept + (24 + 0) * (1 - r.accept) / r.accept = 32 ∧
      head + r.f * r.longest / r.accept + ((r.f + 1) * 24 + 0) * (1 - r.accept) / r.accept = 56 :=
  ⟨le_trans (by norm_num [picks]) (picks_le 3 1 0 0 0 rfl), by norm_num [rates], by norm_num [rates], by norm_num [rates]⟩
/-- In twelve rounds the second player spends at least 830 attempts in the mean. At these rates the bound of `Chosen` with `f n₁` in place of `f n₁/p_f` is 814, and
the bound of `Chosen` itself is 1114. -/
theorem striker_spends : let r := rates 3 100; let head := (r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept)
    830 ≤ mean (lawWith (r.choice 100 100) (striker 12) {}) (·.2.spent) ∧
      head + r.f * r.longest + ((r.f + 1) * 100 + 100) * (1 - r.accept) / r.accept = 814 ∧
      head + r.f * r.longest / r.accept + ((r.f + 1) * 100 + 100) * (1 - r.accept) / r.accept = 1114 :=
  ⟨le_trans (by exact_mod_cast (by decide +kernel : 830 ≤ 0 + struck 12 3)) (struck_le 12 3 0 0 0 rfl), by norm_num [rates], by norm_num [rates]⟩
/-- The bound of `Chosen` fails if its last term pays for the stock that is left, and not for the `f` batches that events end. -/
theorem dropped_batches_count : ¬ ∀ (r : Rates) (β spare : ℕ) (A : Prog Choice Choice.Reply Unit), 0 ≤ r.ρ → 0 < r.pass → 0 < r.accept → r.accept ≤ 1 →
    mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ .ofReal ((r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept) + r.f * r.longest / r.accept +
      (β + spare) * (1 - r.accept) / r.accept) := fun h => by
  have k := picky_spends.1.trans (h (rates 1 1) 24 0 (player 3) (by simp [rates]) (by simp [rates]) (by simp [rates]) (by norm_num [rates]))
  rw [Nat.cast_ofNat, Nat.cast_zero, picky_spends.2.2.1] at k
  norm_num at k
/-- The bound of `Chosen` fails with `f n₁` in place of `f n₁/p_f`, since the lists that events end are chosen too. -/
theorem struck_lists_count : ¬ ∀ (r : Rates) (β spare : ℕ) (A : Prog Choice Choice.Reply Unit), 0 ≤ r.ρ → 0 < r.pass → 0 < r.accept → r.accept ≤ 1 →
    mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ .ofReal ((r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept) + r.f * r.longest +
      ((r.f + 1) * β + spare) * (1 - r.accept) / r.accept) := fun h => by
  have k := striker_spends.1.trans (h (rates 3 100) 100 100 (striker 12) (by simp [rates]) (by simp [rates]) (by simp [rates]) (by norm_num [rates]))
  rw [Nat.cast_ofNat, striker_spends.2.1] at k
  norm_num at k
/-- The bound of `Spends` fails for this process, where only the mean worth is bounded below. -/
theorem spends_fails_here : ¬ ∀ (r : Rates) (β spare : ℕ) (A : Prog Choice Choice.Reply Unit), 0 ≤ r.ρ → 0 < r.pass → 0 < r.accept → r.accept ≤ 1 →
    mean (lawWith (r.choice β spare) A {}) (·.2.spent) ≤ .ofReal ((r.n + r.f + r.f * r.pass * r.ρ) / (r.pass * r.accept) + r.f * r.longest) := fun h => by
  have k := picky_spends.1.trans (h (rates 1 1) 24 0 (player 3) (by simp [rates]) (by simp [rates]) (by simp [rates]) (by norm_num [rates]))
  rw [picky_spends.2.1] at k
  norm_num at k

end RobustTables.Witness
