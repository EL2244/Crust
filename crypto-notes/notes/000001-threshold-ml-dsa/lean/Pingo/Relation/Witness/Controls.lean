import Pingo.Relation.Witness.Honest

/-! # Controls: false scores pass if a rule or a length is left out

In each case the early values allow scores in `[-2, 14]` only, or none at all, and a sent score passes that no allowed score
explains. One unit is `ln 2/256` nat, so 1,108 units are 3 nats and -3,324 units are -9 nats. -/
noncomputable section
namespace Pingo.Relation.Witness
open Finset Coin Scores

/-- No allowed score is the sent score `o` plus the mask `ρ` modulo `2¹³`. -/
def Wrong (r : Row) (g : ℤ) (o ρ : Score) : Prop := ∀ n ∈ scores r g, (n : Score) ≠ o + ρ

theorem wrong_of {o ρ : Score} (h : ∀ j : Fin 17, ((j.val - 2 : ℤ) : Score) ≠ o + ρ) : Wrong row 1 o ρ := fun n hn => by
  obtain ⟨h1, h2⟩ := scores_small n hn
  have := h ⟨(n + 2).toNat, by omega⟩
  rwa [show (((n + 2).toNat : ℕ) - 2 : ℤ) = n by omega] at this

/-- All masked values have their lengths, all equations but `skip` hold over the integers with the proved score `n`, and the
sent score is wrong. -/
def Slips (skip : Rule) (k : Pick) (o : Score) (n : ℤ) : Prop :=
  k.sent.Lengths row ∧ (values owner pieces k.sent).early = early k.g ∧
  (∀ ρ ≠ skip, left row (pub o) (values owner pieces k.sent) ρ = right row (pub o) (values owner pieces k.sent) ρ) ∧
  (values owner pieces k.sent).score (pub o) = n ∧ Wrong row k.g o (mask owner bits)

theorem slips {skip : Rule} {k : Pick} {o : Score} {n : ℤ} (s : k.sums = ({} : Pick).sums)
    (h : LengthsBut row [] (k.shared.masked
        ⟨fun _ => 6 * step kappaSize, fun e => 6 * step e.size, fun e => 6 * step e.size, ({} : Pick).sums⟩) ∧
      (∀ ρ ≠ skip, left' row o k ρ = right' row o k ρ) ∧ k.shared.score (pub o) = n) (w : Wrong row k.g o 5981) :
    Slips skip k o n := by
  rw [Slips, values_sent k s, left_eq, right_eq, mask_eq, Pick.sent, masks_eq]
  exact ⟨h.1.all, rfl, h.2.1, h.2.2, w⟩

/-- Without (R1), a direction thirty times too long proves the score 414. -/
theorem without_r1 : Slips .r1
    { g := 30, product := -57988042102590000, gap := -1360384786775429702, y1 := 14258370189042222386, y2 := 3517768316,
      z := 6157333708 } 2625 414 :=
  slips rfl (by decide +kernel) fun n hn => by simp [scores_long] at hn

/-- Without (R2) for `e₃`, the shell bits `e₀ = e₁₅ = 1` and `e₃ = -1` prove the score 19. -/
theorem without_r2 : Slips (.r2 3)
    { shell := 15, bent := Pi.single 2 (-1), radius := 94471, gap := 12161910735463138,
      root3 := ![2519686256, 31820, 160, 281], root4 := ![1, 0, 0], y1 := 14323114860385126246, y2 := 560616449,
      z := 229922203 } 2230 19 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R5), a pad ten times too long proves the score 132. -/
theorem without_r5 : Slips .r5
    { pad := -1734280, product := -18573205487273560, gap := -972082568937167558, root6 := ![3451167, 360, 5556],
      y1 := 14290095265428655943, y2 := 4736390050, z := 2858246251 } 2343 132 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R7), a free product proves the score 35. -/
theorem without_r7 : Slips .r7
    { product := -4958438509574920, gap := 2935450384259819066, y1 := 14019090493231251429, y2 := 3048203156,
      z := 3114136631 } 2246 35 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R10) for `β₀`, a sent score that is 1,000 too large passes with the honest proved score. -/
theorem without_r10 : Slips (.r10 0) { lift := 500 } 3224 13 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R3), the top shell proves the score 20. -/
theorem without_r3 : Slips .r3
    { shell := 15, radius := 98377, gap := 1685490865833020946, root4 := ![1, 0, 0], y1 := 14223603191774277884,
      y2 := 5288959720, z := 9925420592 } 2231 20 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R4), a radius of 200 proves the score 171. -/
theorem without_r4 : Slips .r4
    { radius := 200 * 2 ^ 12, gap := 1110852680396448954, y1 := 14279978065050169982, y2 := 3451858258, z := 2289782360 }
    2382 171 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R6), a pad of the other sign proves the score 35. -/
theorem without_r6 : Slips .r6
    { pad := -173428, product := -4958438509574920, gap := 2935450384259819066, y1 := 14019090493231251429,
      y2 := 3048203156, z := 3114136631 } 2246 35 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R8), a gap of zero proves a score of 3 nats. -/
theorem without_r8 : Slips .r8 { gap := 0, y1 := 14323120023788740558, y2 := 0, z := 0 } 3319 1108 :=
  slips rfl (by decide +kernel) (wrong_of (by decide +kernel))

/-- Without (R9), scores of 3 and of -9 nats pass. -/
theorem without_r9 : Slips .r9 { gap := 10099296894935680981050 } 3319 1108 ∧
    Slips .r9 { gap := -30778687972404685400006, carry := 2 } 7079 (-3324) :=
  ⟨slips rfl (by decide +kernel) (wrong_of (by decide +kernel)), slips rfl (by decide +kernel) (wrong_of (by decide +kernel))⟩

theorem score_eq (o : Score) (k : Pick) (s : k.sums = ({} : Pick).sums) (t : k.lift = 0 := by rfl) :
    k.shared.score (pub o) = o.val + 5981 - 2 ^ 13 * k.carry := by
  have : ∑ l : Fin 13, 2 ^ l.val * k.shared.beta l = 5981 := by
    simp only [Shared.beta, Pick.shared, s, t]; decide +kernel
  rw [Shared.score, this]; rfl

/-- With no length on `z`, every sent score meets all 37 equations over the integers, and so modulo the prime, while all other
masked values have their lengths. The sent score 3,319 is wrong. -/
theorem no_length_on_rest : (∀ o : Score, ∃ v : Sent, LengthsBut row [.z] v ∧ (values owner pieces v).early = early 1 ∧
    Holds row (pub o) (values owner pieces v)) ∧ Wrong row 1 3319 (mask owner bits) := by
  refine ⟨fun o => ?_, mask_eq ▸ wrong_of (by decide +kernel)⟩
  obtain ⟨η, hη⟩ : ∃ η : ℤ, η = 2 ^ 63 * (o.val + 5981 - 2 ^ 13) + row.half + 66000 * -1932934736753000 := ⟨_, rfl⟩
  let k : Pick := { gap := η, y1 := 0, y2 := 0, z := row.theta ^ 2 - η ^ 2 }
  refine ⟨k.sent, ⟨honest_lengths.kappa, honest_lengths.leaf, fun e he => ?_⟩, by rw [values_sent k rfl]; rfl, ?_⟩
  · cases e
    case z => simp at he
    case gap =>
      have := ZMod.val_lt o
      rw [Pick.sent, masks_eq]
      simp only [Fits, Shared.masked, Pick.shared, Later.size, Later.centre, step, k, hη, row]
      omega
    case y1 => rw [Pick.sent, masks_eq]; simp only [Shared.masked, Pick.shared, k]; decide +kernel
    case y2 => rw [Pick.sent, masks_eq]; simp only [Shared.masked, Pick.shared, k]; decide +kernel
    all_goals exact honest_lengths.later _
  · rw [values_sent k rfl]
    intro ρ
    have H := honest_holds ρ
    cases ρ
    case r8 => simp only [left, right, score_eq o k rfl]; simp only [Pick.shared, k, hη]; ring
    case r9 => simp only [left, right, Pick.shared, k]; ring
    all_goals rw [left_eq, right_eq] at H ⊢; exact H

/-- With no length on the carry, every sent score meets all 37 equations modulo the prime, with the honest values in all other
places. The sent score 3,319 is wrong. -/
theorem no_length_on_carry : (∀ o : Score, ∃ v : Sent, LengthsBut row [.carry] v ∧ (values owner pieces v).early = early 1 ∧
    (∀ e ≠ .carry, v.later e = honest.sent.later e) ∧ HoldsMod row (pub o) (values owner pieces v)) ∧
    Wrong row 1 3319 (mask owner bits) := by
  refine ⟨fun o => ?_, mask_eq ▸ wrong_of (by decide +kernel)⟩
  let k : Pick :=
    { carry := 1 + (o.val - 2224) * 18283333426326721042527962537687720801782803364868904978642380970976029442042 }
  refine ⟨k.sent, ⟨honest_lengths.kappa, honest_lengths.leaf, fun e he => ?_⟩, by rw [values_sent k rfl]; rfl,
    fun e he => ?_, ?_⟩
  · cases e
    case carry => simp at he
    all_goals exact honest_lengths.later _
  · cases e
    case carry => simp at he
    all_goals rfl
  · rw [values_sent k rfl, holdsMod_iff]
    intro ρ
    have same (h : left row (pub o) k.shared ρ = right row (pub o) k.shared ρ) :
        ((prime : ℕ) : ℤ) ∣ left row (pub o) k.shared ρ - right row (pub o) k.shared ρ := by
      rw [h, sub_self]; exact dvd_zero _
    have H := honest_holds ρ
    cases ρ
    case r8 =>
      have p : ((prime : ℕ) : ℤ) = 2 ^ 255 - 19 := by decide +kernel
      refine ⟨2 ^ 63 * 2587 * (o.val - 2224), ?_⟩
      simp only [left, right, score_eq o k rfl, p]
      simp only [Pick.shared, k, row]
      push_cast
      ring
    all_goals exact same (by rw [left_eq, right_eq] at H ⊢; exact H)

/-- With the prime added to one entry of the matrix, the honest tuple meets all equations modulo the prime and fails them over
the integers. -/
theorem range_needed : let P : Public := ⟨c, fun i t => matrix i t + if i = 256 ∧ t = 0 then ((prime : ℕ) : ℤ) else 0,
      3100000000, 2224⟩
    HoldsMod row P honest.shared ∧ ¬Holds row P honest.shared := by
  intro P
  have r7 : right row P honest.shared .r7 = right row (pub 2224) honest.shared .r7 + (prime : ℕ) * (173428 * -883) := by
    have key : honest.shared.key P = honest.shared.key (pub 2224) := rfl
    have last : honest.shared.key (pub 2224) 256 = 173428 := Fin.snoc_last (α := fun _ => ℤ) _ _
    have first : honest.shared.a 0 = -883 := by decide +kernel
    simp only [right, key]
    generalize honest.shared.key (pub 2224) = k at last
    simp only [P, pub, Int.cast_id, add_mul, sum_add_distrib, mul_add, ite_and, ite_mul, zero_mul, sum_ite_irrel,
      sum_ite_eq', mem_univ, if_true, sum_const_zero, mul_ite, mul_zero, last, first]
    ring
  have l7 : left row P honest.shared .r7 = right row (pub 2224) honest.shared .r7 := honest_holds .r7
  refine ⟨(holdsMod_iff _ _ _).2 fun ρ => ?_, fun h => ?_⟩
  · have H := honest_holds ρ
    cases ρ
    case r7 => rw [r7, l7]; exact ⟨-(173428 * -883), by ring⟩
    all_goals exact (sub_eq_zero.2 H).symm ▸ dvd_zero _
  · have := h .r7
    rw [r7, l7, left_eq_add] at this
    revert this
    decide +kernel

/-- A row with 21 signers and 10 corrupt ones, with the constants of the row 5 of 5 and the lengths of its formula. -/
def wide : Row := { row with T := 21, N := 21, f := 10, active := 21, extra := 58 }

/-- The tuple that wraps: `y₁` is close to the root of the prime. -/
def wrapped : Pick :=
  { gap := 10099296894935680981050, carry := 0, y1 := 240615969168004511545033772477624844980, y2 := 11329016582480414967,
    z := 8461976304391057324, sums := 0 }

/-- All pieces are zero but those of the mask of `y₁`, which are equal and under `17 W`. -/
def widePieces : Shared (Sets wide.T wide.f → ℤ) :=
  ⟨fun _ _ => 0, fun _ _ => 0, fun e _ => if e = .y1 then -1302344547229884342294884996847868 else 0, fun _ _ => 0⟩

/-- At 21 signers all premises of soundness hold but the bound on `T`, and a score of 3 nats passes modulo the prime. The
equations fail over the integers, and the sent score is wrong. -/
theorem past_the_prime : ∃ (i : Fin wide.T) (v : Sent),
    (dev wide ≤ 0.17 ∧ (wide.half : ℤ) = round (2 ^ 62 * (wide.Bt : ℝ) ^ 2 / (varpi ^ 2 * delta)) ∧
      (wide.theta : ℤ) = ⌊2 ^ 63 / delta * (delta + 0.0226 * dev wide + 1 / 10 ^ 5)⌋ ∧
      IsLeast {e | 2574 ^ 2 * wide.sets < 10 ^ 4 * 4 ^ e} (wide.extra - 44)) ∧
    (pub 1108).Ranged ∧ widePieces.Pieces i (fun _ _ => false) ∧ v.Lengths wide ∧
    HoldsMod wide (pub 1108) (values i widePieces v) ∧ ¬Holds wide (pub 1108) (values i widePieces v) ∧
    (values i widePieces v).early = early 1 ∧ Wrong wide 1 1108 (mask i fun _ (_ : Sets wide.T wide.f) => false) := by
  let i : Fin wide.T := ⟨0, by decide⟩
  have n0 : (wide.T - 1).choose wide.f = 184756 := by decide +kernel
  have m : masks i widePieces = ⟨fun _ => 0, fun _ => 0,
      fun e => 184756 * if e = .y1 then -1302344547229884342294884996847868 else 0, 0⟩ := by
    ext <;> simp only [masks, Shared.map, widePieces, value_const, n0] <;> simp
  have val : values i widePieces (wrapped.shared.masked (masks i widePieces)) = wrapped.shared :=
    undone _ _ _ _ _ (by rw [m]; rfl)
  have ρ : mask i (fun _ (_ : Sets wide.T wide.f) => false) = 0 := by simp [mask, maskBit, bitSum, value_without]
  have pos (k) : |(0 : ℤ)| < 17 * step k := by rw [step, abs_zero]; positivity
  refine ⟨i, wrapped.shared.masked (masks i widePieces), ⟨row_tuned.deviation, row_tuned.half, row_tuned.theta, ?_⟩,
    ranged _, ⟨fun _ _ _ => pos _, fun _ _ _ => pos _, fun e _ _ => ?_, fun _ _ _ => rfl⟩, ?_, ?_, ?_, by rw [val]; rfl, ?_⟩
  · rw [Row.sets, n0]
    refine ⟨by decide +kernel, fun e he => ?_⟩
    by_contra! c
    have : 4 ^ e ≤ 4 ^ 13 := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.1 c)
    simp only [Set.mem_setOf_eq] at he
    omega
  · simp only [widePieces]
    split_ifs with h
    · subst h; decide +kernel
    · exact pos _
  · exact LengthsBut.all (by rw [m]; decide +kernel)
  · rw [val, holdsMod_iff, left_eq, right_eq]; decide +kernel
  · rw [val, Holds, left_eq, right_eq]; decide +kernel
  · rw [ρ]; exact wrong_of (by decide +kernel)

end Pingo.Relation.Witness
