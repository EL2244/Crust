import Graupel.Witness.Builds.Value.Often
import Graupel.Witness.Delivery.EveryBlock
import Graupel.Witness.Reuse.Count
open Graupel.Proof
/-! # Graupel: the claims on builds that form the encryption of v differently -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Every
open Graupel.Proof.Up.Sums.Wit (small_le q6_big)
open Graupel.Reuse (random_mono fixed_mono Few few_call few_pure few_each few_elim)
open scoped ENNReal
set_option maxRecDepth 100000
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {msg : Bytes}

/-! ## The change at party 1 -/
theorem small : Small := fun ok ct c r cap B short good pos ⟨v, J, e, eq, near, size⟩ => by
  let d : Coefficients := scale (n := 60) c ok
  have add : RingOk.element (e + d) = RingOk.element e + RingOk.element d := by
    simp only [RingOk.element, Pi.add_apply, add_smul, sum_add_distrib]
  refine ⟨v, J, e + d, ?_, near, ?_⟩
  · rw [ringElement, add, map_add, ← add_assoc, show Ideal.Quotient.mk _ (RingOk.element d) = _ from (Actual.turn_red c ok).symm,
      ← ringElement, ← eq]
    simp only [phase, Prod.fst_add, Prod.snd_add]
    ring
  · rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq] at size ⊢
    have old := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg pos (by norm_num [realQ])) size
    have new := Two.Rows.wide_le (v := d) (c := 512) fun i => by
      have := scale_short (good_short good) short i
      push_cast; linarith
    have room := mul_le_mul (small_le (x := -143) 143 (by norm_num)) q6_big (by positivity) (by positivity)
    rw [add, map_add]
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le ..).trans ?_) 2
    rw [add_mul]
    exact add_le_add old (new.trans (le_trans (by norm_num) room))
/-- The evaluator that passes every block, with the change at party 1. -/
def shifted : Evaluator := { searching with
  valueAt := fun i T b k c => searching.ctValue T b k c + if i = 1 then (0, challengeElement c) else 0 }
theorem shifted_right {κ : Keys} (h : secretsOf κ.table = (κ.sk, κ.s, κ.Γ)) (short : ∀ i, |κ.ok i| ≤ 1) : shifted.Right κ := by
  have old := searching_right h
  refine ⟨old.nonce, fun α k c i p good => ⟨?_, (old.test α k c i p good).2⟩, fun α k c v' i j _ _ => searching_alike.product _ _ i _ _⟩
  by_cases e : i = 1
  swap
  · have := (old.test α k c i p good).1
    rw [searching_alike.value] at this
    simpa only [shifted, e, if_false, add_zero] using this
  have block : shifted.eval κ.table α = ((κ.sk, κ.s, κ.Γ), α) := congrArg (·, α) h
  rw [block]
  simp only [shifted, e, if_true]
  obtain ⟨v, J, d, eq, near, size⟩ := small κ.ok (searching.ctValue κ.table ((κ.sk, κ.s, κ.Γ), α) k c) c _
    (2 ^ (-101.49 : ℝ) - 1 / Q) (2 ^ (-143 : ℝ)) short good (by positivity) (Two.Actual.Wit.gives _ _ (by
      have := small_le (x := -101.49) 102 (by norm_num)
      have := one_div_le_one_div_of_le (by positivity) big
      linarith) (by linarith [small_le (x := -143) 143 (by norm_num)]))
  refine ⟨v, J, d, eq, near, size.trans (pow_le_pow_left₀ (by unfold realQ; positivity)
    (mul_le_mul_of_nonneg_right ?_ (by norm_num [realQ])) 2)⟩
  rw [← two_mul, ← Real.rpow_one_add' zero_le_two (by norm_num)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem differ : Differ := by
  refine ⟨shifted, le_trans (MeasureTheory.measure_mono fun κ bad => ?_) rare, fun _ => trivial, fun T b k c => by simp [shifted]⟩
  exact fun good => bad (shifted_right (secretsOf_eq good.1 good.2) good.1.ok)

/-! ## The game with uniform pads -/
theorem padded_same (u keys x) (h : Plain True x) : primitives F keys x = primitives (padded F u) keys x := by
  rcases x with _ | _ | ⟨_, ⟨_, _, _ | _ | _ | _, _⟩ | _ | _⟩ <;> first | rfl | exact h.elim
variable (F) in
/-- The same point of the game, with the table u. -/
def under (u) (y : Point F Seen) : Point (padded F u) Seen := (y.1, y.2.1, carried (padded F u).prf y.2.2)
variable (F) in
/-- Step W2 with a table that is drawn after step W1. -/
def tailPadded (win : Event E) (y : Point F Seen) : Prog Oracle Oracle.Ans Prop :=
  sample (unif (Digest × Attempt × Digest → ValueShare)) >>= fun u => tail (padded F u) win (under F u y)
theorem front_padded (u) : front (padded F u) msg = under F u <$> front F msg := front_carried _ (padded_same u)
theorem ideal_eq (win) : ideal F win msg = (Env.random Oracle.dist).Pr (front F msg >>= tailPadded F win) := by
  have swap g : fixed g (sample (unif (Digest × Attempt × Digest → ValueShare)) >>= fun u => game (padded F u) win msg) =
      fixed g (front F msg >>= tailPadded F win) := by
    simp only [game_eq, front_padded, Text.map_then, Hop.fixed_bind, tailPadded, Text.fixed_sample]
    exact PMF.bind_comm ..
  exact le_antisymm (random_mono fun g => (congrArg (· True) (swap g)).le) (random_mono fun g => (congrArg (· True) (swap g)).ge)
theorem sure_forall {α ι : Type} {p : Prog Oracle Oracle.Ans α} {P : ι → α → Prop} (h : ∀ i, Sure g p (P i)) :
    Sure g p fun a => ∀ i, P i a := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b fun i => h i b m
  | ask z k ih => exact ih _ h
theorem sure_both : Sure g (front F msg) fun y => After F g msg y ∧ ∀ u, After (padded F u) g msg (under F u y) :=
  sure_front.and (sure_forall fun u => sure_map.1 (front_padded (F := F) u ▸ sure_front))
theorem sure_padded {y : Point F Seen} {u} (h : After (padded F u) g msg (under F u y)) (win : Event E) :
    Sure g (tail (padded F u) win (under F u y)) fun p =>
      ∃ s, Ended y.2.1 y.2.2.state s ∧ (p ↔ win (guessAt (padded F u) y.1.2 y.2.1 y.2.2.state) s) := sure_tail h win

/-! ## The variant -/
/-- A program that is right whenever the signers answer on a good key. -/
theorem answered_le {ε : ℝ} {n : ℕ} (pos : 0 ≤ ε) (right : E.Correct ε) (p : Point F Seen → Prog Oracle Oracle.Ans Prop)
    (h : ∀ g y, After F g msg y → (∀ u, After (padded F u) g msg (under F u y)) → E.Right y.1.1 →
      Answered n (guessAt F y.1.2 y.2.1 y.2.2.state) y.2.2.state → Sure g (p y) id) :
    real F (Answered n) msg - ε ≤ (Env.random Oracle.dist).Pr (front F msg >>= p) := by
  have one : real F (Answered n) msg ≤ (Env.random Oracle.dist).Pr (front F msg >>= p) +
      (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (¬ E.Right y.1.1)) := by
    rw [real, game_eq]
    refine random_le _ fun g => fixed_le (sure_both.mono fun y ⟨after, all⟩ => ?_)
    by_cases u : Answered n (guessAt F y.1.2 y.2.1 y.2.2.state) y.2.2.state
    swap
    · rw [fixed_zero ((sure_tail after _).mono fun _ ⟨_, _, e⟩ v => u (e.1 v))]; exact zero_le
    refine (PMF.coe_le_one ..).trans ?_
    by_cases good : E.Right y.1.1
    · rw [fixed_one (h g y after all good u)]; exact le_self_add
    · rw [fixed_one (p := pure (¬ E.Right y.1.1)) good]; exact le_add_self
  have two : (Env.random Oracle.dist).Pr (front F msg >>= fun y => pure (¬ E.Right y.1.1)) ≤
      (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ E.Right κ)) := by
    refine random_mono fun g => ?_
    rw [front, dealThen, LawfulMonad.bind_assoc]
    refine fixed_mono (sure_all _ fun κ => ?_)
    by_cases good : E.Right κ
    · refine (fixed_zero ?_).trans_le zero_le
      exact sure_bind.2 fun _ _ _ _ => sure_map.2 (sure_all _ fun _ => not_not.2 good)
    · rw [fixed_one (p := pure (¬ E.Right κ)) good]; exact PMF.coe_le_one ..
  have three : (Env.random Oracle.dist).Pr (keyGen >>= fun κ => pure (¬ E.Right κ)) ≤ ε := by
    rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    exact ENNReal.toReal_le_of_le_ofReal pos (le_trans (MeasureTheory.measure_mono fun κ bad => of_eq_true bad) right)
  linarith
theorem shows : Shows := fun E F n msg ε apart ignores pos right => by
  rw [ideal_eq]
  refine ⟨(answered_le pos right _ fun g y after _ good u => ?_).trans_eq (congrArg _ (game_eq _).symm),
    answered_le pos right _ fun g y after all good u => sure_skip' fun v => ?_⟩
  · exact (sure_tail after _).mono fun _ ⟨s, ended, e⟩ => e.2 (right_of after apart ignores good ended u)
  · exact (sure_padded (all v) _).mono fun _ ⟨s, ended, e⟩ =>
      e.2 (right_of (F' := padded F v) after apart ignores good ended (answered_same after u))

/-! ## The rule -/
theorem hidden : Hidden := fun E F n msg apart => by
  rw [ideal_eq, real, game_eq]
  refine random_most (by positivity) fun g => fixed_most (sure_both.mono fun y ⟨after, all⟩ => ?_)
  have bound : (1 / 2 ^ n : ℝ≥0∞) = .ofReal (1 / 2 ^ n) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [← bound]
  obtain ⟨short, a₀, K, e, failed | ⟨rid, view, x, k, h⟩⟩ := id after
  · rcases n with _ | n
    · exact (PMF.coe_le_one ..).trans (le_add_right (by simp))
    refine (fixed_zero (sure_skip fun u => (sure_padded (all u) _).mono fun _ ⟨s, _, e⟩ v => ?_)).trans_le zero_le
    have := (e.1 v).1
    rw [guess_failed failed] at this
    simp [Answered] at this
  let p := dealt F 2 4 y.1.1 a₀ K
  let L : Finset Attempt := {a | (y.2.1.2 a).isSome}
  let c (a : Attempt) : Pick := (y.2.1.2 a).getD default
  have pick a (m : a ∈ L) : y.2.1.2 a = some (c a) := by
    obtain ⟨v, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 m).2
    simp only [c, e, Option.getD_some]
  by_cases same : ∃ a ∈ L, named F (p 0) a (k 0 a, c a) = named F (p 1) a (k 1 a, c a)
  · obtain ⟨a, m, same⟩ := same
    refine (PMF.coe_le_one ..).trans (le_add_left (fixed_one ((sure_tail after _).mono fun _ ⟨s, ended, e⟩ => e.2 ?_)).ge)
    obtain ⟨ct, zero, one, names⟩ := h.formed apart ended a
    rw [pick a m] at zero one
    exact ⟨a, _, zero, _, one, fun u => good_ne (h.good (pick a m)) (left_eq_add.1 (congrArg Prod.snd u)),
      (names _).1.symm.trans (same.trans (names _).2)⟩
  let v := F.hash (.openers view y.2.1.1)
  let shift (a : Attempt) : ValueShare :=
    (2 ^ 8 * P4 * (((Q + 1) / 2 : ℕ) * coefficients (challengeElement (c a).2 * y.1.2) 0 : ZQ).val / Q : ℕ)
  have law := guess_eq v (h := fun a => if a ∈ L then named F (p 0) a (k 0 a, c a) else 0)
    (h' := fun a => if a ∈ L then named F (p 1) a (k 1 a, c a) else 1)
    (fun a => by
      by_cases m : a ∈ L
      · simpa only [if_pos m] using fun u => same ⟨a, m, u⟩
      · simp only [if_neg m]; exact fun u => absurd (congrFun u 0) (by decide)) L
    (fun a => bare F (p 0) v a (k 0 a, c a) + bare F (p 1) v a (k 1 a, c a) + shift a) fun a => form (c a).2 (ringElement y.1.1.ok)
  by_cases many : n ≤ #L
  swap
  · refine (fixed_zero (sure_skip fun u => (sure_padded (all u) _).mono fun _ ⟨s, _, e⟩ v => many ?_)).trans_le zero_le
    simpa only [Answered, h.guess, Option.isSome_map] using (e.1 v).1
  refine le_add_right (((fixed_draw _ fun u => ?_).trans_eq ((mean_ind_true _).symm.trans ((mean_map ..).trans law))).trans
    (ENNReal.div_le_div_left (pow_le_pow_right₀ one_le_two many) _))
  refine (sure_padded (all u) _).mono fun _ ⟨s, ended, e⟩ w a m => ?_
  have := (e.1 w).2 a _ ((h.guess a).trans (by rw [pick a m]; rfl))
  dsimp only at this
  rw [(ended 0 first).1, (ended 1 second).1, h.dealt first, h.dealt second, key_eq, sent_sum] at this
  rw [if_pos m, if_pos m, add_right_comm]
  exact this
/-- Three colours on the integers modulo Q, which differ on neighbours. -/
def colour (x : ZQ) : Fin 3 := if x = -1 then 2 else ⟨x.val % 2, by omega⟩
theorem colour_ne (x : ZQ) : colour (x + 1) ≠ colour x := by
  have wide : 2 < Q := by decide +kernel
  have : Fact (1 < Q) := ⟨by omega⟩
  unfold colour
  by_cases last : x = -1
  · rw [last, neg_add_cancel, if_neg (by decide +kernel), if_pos rfl]
    decide +kernel
  rw [if_neg last]
  split_ifs
  · exact fun u => by have := congrArg Fin.val u; dsimp only at this; omega
  · have lt : x.val + 1 < Q := by
      refine lt_of_le_of_ne x.val_lt fun u => last (eq_neg_of_add_eq_zero_left ?_)
      rw [← ZMod.natCast_zmod_val x, ← Nat.cast_succ, Nat.succ_eq_add_one, u, ZMod.natCast_self]
    have : (x + 1).val = x.val + 1 := by rw [ZMod.val_add_of_lt (by rwa [ZMod.val_one]), ZMod.val_one]
    exact fun u => by have := congrArg Fin.val u; dsimp only at this; omega
theorem met : Met := fun E apart => by
  obtain ⟨f⟩ : Nonempty ((Fin 256 → Fin 3) ↪ Digest) := Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_fun, Fintype.card_fin]; decide +kernel)
  refine ⟨fun | .ciphertext ct => f fun k => colour (coefficients ct.2 (k.castLE (by decide))) | _ => 0, fun prf msg => ?_⟩
  rw [real, game_eq]
  refine chance_zero _ fun g => sure_front.bind fun y after => (sure_tail after _).mono
    fun _ ⟨s, ended, e⟩ v => ?_
  obtain ⟨a, ct, zero, ct', one, -, same⟩ := e.1 v
  obtain ⟨-, a₀, K, -, failed | ⟨rid, view, x, k, h⟩⟩ := after
  · simp [(ended 0 first).2, liveAt, (failed.2 0 first).2.1] at zero
  obtain ⟨own, zero', one', -⟩ := h.formed apart ended a
  obtain ⟨c, pick, rfl⟩ := Option.map_eq_some_iff.1 (zero'.symm.trans zero)
  rw [one', pick] at one
  cases one
  obtain ⟨i, unit⟩ := good_unit (h.good pick)
  have := congrFun (f.injective same) i
  rw [Prod.snd_add, map_add, Pi.add_apply, coef_challenge] at this
  generalize coefficients (own c).2 (i.castLE (by decide)) = z at this
  rcases unit with u | u <;> rw [u] at this
  · exact colour_ne z (by simpa using this.symm)
  · exact colour_ne (z + -1) (by simpa using this)
theorem splits : Splits := by
  obtain ⟨E, right, all, apart⟩ := differ
  refine ⟨E, right, apart, all, fun hash prf msg => ?_⟩
  have reads := shows E ⟨cut hash, prf⟩ 20 msg _ apart (fun _ _ => rfl) (by positivity) right
  have := often E ⟨cut hash, prf⟩ msg all
  have : (2 : ℝ) ^ (-990 : ℝ) ≤ 2 ^ (-6 : ℤ) := by
    rw [← Real.rpow_intCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have tiny := this.trans (by norm_num : (2 : ℝ) ^ (-6 : ℤ) ≤ 1 / 64)
  exact ⟨by linarith [reads.2], by linarith [reads.1], hidden E _ 20 msg apart⟩

/-! ## Counts -/
theorem few_round {run x} : Few (Control.round F 2 4 run x pair.signers.toList) 128 := by
  have each (l : List Party) : Few (Control.round F 2 4 run x l) l.length := by
    induction l with
    | nil => trivial
    | cons j l ih => exact ((few_call _).bind fun _ => ih.bind (m := 0) fun _ => few_pure _).mono (by simp only [List.length_cons]; omega)
  exact (each _).mono (by simpa using card_le_univ pair.signers)
theorem moves : Short := fun E F pk share msg => by
  have code {α : Type} {p : Code E α} {n} (h : Few p n) : Few (asks F 2 4 (p.via (primitives F fun _ => 0))) n :=
    (h.via fun x => by cases x; exacts [few_call _, few_pure _, few_pure _]).via fun _ => few_call _
  have start : Few (requested F 2 4 pk pair univ msg pair.signers.toList) (512 + 128) := Few.bind
    (few_round.bind fun _ => few_round.bind fun _ => few_round.bind fun _ => few_round.bind (m := 0) fun _ => few_pure _)
    fun _ => few_round.map
  have front : Few (opening F pk msg) 17000 := by
    unfold opening
    refine (start.bind fun ⟨⟨rid, x⟩, r⟩ => (code (few_each fun _ => few_each (n := 1) fun _ => ?_)).bind fun _ =>
      (code (n := 2) ?_).bind fun _ => (code (few_each (n := 160) fun _ => ?_)).map).mono (by decide)
    · exact few_elim (few_pure _) fun _ => (few_call _).map
    · exact ⟨Nat.le_add_left 1 1, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
    · refine (Few.bind (n := 128 * 1) (m := 32) (few_each fun _ => Reuse.few_ite (few_call _).map (few_pure _)).map fun y => ?_).mono
        (by decide)
      cases y
      · exact few_pure _
      · refine Few.mono (n := 16 * 1 + (16 * 1 + 0)) ?_ (by decide)
        delta pickChallenge
        with_reducible refine Few.bind (few_each fun _ => ?_) fun _ => Few.bind (few_each fun _ => Few.map ?_) fun _ => few_pure _
        exacts [few_call _, few_call _]
  exact Few.mono (front.bind fun r => few_round.map) (by decide)
theorem claims : Claims := ⟨small, differ, shows, often, hidden, met, splits, fair, moves⟩
end Graupel.Builds.Value
