import Graupel.Filter.Main
import Graupel.Proof.Delivery.Top
import Graupel.Witness.Builds.Value.Sum
open Graupel.Proof
/-! # Graupel: if all blocks pass, many attempts are live

The rounded w of an attempt is fixed before any call of H. So one of its 16 challenges is good with chance 0.434 or more,
and the mean number of live attempts bounds the chance of 20 or more from below. -/
noncomputable section
namespace Graupel.Builds.Value
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Tie
open Graupel.Reuse (random_mono fixed_mono)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {g : (z : Oracle) → z.Ans} {msg : Bytes}

/-! ## The calls that pick a challenge -/
def probe (pk : PK) (msg : Bytes) (w : Rounded) : Prog Oracle Oracle.Ans Bool :=
  digest (fun x => call (Oracle.H x)) pk msg >>= fun μ => each 16 (fun j => call (Oracle.H (rankedPoints pk.A μ w j))) >>= fun h =>
    each 16 (fun j => sampleInBall <$> call (Oracle.H (take 48 (h j)))) >>= fun c => pure (decide ((firstGood c).isSome = true))
theorem sure_probe (pk w) : Sure g (probe pk msg w) fun b => b = true → (pickOf g pk.A (digestOf g pk msg) w).isSome := by
  unfold probe
  with_reducible refine Sure.next (v := digestOf g pk msg) ?_ (Sure.next (sure_each_eq fun _ => sure_ask _)
    (Sure.next (sure_each_eq fun _ => Sure.image (sure_ask _)) (sure_pure.2 fun u => ?_)))
  · rfl
  · rw [pickOf, Option.isSome_map]
    exact of_decide_eq_true u
/-- The chance that one of 16 fresh challenges is good. -/
def found : ℝ≥0∞ := avg (each 16 fun _ => (unif Out).map sampleInBall) fun c => if (firstGood c).isSome = true then 1 else 0
theorem found_le : found ≤ 1 := avg_le_one' _ fun _ => by split_ifs <;> simp
theorem found_ge : 0.4344 ≤ found.toReal := by
  have both : found + Luck.challengeDraw none = 1 := by
    rw [Luck.challengeDraw, PMF.map_apply, found, avg, ← ENNReal.tsum_add, ← (each 16 fun _ => (unif Out).map sampleInBall).tsum_coe]
    exact tsum_congr fun c => by cases firstGood c <;> simp
  have real := congrArg ENNReal.toReal both
  rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top found_le) (PMF.apply_ne_top _ _), Luck.challengeDraw_none,
    ENNReal.toReal_one] at real
  have rate : 0.035 ≤ Luck.goodShare := Filter.rate
  have := pow_le_pow_left₀ (sub_nonneg.2 Luck.goodShare_le_one) (show 1 - Luck.goodShare ≤ 0.965 by linarith) 16
  norm_num at this ⊢
  linarith
theorem probe_low {pk : PK} (apart : Luck.Tie.Apart pk.A) (w) (T : Tab Oracle.Ans) (new : ∀ x, T (.H x) = none) :
    found ≤ lazy Oracle.dist (probe pk msg w) T true + clashμ := by
  rw [← lazy_via_ora _ (fun | .inl _ => none | .inr z => T z) T fun _ => rfl]
  have := hashes_low pk msg (fun μ j => rankedPoints pk.A μ w j) (fun μ j => ⟨_, rfl⟩)
    (fun μ i j e => apart _ (w1Encode_inj (List.append_cancel_left e))) (fun c => (firstGood c).isSome = true)
    (fun | .inl _ => none | .inr z => T z) new (le_refl found)
  simp only [probe, digest, Hop.via_bind, Hop.via_map, Hop.via_pure, Sign.Table.via_each, Sign.Table.via_call] at this ⊢
  exact this

/-! ## One attempt -/
variable (F msg) in
/-- The dealer and preprocessing, and then the calls that pick the challenge of attempt a. -/
def short (a : Attempt) : Prog Oracle Oracle.Ans Bool :=
  dealThen F (fun _ => prepare F 2 4 pair) >>= fun y => probe y.1.1.table.pk msg (rounded F y.2.2.state y.2.1.1 a)
theorem short_low (a) : found ≤ lazy Oracle.dist (short F msg a) (fun _ => none) true + clash + 1 / 2 ^ 370 := by
  have far : avg keyGenDist (fun κ => if Luck.Tie.Apart κ.table.A then 0 else 1) ≤ 1 / 2 ^ 370 := by
    rw [avg_keys fun A _ _ _ => if Luck.Tie.Apart A then 0 else 1]
    simp only [avg_const', ← ite_not (Luck.Tie.Apart _) (1 : ℝ≥0∞)]
    exact (avg_event _ fun A => ¬ Luck.Tie.Apart A).trans_le spread
  refine (le_avg_ite keyGenDist (fun κ => Luck.Tie.Apart κ.table.A) found_le).trans (add_le_add ?_ far)
  rw [short, dealThen, LawfulMonad.bind_assoc]
  have keys : Only (fun z => ∀ x, z ≠ .H x) keyGen :=
    fun _ _ => ⟨nofun, fun _ => ⟨nofun, fun _ => ⟨nofun, fun _ _ _ _ _ _ _ _ => trivial⟩⟩⟩
  refine low_mean Oracle.dist fun r m => ?_
  split_ifs with apart
  swap; · exact zero_le
  simp only [LawfulMonad.bind_assoc, Text.map_then]
  have draw {β : Type} (q : PMF β) : Only (fun _ => False) (sample q : Prog Oracle Oracle.Ans β) := fun _ => trivial
  refine low_any _ (draw _) fun co T₁ h₁ => low_any _ (draw _) fun K T₂ h₂ => low_any _ (no_hash soon_prepare _) fun y T₃ h₃ => ?_
  have new (x) : T₃ (.H x) = none := by
    rw [h₃ _ fun u => u x rfl, h₂ _ id, h₁ _ id]
    exact only_path _ keys _ r m _ fun u => u x rfl
  have := probe_low (msg := msg) (pk := r.1.table.pk) apart (rounded F y.2.state y.1.1 a) T₃ new
  exact this.trans (add_le_add_right le_add_self _)
theorem front_eq : front F msg = dealThen F (fun _ => prepare F 2 4 pair) >>= fun y =>
    (y.1, ·) <$> (rest F msg y.1.1.table.pk y.2.1).serve (model F 2 4).answer y.2.2 := by
  simp only [front, dealThen, opening_eq, Text.serve_then, LawfulMonad.bind_assoc, Text.map_then, Text.then_map]
theorem short_le (all : ∀ b, E.passes b) (a) : lazy Oracle.dist (short F msg a) (fun _ => none) true ≤
    avg (lazy Oracle.dist (front F msg) fun _ => none) fun y => if (guessAt F y.1.2 y.2.1 y.2.2.state a).isSome then 1 else 0 := by
  refine (Text.lazy_of_fixed (p' := front F msg >>= fun y => pure (guessAt F y.1.2 y.2.1 y.2.2.state a).isSome) _ fun g => ?_).trans_eq ?_
  swap
  · rw [bind_pure_comp, lazy_map, PMF.map, Hop.bind_true]
    refine congrArg _ (funext fun y => ?_)
    rw [comp_apply]
    cases (guessAt F y.1.2 y.2.1 y.2.2.state a).isSome <;> simp
  have ready : Sure g (dealThen F fun _ => prepare F 2 4 pair) fun y => ∃ co K, Prepared F g (dealtBy F 2 4 y.1.1 co K) y.2.1 y.2.2 :=
    sure_skip fun κ co _ K _ => sure_map.2 (Sure.mono (plays_batch (dealtBy F 2 4 κ co K) few many good) fun _ h =>
      ⟨co, K, h.resolve_left fun ⟨⟨_, fails⟩, _⟩ => fails (all _)⟩)
  rw [short, front_eq, LawfulMonad.bind_assoc, fixed_then, fixed_then]
  refine Hop.avg_le_avg fun y m => ?_
  obtain ⟨co, K, h⟩ := sure_support ready y m
  by_cases live : (pickOf g y.1.1.table.pk.A (digestOf g y.1.1.table.pk msg) (rounded F y.2.2.state y.2.1.1 a)).isSome
  swap; · with_reducible exact (fixed_false (sure_probe ..) live).trans_le zero_le
  with_reducible refine (PMF.coe_le_one ..).trans_eq (fixed_true (sure_bind.2 (sure_map.2 ?_))).symm
  refine Sure.mono (plays_rest (msg := msg) h) ?_
  rintro r ⟨⟨view, k, poised⟩, picks⟩
  rw [sure_pure, poised.guess, Option.isSome_map, picks]
  exact live

/-! ## All attempts -/
theorem often : Often := fun E F msg all => by
  let P (y : Point F Seen) : Prop := Answered 20 (guessAt F y.1.2 y.2.1 y.2.2.state) y.2.2.state
  refine le_trans ?_ (random_mono (p := front F msg >>= fun y => pure (P y)) fun g => ?_)
  swap
  · rw [game_eq]
    refine fixed_mono (sure_front.mono fun y h => ?_)
    by_cases u : P y
    · rw [fixed_one ((sure_tail h _).mono fun _ ⟨_, _, e⟩ => e.2 u)]; exact PMF.coe_le_one ..
    · exact (fixed_zero (p := pure (P y)) u).trans_le zero_le
  rw [Env.Pr, Out.law_random, bind_pure_comp, lazy_map, ← mean_ind_true, mean_map]
  have each (a : Attempt) := (short_low (F := F) (msg := msg) a).trans (add_le_add (add_le_add (short_le all a) clash_le) le_rfl)
  generalize lazy Oracle.dist (front F msg) (fun _ => none) = μ at each
  have count : ∑ a, avg μ (fun y => if (guessAt F y.1.2 y.2.1 y.2.2.state a).isSome then 1 else 0) ≤
      19 + 37 * mean μ fun y => ind (P y) := by
    rw [← avg_sum', ← mean_mul, ← mean_const μ 19, ← mean_add]
    refine mean_mono _ fun y _ => ?_
    rw [sum_boole, ind]
    split_ifs with u
    · exact le_of_le_of_eq (Nat.cast_le.2 ((card_le_univ _).trans_eq (Fintype.card_fin 56))) (by norm_num)
    · exact le_add_right (Nat.cast_le_ofNat.2 (Nat.le_of_lt_succ (not_le.1 u)))
  have total := (sum_le_sum (s := univ) fun a _ => each a).trans_eq (sum_add_distrib.trans (congrArg (· + _) sum_add_distrib))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  have most : mean μ (fun y => ind (P y)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
  have real := ENNReal.toReal_mono (by finiteness) (total.trans (add_le_add (add_le_add count le_rfl) le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at real
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at real
  have tiny : (1 : ℝ) / 2 ^ 370 ≤ 1 / 2 ^ 20 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two (by omega))
  have := found_ge
  generalize (1 : ℝ) / 2 ^ 370 = t at real tiny
  push_cast at real
  linarith
end Graupel.Builds.Value
