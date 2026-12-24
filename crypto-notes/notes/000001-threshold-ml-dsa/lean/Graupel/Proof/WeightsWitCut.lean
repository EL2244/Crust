import Graupel.Proof.WeightsWit
open Common.Hop Quantum.ChainWit
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Proof.Weights.Wit
open Classical Function Common Graupel.Proof.Hops.Tool
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)
open Graupel.Proof.Hide (Ends worth_sure worth_ret worth_draw worth_new still_new chance_alike reading)
open scoped ENNReal
variable {S : Setup}

def tried (d : Dig) : Caller (Call.Reply coin) := fun _ =>
  .ask (.moment d 0 fun _ => {true}) fun u => .ask (.ora (.inr (d, one u))) fun y =>
  .ask (.test (d, if y = true then one u else two u u)) fun _ => .ret true
theorem half (b : Bool) : share (S := coin) {b} ≤ coin.eps := (share_one (S := coin) b).trans_le (by simp)
theorem half' (b : Bool) : Reshare.Range.chance (unif Bool) (· ∈ ({b} : Set Bool)) = 2⁻¹ := by
  rw [← ENNReal.ofReal_toReal (chance_fin _ _)]
  exact (congrArg _ (share_one (S := coin) b)).trans (by simp [ENNReal.ofReal_inv_of_pos])
theorem tried_chance (d : Dig) : (game coin).chance (tried d) = 3 / 4 := by
  have bit (b : Bool) : unif Bool b = 2⁻¹ := by simp
  rw [chance_game, tried, rest_moment, if_pos ⟨List.not_mem_nil, by simp [State.start], rare_of (half true)⟩, worth_draw]
  have one_u (u : Dig) : lazy (Ora.law coin) (rest (.ask (.ora (.inr (d, one (some u)))) fun y : Bool =>
      .ask (.test (d, if y = true then one (some u) else two (some u) (some u))) fun _ => .ret true)
      ((State.start coin).after d 0 (fun _ => {true}) u)) (fun _ => none) true = 2⁻¹ * 1 + 2⁻¹ * 2⁻¹ := by
    rw [rest_ora, worth_new _ rfl, avg, tsum_fintype]
    refine (Fintype.sum_bool _).trans (congrArg₂ _ (congrArg₂ _ (bit _) ?_) (congrArg₂ _ (bit _) ?_))
    · rw [if_pos rfl, rest_test, lazy_ask_some (V := Ora.Ans coin) _ (put_same ..)]
      exact (worth_ret ..).trans (by simp [State.tested, State.after, State.start, holds_one, indB])
    · rw [if_neg Bool.false_ne_true, rest_test]
      refine (test_new (S := coin) (A := {true}) (still_new _ (by simp [one, two]) rfl) fun w => ?_).trans (half' true)
      simp [State.tested, State.after, State.start, Holds, two]
  rw [congrArg (avg _) (funext one_u), avg_const, ENNReal.toReal_add (by simp) (by simp [ENNReal.mul_eq_top])]
  norm_num
open Quantum in
theorem slot_held : Slot := by
  let B : Quantum.Attacker Unit (Call coin) (Call.Reply coin) Bool := ⟨slot, unit 0, fun _ =>
    .ask (.moment 0 0 fun _ => {true}) fun u => .layer {0}
      (fun _ => .ask (.ora (.inr (0, one u))) fun y => .ret (if y = true then 1 else 0)) (.act 1 (ChainWit.measure reading) fun o =>
        .ask (.test (0, if o = 1 then one u else two u u)) fun _ => .ret true)⟩
  have e (i) : Alike (B.shadow i) (tried 0 i) := by
    refine .ask _ fun u => .ask _ fun y => ?_
    have (v : slot.X → slot.V) (h : v () = if y = true then 1 else 0) : Alike (.draw (born (ChainWit.measure reading)
        (shift (S := slot) {0} v (unit 0))) fun o => .ask (.test (0, if o = 1 then one u else two u u)) fun _ => .ret true)
        (.ask (.test (0, if y = true then one u else two u u)) fun _ => .ret true : Prog _ (Call.Reply coin) Bool) := by
      rw [shift_unit, born_unit, h]
      refine (Alike.sure _ _).trans ?_
      cases y <;> exact .ask _ fun _ => .ret _
    exact this _ (cons_one _ _)
  refine ⟨B, ⟨mass_unit 0, fun _ => ⟨le_rfl, fun u => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, (Finset.card_singleton _).le,
    le_rfl, (measure_keeps reading).trans (one_any _ _), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
    ((e ()).calls_iff 1).2 ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    (Hide.chance_alike _ _ _ e).trans (tried_chance 0), ?_⟩
  have a : √(1 / 2 : ℝ) ≤ 0.75 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have b : √(2 * (1 + 1) * Weights.mass) ≤ 0.01 := Real.sqrt_le_iff.2 ⟨by norm_num, by rw [Weights.mass]; norm_num⟩
  rw [closed, zero_mul, Real.sqrt_zero, Real.sqrt_one]
  refine (pow_le_pow_left₀ (by positivity) (show _ ≤ (0.77 : ℝ) by linarith) 2).trans_lt (by norm_num)

def run (c : Cut) (p : Prog (Wide S) Wide.Reply Bool) (s : Kept S) : X S Bool :=
  (p.serve (cutServe c) s).bind fun r => .ret (r.1 && r.2.won)
theorem chance_cut (c : Cut) (B : Caller (Wide.Reply (S := S))) : (cut c S).chance B =
    (lazy (Ora.law S) (run c (B ()) ⟨[], fun _ _ => ∅, false, none⟩) (fun _ => none) true).toReal := by
  rw [cut, Hop.box, chance_on]
  simp only [Bool.decide_eq_true]
  rfl
theorem run_moment (c d i bad k) (s : Kept S) : run c (.ask (.moment d i bad) k) s = if s.Opens c d bad then
    .draw (unif Dig) fun u => run c (k (some (s.shown.getD u))) (s.after c d i bad (s.shown.getD u)) else run c (k none) s := by
  rw [run, Prog.serve, cutServe]; split_ifs <;> rfl
theorem run_ora (c z k) (s : Kept S) : run c (.ask (.ora z) k) s = .ask z fun v => run c (k v) s := rfl
theorem run_peek (c k) (s : Kept S) : run c (.ask .peek k) s = if c = .early then
    .draw (unif Dig) fun u => run c (k (some u)) { s with shown := some u } else run c (k none) s := by
  rw [run, Prog.serve, cutServe]; split_ifs <;> rfl
def lift (s : State S) : Kept S := ⟨s.used, fun x _ => s.bad x, s.won, none⟩
theorem run_narrow (p : Prog (Wide S) Wide.Reply Bool) (s : State S) : run .nothing p (lift s) = rest (p.via narrow) s := by
  induction p generalizing s with
  | ret b => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s)
  | ask x k ih =>
    rcases x with z | _ | ⟨d, i, bad⟩ | x
    · exact congrArg _ (funext fun r => ih r s)
    · rw [run_peek, if_neg (by simp)]; exact ih ..
    · rw [run_moment, Prog.via, narrow]
      by_cases e : ∀ x y y', bad x y = bad x y'
      · obtain ⟨A, rfl⟩ : ∃ A : Sets S, bad = fun x _ => A x := ⟨_, funext₂ fun x y => e x y (Classical.arbitrary _)⟩
        rw [if_pos e]
        refine Eq.trans (if_congr (Q := s.Opens d A) (by simp [Kept.Opens, State.Opens, lift]) (congrArg _ (funext fun u => ?_)) (ih ..))
          (rest_moment d i A (fun r => (k r).via narrow) s).symm
        exact Eq.trans (congrArg _ (by simp [Kept.after, State.after, lift])) (ih ..)
      · rw [if_neg fun o => e (o.2.2.2.resolve_left (by simp)), if_neg e]; exact ih ..
    · exact congrArg _ (funext fun r => ih r (s.tested x r))
theorem uncut : Uncut := fun S B => by
  have e : (cut .nothing S).chance B = (game S).chance fun _ => (B ()).via narrow := by
    rw [chance_cut, chance_game, ← run_narrow]; rfl
  refine ⟨e, fun q n pos hq hn => e ▸ counted S pos _ q n ?_ ?_⟩
  · refine one_mul q ▸ calls_via hq ?_
    rintro (_ | _ | _ | _)
    exacts [calls_one _, trivial, calls_ite (calls_call _ le_rfl) trivial, calls_call _ le_rfl]
  · refine one_mul n ▸ calls_via hn ?_
    rintro (_ | _ | _ | _)
    exacts [calls_call _ le_rfl, trivial, calls_ite (calls_call _ le_rfl) trivial, calls_one _]
theorem controls : Controls := fun d => by
  have r (y : Drawn) : Rare text fun _ => {y} := rare_of ((share_one (S := text) y).trans_le one_rare)
  have m : (2 : ℝ) ^ 22 * mass ≤ 1 / 8 := by rw [mass]; norm_num
  have m' : 0 < mass := mass_pos
  have := eps_le
  refine ⟨⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ?_, ?_⟩,
    ⟨⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩, ?_, ?_⟩,
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩,
    ⟨⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
      ⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ?_, ?_⟩⟩
  any_goals (push_cast; linarith)
  all_goals rw [chance_cut, worth_sure fun g => ?_, ENNReal.toReal_one]
  · rw [reads, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, r, .inl rfl⟩]
    exact fun u _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Kept.after, holds_one]
  · rw [early, run_peek, if_pos rfl]
    intro u _
    beta_reduce
    rw [run_ora, Ends, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, fun _ => r _, .inr fun _ _ _ => rfl⟩]
    exact fun w _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Kept.after, holds_one]
  · rw [entry, run_ora, Ends, run_moment, if_pos ⟨.inr List.not_mem_nil, by simp, fun _ => r _, .inr fun _ _ _ => rfl⟩]
    exact fun w _ => by simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Kept.after]
  · rw [twice, run_moment, if_pos ⟨.inl rfl, by simp, fun _ => rare_of (half true), .inr fun _ _ _ => rfl⟩]
    intro u _
    beta_reduce
    rw [run_moment, if_pos ⟨.inl rfl, by simp [Kept.after], fun _ => rare_of (half false), .inr fun _ _ _ => rfl⟩]
    intro w _
    simp [run, Prog.serve, cutServe, Prog.bind, Functor.map, call, Ends, Kept.after, Holds, two]
    exact (Bool.eq_false_or_eq_true _).symm
theorem witnesses : Witnesses :=
  ⟨met_held, tight, reach_held, earlier_held, guess_held, slot_held, uncut, controls, eps_pos⟩
end Graupel.Proof.Weights.Wit
