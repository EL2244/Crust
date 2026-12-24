import OracleKit.ClassicAtomic
import OracleKit.TwoLayers
import OracleKit.PartyBad
import OracleKit.Games
/-! Runs that meet the hypotheses of S4 and of the classical form of K3c. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]

variable (pt : Bool × Y ↪ X)
theorem two_union (U : Finset X) (x : X) :
    ((unif Y).mean fun s => 𝔼 G : X → Y, if ∃ j, x ∈ (two pt U s).nth G j then 1 else 0) ≤ 2 / Fintype.card Y := by
  have := add_le_add (two_mass pt U 0 x) (two_mass pt U 1 x)
  simp only [unif_mean, ← expect_add_distrib] at this ⊢
  refine (expect_le_expect fun s _ => expect_le_expect fun G _ => ?_).trans (this.trans_eq (by ring))
  by_cases k : ∃ j, x ∈ (two pt U s).nth G j
  swap; · rw [if_neg k]; split_ifs <;> norm_num
  obtain ⟨j, m⟩ := k
  rw [if_pos ⟨j, m⟩]
  match j with
  | 0 => rw [if_pos m]; split_ifs <;> norm_num
  | 1 => rw [if_pos m]; split_ifs <;> norm_num
  | j + 2 =>
    unfold two at m
    by_cases a : pt (false, s) ∈ U <;> by_cases b : pt (true, G (pt (false, s))) ∈ U <;> simp [a, b, Lay.nth] at m
theorem many_paidList (V hV inp) : ∀ (N U) (c : Cfg X Y M C n T), c.cl = U →
    PaidList (many pt V hV inp N U) c (N * (2 / Fintype.card Y))
  | 0, U, c, _ => .step fun _ => .stop (by simp [Op.bound])
  | N + 1, U, c, cl => .step fun _ => .step fun e => .run _ _ _ 2 _ (by positivity)
      (fun s => by simpa [Cfg.next, cl] using two_ok pt U s) (two_union pt U) fun s π => .step fun _ => by
    simp only [Op.bound, sub_zero, Nat.cast_succ, add_mul, one_mul, add_sub_cancel_right]
    exact many_paidList V hV inp N _ _ (((two pt U s).fin_eq _ π).1.trans (by simp [Cfg.next, Op.draw, cl]))

/-- Any round, and then an open call. -/
theorem round_then_ask [Inhabited M] [Inhabited C] (inp : M → Fin n → Option X) (x : X) (j : Fin n) :
    (.round inp ⨾ .ask x j (fun _ => .stop) .stop : Prog X Y M C n T).Depth (1 + 1) ∧
    (.round inp ⨾ .ask x j (fun _ => .stop) .stop : Prog X Y M C n T).All
      (fun c o => ∀ inp, o = .round inp → 1 ≤ c.rounds → ∀ m, wid (inp m) = 1) .start := by
  have w1 : wid (fun i => if i = j then some x else none) = 1 := by
    rw [wid, card_eq_one]; exact ⟨j, by ext i; by_cases e : i = j <;> simp [e]⟩
  refine ⟨⟨fun _ => Nat.zero_lt_two, fun _ => ⟨False.elim, fun _ => ⟨fun _ => Nat.one_lt_two, fun e => ?_⟩⟩⟩,
    ⟨fun _ _ k => absurd k Nat.zero_lt_one.not_ge, fun _ => ⟨nofun, fun _ => ⟨fun _ k _ _ => by cases k; exact w1, fun e => ?_⟩⟩⟩⟩
  all_goals cases e
  exacts [trivial, ⟨False.elim, fun _ => trivial⟩, trivial, ⟨nofun, fun _ => trivial⟩]

end OracleKit
