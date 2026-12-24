import Graupel.Flat.Proof.Seals.Via
import Graupel.Proof.CommitTop
import Graupel.Proof.UpCountBase
import Common.Tools.Calls
/-! # Flat Graupel: commitments to the coin are opened late -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Hop
open Graupel.Proof
open Graupel.Proof.Up (Counts steps_of calls_then calls_narrow unmarked)
variable {E : Evaluator} (F : Primitives E) (T : ℕ) (C : Finset Party) {Q : Type} {R : Q → Type} {c : Q → Bool} {d a w : ℕ}

section
variable {up : (z : Top) → Prog Q R z.Ans} (h : ∀ z, Law.Calls c (up z) d)
include h
theorem calls_dealing : Law.Calls c (dealing F T up) (d * 8) := by
  rw [show dealing F T up = (dealing F T call).via up by simp only [via_dealing, via_call]]
  refine calls_via (c := fun _ => true) (n := 8) (k := d) ?_ fun z => (mul_one d).symm ▸ h z
  have le (n : ℕ) : 1 ≤ n + 1 := Nat.le_add_left ..
  exact fun _ _ _ _ => ⟨le 7, fun _ => ⟨le 6, fun _ => ⟨le 5, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨le 4, fun _ => ⟨le 3, fun _ => ⟨le 2, fun _ => ⟨le 1, fun _ => ⟨le 0, fun _ _ _ => trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem calls_ending (k o l) : Law.Calls c (ending F C k up o l) (d * 6) := by
  rw [show ending F C k up o l = (ending F C k call o l).via up by simp only [via_ending, via_call]]
  refine calls_via (c := fun _ => true) (n := 6) (k := d) (Law.calls_map.2 ?_) fun z => (mul_one d).symm ▸ h z
  rcases o with _ | f
  · trivial
  · refine calls_add (n := 4) (m := 2) (Prog.Calls.verify (k := 1) (fun _ => .call_one _) ..).law fun _ => ?_
    refine calls_add (n := 2) (m := 0) (Prog.Calls.digest (k := 1) (fun _ => .call_one _) ..).law fun _ => ?_
    trivial
theorem calls_matrices (τ id y r v) : Law.Calls c (matrices (fun z => up (.inner z)) τ id y r v) (5 * d) :=
  calls_le (calls_each fun _ => h _) (fun _ => calls_add (m := 0) (h _) fun _ => trivial) (by omega)
variable {draw : (x : PrfCall) → Prog Q R x.Ans} {pad : (m : Masked) → Context → Finset Party → Party → Prog Q R m.Pad}
  (hd : ∀ x, Law.Calls c (draw x) 0) (hp : ∀ m x S j, Law.Calls c (pad m x S j) 0) {σ : Type}
  {lot : (x : Commit.Call seals) → σ → Prog Q R (x.Reply × σ)} (hl : ∀ x s, ¬ x.isOra → Law.Calls c (lot x s) a)
include hd hp hl
theorem calls_sending (room : a + 5 * d ≤ w) (k x s) (hx : ¬ x.isOra) : Law.Calls c (sending F C k lot up draw pad x s) w := by
  have le : a ≤ w := by omega
  have zero {α β : Type} {p : Prog Q R α} {f : α → Prog Q R β} (u : Law.Calls c p 0) (v : ∀ y, Law.Calls c (f y) 0) :
      Law.Calls c (p >>= f) 0 := calls_add (n := 0) (m := 0) u v
  have noise (j) (x : Place E) (m y v) : Law.Calls c (noised C k draw j x m y v) 0 := Law.calls_map.2 (hd _)
  cases x <;> simp only [sending]
  case ora => exact (hx rfl).elim
  case hash => trivial
  case coin n _ _ _ => cases handle n; exacts [trivial, calls_then (hl _ _ Bool.false_ne_true) le]
  case reveal n _ _ _ _ => cases handle n; exacts [trivial, calls_then (hl _ _ Bool.false_ne_true) le]
  case test => exact calls_then (hl _ _ Bool.false_ne_true) le
  case fix => exact calls_then (zero (Law.calls_map.2 (noise ..)) fun _ => Law.calls_map.2 (hp ..)) (Nat.zero_le _)
  case opens => exact calls_then (zero (noise ..) fun _ => Law.calls_map.2 (hp ..)) (Nat.zero_le _)
  case tell => exact calls_then (zero (noise ..) fun _ => Law.calls_map.2 (hp ..)) (Nat.zero_le _)
  case close =>
    exact calls_then (calls_add (m := 0) (calls_matrices h ..) fun _ => zero (noise ..) fun _ => zero (noise ..) fun _ =>
      zero (Law.calls_map.2 (noise ..)) fun _ => zero (hp ..) fun _ => zero (hp ..) fun _ => trivial) (by omega)
end
theorem steps_shares {c : Commit.Call seals → Bool} (up : ∀ z, (c (.ora (.inl z))).toNat ≤ d)
    (sent : ∀ x : Commit.Call seals, ¬ x.isOra → (c x).toNat ≤ a) (room : a + 8 * d ≤ w) :
    (shares F T C).Steps Op.isOra (onBelow c) (fun _ => True) w := by
  have lot (x : Commit.Call seals) {n} (h : (c x).toNat ≤ n) : Law.Calls (onBelow c)
      (call (Sum.inl x) : Prog (_ ⊕ PrfCall) (Two (Commit.Call.Reply seals) PrfCall.Ans) x.Reply) n := calls_call _ h
  have own (x : PrfCall) : Law.Calls (onBelow c)
      (call (Sum.inr x) : Prog (_ ⊕ PrfCall) (Two (Commit.Call.Reply seals) PrfCall.Ans) x.Ans) 0 := calls_call _ le_rfl
  refine steps_of (fun _ => calls_then (calls_dealing F T fun z => lot _ (up z)) (by omega)) (fun x s hx => Law.calls_map.2 ?_)
    fun _ _ => Law.calls_mono (calls_ending F C (fun z => lot _ (up z)) ..) (by omega)
  refine calls_sending F C (a := a) (fun z => lot _ (up z)) own (fun _ _ _ _ => ?_) (fun x _ hx => ?_) (by omega) _ x _ hx
  · exact Law.calls_map.2 (calls_each (n := 0) fun _ => calls_ite (own _) trivial)
  · exact Law.calls_map.2 (lot x (sent x hx))
theorem counts_shares : Counts (shares F T C) Op.isOra Commit.Call.isOra id 8 1 where
  some := ⟨(lazy Top.dist (dealing F T call) fun _ => none).support_nonempty.choose, ⟨[], []⟩, ()⟩
  profile x s hx := by
    cases x <;> try cases hx
    exact ⟨call (Sum.inl (Commit.Call.ora _)), rfl, fun _ => weigh_below rfl le_rfl⟩
  calls := steps_shares F T C (d := 1) (a := 0) (fun _ => le_rfl) (fun _ hx => unmarked hx) le_rfl
  sends := steps_shares F T C (d := 0) (a := 1) (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) le_rfl

set_option exponentiation.threshold 600 in
theorem seal_terms {j y : ℝ} (two : 2 ≤ j) (pos : 0 ≤ y) (m : y ≤ j) :
    let e := j * (2 ^ 64 / 2 ^ 384) + (2 ^ 64) ^ 2 / 2 ^ 385 + (max 0 (j * (2 ^ 64 / 2 ^ 512)) + 2 ^ 64 * (y + 2 ^ 64) / 2 ^ 512) +
      j * (j - 1) / 2 / 2 ^ 512
    0 ≤ e ∧ e ≤ (j + 2 ^ 64) / 2 ^ 319 + (j + 2 ^ 64) ^ 2 / 2 ^ 512 + 1 / 2 ^ 257 := by
  have a : (0 : ℝ) ≤ j := by linarith
  have b : (0 : ℝ) ≤ j - 1 := by linarith
  refine ⟨by positivity, ?_⟩
  rw [max_eq_right (by positivity)]
  nlinarith [mul_nonneg a a]
theorem sealed : Seals := fun E F T C B n M calls sends => by
  intro k
  have c := counts_shares F T C
  have gains := c.gains sends le_rfl ((Pass.meets _ _ _ _ _).1 B n calls)
  have tests : Law.Calls Commit.Call.tests ((shares F T C).run B ()) (M + 2) :=
    calls_narrow (fun y hy => by cases y <;> first | rfl | cases hy) (Law.calls_mono (c.sent sends ()) (one_mul _).le)
  have μ : 0 ≤ Commit.eSeed seals := by unfold Commit.eSeed; positivity
  obtain ⟨j, hj⟩ : ∃ j : ℝ, j = n + 9 * (M + 2) := ⟨_, rfl⟩
  have e : ((1 : ℕ) * n + (M + 2 + 1 * (8 * (M + 2)) : ℕ) : ℝ) = j := by rw [hj]; push_cast; ring
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have two : 2 ≤ j := by linarith
  have near := Commit.bound seals _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains)
    (by simp only [Gains.under, Gains.counted]; positivity) le_rfl
    (by simp only [Gains.under, Gains.counted, id, e]; have : 0 ≤ j - 1 := by linarith
        positivity)
  have card : (Fintype.card (Commit.Handle seals) : ℝ) = 2 ^ 64 := by simp; norm_num
  simp only [Gains.under, Gains.counted, id, e, add_zero, Commit.eSeed, Commit.twoSeeds, Commit.eSeal, Commit.twoSeals, card,
    Nat.cast_pow, Nat.cast_ofNat] at near
  have main := chains.2.2.2 _ _ _ _ (chance_nonneg ..) near
  have terms := seal_terms two (y := (M + 2 : ℕ)) (Nat.cast_nonneg _) (by push_cast; linarith)
  rw [add_zero, Real.sq_sqrt (add_nonneg (chance_nonneg ..) terms.1)] at main
  exact main.trans (add_le_add_right (terms.2.trans_eq (by rw [hj])) _)
end Graupel.Flat
