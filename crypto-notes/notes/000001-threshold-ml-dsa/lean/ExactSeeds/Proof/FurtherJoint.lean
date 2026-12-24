import ExactSeeds.Proof.FurtherTie
import ExactSeeds.Proof.GameTheta
/-! # Many releases together

Carried parts are drawn afresh at `2 ε_k` for each attempt. Then each attempt has a nonce of its own, and gives the result of the
stock pass on this nonce unless a part overflows. -/
noncomputable section
namespace ExactSeeds.Proof.NoLie
open Classical Online Further Detach
open Common hiding law
open LowerBounds.Exact (law Plain fixedHash law_bind law_pure law_map law_sample prog_pure_bind)
open scoped ENNReal
variable {α : Type} (H : Bytes → Out) (S : Setting) (a : Rho × Mat) (s : Pair)
  (named : ℕ → Vec 6 ℤ) (pick : ℕ → List ℕ → Option ℕ)

/-- An attempt with no lie calls for one attempt. -/
theorem attemptOn_starts (nm : Vec 6 ℤ) (j : ℕ) (old : Option ℕ) (msg : Bytes) : Driver.Starts (attemptOn nm j old msg) 1 :=
  ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => .ite trivial ⟨le_rfl, fun _ => .ite trivial
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩
theorem pooled_starts {U : User α} {N : ℕ} (hU : U.Calls (fun _ => true) N) (u : ℕ × List ℕ) :
    Driver.Starts (Prod.fst <$> U.serve (pooled S named pick) u) N := by
  have := Prog.Calls.serve (h := pooled S named pick) (k := 1)
    (fun x t => (attemptOn_starts _ _ _ x).bind_le (fun _ => .pure _ 0) le_rfl) hU u
  rw [one_mul] at this
  exact this.map

/-- The driver's count is the game's, and the kept part of each attempt in the pool is free. -/
def Pool (u : ℕ × List ℕ) (st : State Truth) : Prop :=
  st.attempts.length = u.1 ∧ ∀ i ∈ u.2, ∃ h g m, st.attempts[i]? = some ⟨h, g, m⟩ ∧ g.Free
/-- The attempt whose kept part is carried. -/
def chosen (u : ℕ × List ℕ) : Option ℕ := (pick u.1 u.2).filter fun j => S.carry ∧ j ∈ u.2
/-- The count and the pool after an attempt. -/
def next (u : ℕ × List ℕ) (free : Bool) : ℕ × List ℕ :=
  (u.1 + 1, (if free then [u.1] else []) ++ u.2.filter fun j => some j ≠ chosen S pick u)
theorem pooled_eq (msg : Bytes) (u : ℕ × List ℕ) : pooled S named pick msg u =
    (fun r => (r.1, next S pick u r.2)) <$> attemptOn (named u.1) u.1 (chosen S pick u) msg := rfl
theorem Pool.carries {u : ℕ × List ℕ} {st : State Truth} (h : Pool u st) : ∃ o, Carries S st (chosen S pick u) o := by
  rcases e : chosen S pick u with _ | i
  · exact ⟨none, trivial⟩
  · have := (Option.filter_eq_some_iff.1 e).2
    rw [decide_eq_true_iff] at this
    obtain ⟨d, g, m, x⟩ := h.2 i this.2
    exact ⟨some d, this.1, g, m, x⟩
theorem Pool.next {u : ℕ × List ℕ} {st : State Truth} (h : Pool u st) (msg : Bytes) (y : Vec 5 ℤ) :
    Pool (next S pick u (result H S a s msg y).2) (after H S a s msg st (chosen S pick u) y) := by
  refine ⟨(after_length H a s msg _ _ _).trans (congrArg (· + 1) h.1), fun i hi => ?_⟩
  rcases List.mem_append.1 hi with hi | hi
  · split_ifs at hi with c
    · rw [List.mem_singleton.1 hi, ← h.1]
      exact ⟨_, after_last H a s msg st _ c⟩
    · cases hi
  · obtain ⟨p, n⟩ := List.mem_filter.1 hi
    obtain ⟨d, g, m, x, f⟩ := h.2 i p
    exact ⟨d, g, m, (after_get H a s msg (List.getElem?_eq_some_iff.1 x).1 (of_decide_eq_true n) y).trans x, f⟩

/-- One pass of the stock signer on a message. -/
theorem law_one (msg : Bytes) :
    law (Stock.sign (fixedHash H) 55 1 a s msg) = (nonce 5).map (passValue H a.2 s (muOf H a s msg)) := by
  rw [Stock.sign, digest_fixed, prog_pure_bind, firstSome, law_bind, law_stock H a.2 s _ split]
  refine (congrArg _ (funext fun o => ?_)).trans (PMF.bind_pure _)
  cases o <;> exact law_pure _

variable {S s named} (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) (hn : ∀ j k, 0 ≤ named j k ∧ named j k ≤ S.f * 1023)
include hn in
/-- One attempt for a user, in the game with nonces of their own. -/
theorem mean_pooled {β : Type} {u : ℕ × List ℕ} {st : State Truth} (h : Pool u st) (msg : Bytes)
    (f : Option Sig × ℕ × List ℕ → Asker β) (φ : β × State Truth → ℝ≥0∞) :
    mean (lawWith (step S (detached H S a s)) (pooled S named pick msg u >>= f) st) φ = mean (nonce 5) fun y =>
      mean (lawWith (step S (detached H S a s)) (f ((result H S a s msg y).1, next S pick u (result H S a s msg y).2))
        (after H S a s msg st (chosen S pick u) y)) φ := by
  obtain ⟨o, ho⟩ := h.carries S pick
  rw [mean_lawWith_seq, pooled_eq, mean_lawWith_map, ← h.1, detached_eq, mean_attemptOn H a s msg _ (hn _) ho, law_real_make,
    Option.elim_none, made_nonce, mean_map]
include k1 k2 hn in
theorem result_released (msg : Bytes) {y : Vec 5 ℤ} (hy : y ∈ (nonce 5).support) :
    (result H S a s msg y).1 = released H S a.2 s (muOf H a s msg) y :=
  Prog.ret.inj ((honest_result H a s msg k2 y (gate_range (hn 0) 0)).symm.trans (honest_eq H S a.2 _ k1 k2 (hn 0) hy 0))

include k1 k2 hn in
/-- With nonces of their own, each attempt costs the chance of an overflow on a stock pass. -/
theorem detached_le {φ : α → ℝ≥0∞} (h1 : ∀ x, φ x ≤ 1) (U : User α) {N : ℕ} (hU : U.Calls (fun _ => true) N) {u : ℕ × List ℕ}
    {st : State Truth} (h : Pool u st) :
    (mean (lawWith (step S (detached H S a s)) (U.serve (pooled S named pick) u) st) fun r => φ r.1.1) ≤
      mean (law (U.via (Stock.sign (fixedHash H) 55 1 a s))) φ + N * .ofReal (0.195356 * S.σ.delta + wide S.B a.2) := by
  induction U generalizing N u st with
  | ret x =>
    exact ((mean_lawWith_pure _ _ (x, u) st).trans ((congrArg (mean · φ) (law_pure x)).trans (mean_pure _ _)).symm).le.trans
      le_self_add
  | draw l k ih =>
    refine (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b (hU b) h).trans_eq ?_)
    rw [mean_add_const, Prog.via, LowerBounds.Exact.law_draw, mean_bind]
  | ask msg k ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N from hU.1)
    set e := ENNReal.ofReal (0.195356 * S.σ.delta + wide S.B a.2)
    let G (o : Option Sig) := mean (law ((k o).via (Stock.sign (fixedHash H) 55 1 a s))) φ
    have eG : mean (law ((Prog.ask msg k).via (Stock.sign (fixedHash H) 55 1 a s))) φ =
        mean (nonce 5) fun y => G (passValue H a.2 s (muOf H a s msg) y) := by
      refine (congrArg (mean · φ) (law_bind (Stock.sign (fixedHash H) 55 1 a s msg) _)).trans ?_
      rw [mean_bind, law_one, mean_map]
    refine (mean_pooled H a pick hn h msg (fun r => (k r.1).serve (pooled S named pick) r.2) _).le.trans ?_
    refine (mean_mono _ fun y _ => ih (result H S a s msg y).1 (N := N) (hU.2 _) (h.next H S a s pick msg y)).trans ?_
    rw [mean_add_const, eG, Nat.cast_succ, add_mul, one_mul, add_comm _ e, ← add_assoc]
    refine add_le_add_left (le_trans ?_ (add_le_add_right (mean_dropped H S a.2 (muOf H a s msg) k1 k2) _)) _
    refine mean_le_add_bad _ (fun _ => mean_le_one _ h1) fun y hy n => le_of_eq ?_
    rw [result_released H a k1 k2 hn msg hy, released]
    split_ifs with b
    · rw [not_not.1 fun c => n ⟨b, c⟩]
    · rfl
end ExactSeeds.Proof.NoLie

namespace ExactSeeds.Proof
open Online Further Detach NoLie
open Common hiding law
open LowerBounds.Exact (law fixedHash)
open scoped ENNReal
/-- **Many releases together.** -/
theorem joint : Joint := by
  intro H S a s named pick α U N k1 k2 hn hU
  have b1 : 0 ≤ 0.195356 * S.σ.delta + wide S.B a.2 :=
    add_nonneg (mul_nonneg (by norm_num) (Terms.delta_nonneg _)) (Terms.wide_nonneg _ _)
  have b2 := Terms.carried_nonneg S a.2
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [statDist_eq_excess]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg n0 (add_nonneg b1 b2)) (excess_le_of_means fun φ h1 => ?_)
  have d := detach H S a s α _ N (fun x _ => φ x) (pooled_starts S named pick hU (0, [])) fun x _ => h1 x
  rw [value_eq, value_eq, val, val, mean_lawWith_map (h := step S (detached H S a s))] at d
  rw [mean_played, mul_add, ENNReal.ofReal_add (mul_nonneg n0 b1) (mul_nonneg n0 b2), ← add_assoc, ENNReal.ofReal_mul n0,
    ENNReal.ofReal_natCast]
  exact d.trans (add_le_add_left (detached_le H a pick k1 k2 hn h1 U hU (u := (0, [])) ⟨rfl, fun _ h => nomatch h⟩) _)
end ExactSeeds.Proof
