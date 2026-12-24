import Sylvanite.Proof.Math.Quantum.Dev
/-! The expected number of tests that pass, for the games of Guess.lean. -/
set_option linter.unusedSectionVars false
open ENNReal
namespace Sylvanite
namespace Quantum
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α Dg β : Type} (dg : ∀ q, R q → Option Dg) {p κ : ℝ≥0∞}

/-- The state counts the tests that have passed. -/
noncomputable def counter : ∀ x : (Op R M ⊕ AP R) ⊕ Test Q Dg β p, ℕ →
    Game R M (SumR (SumR OpR APR) (fun _ => Bool) x × ℕ)
  | .inl x, b => (·, b) <$> Comp.ask (Q := Op R M ⊕ AP R) (R := SumR OpR APR) x
  | .inr t, b => (fun v => (v, b + v.toNat)) <$> inGame (reads (runTest dg t))

theorem count_step (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ) (t : Test Q Dg β p)
    {L ψ} (h : OnGood (DigInj dg) L ψ) {K : Bool × Log Q R → Vec (Bas R M) → ℝ≥0∞} {d e : ℝ≥0∞}
    (h₁ : ∀ L φ, OnGood (DigInj dg) L φ → K (true, L) φ ≤ (d + e) * nsq φ)
    (h₀ : ∀ L φ, OnGood (DigInj dg) L φ → K (false, L) φ ≤ e * nsq φ) :
    wp ((inGame (reads (runTest dg t))).sim (coN (DigInj dg)) L) K ψ
      ≤ (d * (rt p + rt (2 * κ)) ^ 2 + e) * nsq ψ := by
  classical
  have e₁ : (inGame (reads (runTest dg t)) : Game R M Bool) = .sample t.1.1 fun b =>
      .query (.inr (.ask (t.1.2.1 b))) fun r => .pure (decide (dg _ r = some t.1.2.2)) := rfl
  rw [e₁, wp_sim_sample, add_mul, mul_assoc]
  refine (ex_le_add _ (g := fun b => d * passW dg L t.1.2.2 ψ (t.1.2.1 b)) fun b _ => ?_).trans
    (add_le_add ?_ le_rfl)
  swap
  · rw [ex_const_mul]
    exact mul_le_mul_right ((ex_map ..).ge.trans (ex_passW_le dg hκ t h)) _
  generalize t.1.2.1 b = q
  rw [wp_sim_query, wp_coN]
  refine (wp_mono (cread q L) (g := fun o φ => d * (if dg q o.1 = some t.1.2.2 then nsq φ else 0)
    + e * nsq φ) (fun o φ => ?_) ψ).trans ?_
  · show K (decide (dg q o.1 = some t.1.2.2), o.2) _ ≤ _
    by_cases c : dg q o.1 = some t.1.2.2
    · rw [if_pos c, decide_eq_true c, ← add_mul]
      exact (h₁ _ _ (onGood_proj _ _ _)).trans (by gcongr; exact nsq_proj_le ..)
    · rw [if_neg c, mul_zero, zero_add, decide_eq_false c]
      exact (h₀ _ _ (onGood_proj _ _ _)).trans (by gcongr; exact nsq_proj_le ..)
  · rw [wp_add, wp_const_mul]
    exact add_le_add le_rfl (wp_mul_nsq_le (co_sub (.inr (.ask q)) L) _ _)

variable {ε a : ℝ≥0∞}

theorem count_aux (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (hε : (1 + ε) * (rt p + rt (2 * κ)) ^ 2 ≤ ε)
    (c : GameT R M Dg β p α) {n : ℕ} (hn : c.Budget failed n) (k : ℕ) {L ψ}
    (h : OnGood (DigInj dg) L ψ) :
    wp ((c.sim (counter dg) k).sim (coN (DigInj dg)) L) (out fun o => min 1 (o.1.2 * a)) ψ
      ≤ (k + n * ε) * a * nsq ψ := by
  classical
  induction c generalizing n k L ψ with
  | pure x =>
    show min 1 (k * a) * nsq ψ ≤ _
    gcongr
    exact (min_le_right ..).trans (by gcongr; exact le_self_add)
  | sample P f ih =>
    rw [sim_sample, wp_sim_sample]
    exact ex_le_of_le P fun b _ => ih b (hn b) k h
  | query x f ih =>
    rw [sim_query, wp_sim_bind]
    rcases x with x | t
    · rw [counter, wp_sim_map, sim_ask, wp_coN]
      refine le_trans (wp_mono _ (fun o φ => ?_) _) (wp_mul_nsq_le (co_sub x L) _ _)
      exact (ih o.1 ((hn o.1).2.mono (Nat.sub_le _ _)) k (onGood_proj _ _ _)).trans
        (by gcongr; exact nsq_proj_le ..)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, by have := (hn false).1; simp [failed, onR] at this; omega⟩
      rw [counter, wp_sim_map]
      refine (count_step dg hκ t h (d := (1 + ε) * a) (e := (k + m * ε) * a)
        (fun L φ hφ => (ih true (hn true).2 (k + 1) hφ).trans (le_of_eq ?_))
        fun L φ hφ => ih false (hn false).2 k hφ).trans ?_
      · simp only [failed, onR, if_true, Nat.sub_zero]
        push_cast; ring
      · rw [mul_right_comm]
        grw [hε]
        exact le_of_eq (by push_cast; ring)

theorem counter_cost {w : Op R M ⊕ AP R → ℕ} {k : ℕ} (hw : ∀ q, w (.inr (.ask q)) ≤ k)
    (x : (Op R M ⊕ AP R) ⊕ Test Q Dg β p) (b) :
    (counter dg x b).Cost w (Sum.elim w (fun _ => k) x) := by
  rcases x with x | t
  · exact (Cost.ask _).map _
  · simp only [counter, runTest, inGame, reads, askP, subst_bind, subst_coin, subst_map, subst_ask]
    exact ((Cost.coin _ 0).bind' (m := k) (fun q => ((Cost.ask _).mono (hw _)).map _) (by simp)).map _

/-- **Counting.** About `ε` tests pass for each failure allowed. -/
theorem count_le (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (hε : (1 + ε) * (rt p + rt (2 * κ)) ^ 2 ≤ ε)
    {c : GameT R M Dg β p α} {T n : ℕ} (hT : c.Cost (Sum.elim (wq (Digested dg)) fun _ => 1) T)
    (hp : c.Cost (Sum.elim (wWrite (Digested dg)) fun _ => 0) 0) (hn : c.Budget failed n) :
    Ex (law (Prod.snd <$> c.sim (counter dg) 0) []) (fun k => min 1 (k * a))
      ≤ (rt (n * ε * a) + T * rt (8 * (T * κ))) ^ 2 := by
  classical
  have h₁ := co_le_coN dg hκ (c := c.sim (counter dg) 0)
    (Cost.sim (counter_cost dg fun q => by simp only [wq, weight]; split_ifs <;> simp) hT _)
    (Cost.sim (counter_cost dg fun _ => le_rfl) hp _)
    (f := out fun o => min 1 (o.1.2 * a)) (Eff.out fun _ => min_le_left ..)
  have h₂ := count_aux dg hκ hε (a := a) c hn 0 (L := []) (ψ := start R M) fun b hb q q' r _ _ e => by
    have : b.2 = fun _ => none := by by_contra h; simp [start, h] at hb
    simp [view, this] at e
  rw [nsq_start, mul_one, Nat.cast_zero, zero_add] at h₂
  rw [law_eq_cval, cval, sim_map, wp_map]
  exact le_sq_of_rt_le (h₁.trans (add_le_add (rt_mono h₂) le_rfl))

end Quantum

namespace Final
open Model Quantum Privacy
open _root_.Sylvanite.Comp hiding pure bind
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {M : Reg Q} {α Dg B : Type} (dg : ∀ q, R q → Option Dg) {p κ ε a : ℝ≥0∞}

/-- Runs a test and counts it if it passes. -/
noncomputable def counting (t : Test Q Dg B p) (b : ℕ) : Comp Q R (Bool × ℕ) :=
  (fun v => (v, b + v.toNat)) <$> runTest dg t

theorem count_qrom (hκ : ∀ q d, Pr (unif R q) (fun r => dg q r = some d) ≤ κ)
    (hε : (1 + ε) * (rt p + rt (2 * κ)) ^ 2 ≤ ε)
    {c : (qrom R M).Adv (Test Q Dg B p) (fun _ => Bool) α} {T n : ℕ}
    (hT : c.Cost (Sum.elim (Sum.elim (qrom R M).cost (wDig dg)) fun _ => 1) T)
    (hn : c.Budget (onR fun _ v => if v then 0 else 1) n) :
    Ex ((qrom R M).run (serve (counting dg) c 0)) (fun o => min 1 (o.2 * a))
      ≤ (rt (n * ε * a) + T * rt (8 * (T * κ))) ^ 2 := by
  let up : ∀ x : (Op R M ⊕ Q) ⊕ Test Q Dg B p,
      GameT R M Dg B p (SumR (SumR OpR R) (fun _ => Bool) x) := fun
    | .inl (.inl o) => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inl (.inl o))
    | .inl (.inr q) => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inl (.inr (.ask q)))
    | .inr t => Comp.ask (R := SumR (SumR OpR APR) fun _ => Bool) (.inr t)
  have h := count_le dg hκ hε (a := a) (c := Comp.subst up c) (T := T) (n := n)
    (Cost.subst (fun x => by
      rcases x with (o | q) | t
      · exact (Cost.ask _).mono (by cases o <;> exact le_rfl)
      · exact Cost.ask _
      · exact Cost.ask _) hT)
    (Cost.subst (w := fun _ => 0) (fun x => by
      rcases x with (o | q) | t <;> exact Cost.ask _) (Cost.zero _))
    (Budget.subst (fun x => by rcases x with (o | q) | t <;> exact Pays.ask _) hn)
  rw [← ex_map _ Prod.snd (fun k : ℕ => min 1 (k * a)),
    show ((qrom R M).run (serve (counting dg) c 0)).map Prod.snd =
    (qrom R M).run (Prod.snd <$> serve (counting dg) c 0) by
      simp [Model.run, PMF.map_bind, PMF.map_comp, Function.comp_def]]
  erw [qrom_eq_law]
  refine le_of_eq_of_le ?_ h
  refine congrArg (fun c => Ex (law c []) _) ?_
  unfold ofProg
  erw [subst_map, serve, subst_sim, sim_subst]
  congr 2; funext x b
  rcases x with (o | q) | t
  · rfl
  · rfl
  · simp only [up, sim_ask, counter, counting, hon, subst_map, subst_subst, inGame, reads]; rfl

end Final
end Sylvanite
