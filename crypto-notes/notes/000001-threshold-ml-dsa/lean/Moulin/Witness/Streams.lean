import Moulin.Proof.StreamsTop
import Moulin.Proof.StreamsIdeal
/-! # Mask streams: an honest run, and three controls -/
noncomputable section
namespace Moulin.Streams.Witness
open Classical Common Finset Function
open scoped ENNReal
variable {n N : ℕ}
abbrev Player (n N : ℕ) := Prog (Call n N) Call.Reply Prop

/-- An honest coordinator for two honest parties, of which the first guards the second. It returns the true sum and list,
sends both one digest, opens both seeds, and wins if the first party outputs `x 0 + x 1`. -/
def honest (x : Fin 2 → Digits) (d : Bits 512) : Player 1 2 :=
  .ask (.load 0 2 univ x) fun f => .ask (.loaded 0 (f.getD 0).2 (f.getD 0).1) fun _ =>
  .ask (.send 0 0 d 0) fun r₀ => .ask (.send 0 1 d 0) fun r₁ =>
  .ask (.gate (d, 0, 0)) fun g₀ => .ask (.gate (d, 1, (r₀.getD 0).2 1)) fun g₁ =>
  .ask (.check 0 0 ![(r₀.getD 0).1 - g₀, (r₁.getD 0).1 - g₁]) fun w => .ret (w = some (x 0 + x 1))
/-- **An honest run** outputs the true sum for certain in the real game, and so in the ideal game but for the bound. -/
def Outputs : Prop := ∀ x d, (real 1 2).Pr (honest x d) = 1 ∧ 1 - bound 4 ≤ (ideal 1 2).Pr (honest x d)

/-- The real game with other answers. -/
def game (ans : Coins n N → (x : Call n N) → (Fin n → Record N) → x.Reply × (Fin n → Record N)) : Env (Call n N) Call.Reply :=
  ⟨Coins n N × (Fin n → Record N), (unif (Coins n N)).map (·, fun _ => .empty),
    fun x s => .pure ((ans s.1 x s.2).1, s.1, (ans s.1 x s.2).2)⟩
/-- With no gate, round 1 shows the seed itself. -/
def noGate (ω : Coins n N) : (x : Call n N) → (Fin n → Record N) → x.Reply × (Fin n → Record N)
  | .send a i d known, p => let r := answer ω (.send a i d known) p; (r.1.map fun m => (ω.1 (a, i), m.2), r.2)
  | x, p => answer ω x p
/-- With no check of the seeds, a party takes any list. -/
def noCheck (ω : Coins n N) : (x : Call n N) → (Fin n → Record N) → x.Reply × (Fin n → Record N)
  | .check a i seeds, p => (((p a).loaded.filter fun _ => ((p a).sent i).isSome).map fun l =>
      l.1 - ∑ j ∈ (p a).places, (ω.2.1 (a, j, seeds j)).2, p)
  | x, p => answer ω x p

/-- A coordinator that sends two honest parties two digests, reads their replies as seeds, and wins if the shown sum less
the two streams is `y`. -/
def split (x : Fin 2 → Digits) (d d' : Bits 512) (y : Digits) : Player 1 2 :=
  .ask (.load 0 2 univ x) fun f => .ask (.loaded 0 (f.getD 0).2 (f.getD 0).1) fun _ =>
  .ask (.send 0 0 d 0) fun r₀ => .ask (.send 0 1 d' 0) fun r₁ =>
  .ask (.mask (0, 0, (r₀.getD 0).1)) fun g₀ => .ask (.mask (0, 1, (r₁.getD 0).1)) fun g₁ =>
  .ret ((f.getD 0).2 - g₀.2 - g₁.2 = y)
/-- **The gate is needed.** With no gate, split digests show the sum of the parts for certain. In the ideal game the chance
of any value `y` does not depend on the parts. -/
def GateNeeded : Prop := ∀ d d', d ≠ d' → (∀ x, (game noGate).Pr (split x d d' (x 0 + x 1)) = 1) ∧
  ∀ x x' y, (ideal 1 2).Pr (split x d d' y) = (ideal 1 2).Pr (split x' d d' y)

/-- A coordinator that hands one honest party two seeds, and wins if it outputs two different values. -/
def twice (w w' : Bits 512) : Player 1 1 :=
  .ask (.load 0 1 univ 0) fun f => .ask (.loaded 0 (f.getD 0).2 (f.getD 0).1) fun _ => .ask (.send 0 0 0 0) fun _ =>
  .ask (.check 0 0 fun _ => w) fun o => .ask (.check 0 0 fun _ => w') fun o' => .ret (o.isSome ∧ o'.isSome ∧ o ≠ o')
/-- **The check of the seeds is needed.** Without it a party outputs two different values for one attempt with chance
1/2 at least, so one of them is false. In the ideal game it never does. -/
def CheckNeeded : Prop := ∀ w w', w ≠ w' →
  1 / 2 ≤ (game noCheck).Pr (twice w w') ∧ (ideal 1 1).Pr (twice w w') = 0

/-- The guard sends for attempt 0 and the guarded party for attempt 1, on one digest. The coordinator wins if the part of the guard
opens the seed under the listed commitment. -/
def clashing (d : Bits 512) : Player 2 2 :=
  .ask (.load 0 2 univ 0) fun f => .ask (.loaded 0 (f.getD 0).2 (f.getD 0).1) fun _ =>
  .ask (.load 1 2 univ 0) fun f' => .ask (.loaded 1 (f'.getD 0).2 (f'.getD 0).1) fun _ =>
  .ask (.send 0 0 d 0) fun r₀ => .ask (.send 1 1 d 0) fun r₁ => .ask (.gate (d, 1, (r₀.getD 0).2 1)) fun g =>
  .ask (.mask (1, 1, (r₁.getD 0).1 - g)) fun m => .ret (m.1 = (f'.getD 0).1 1)
/-- **The term for a clash is needed.** In the real game this coordinator opens a seed for certain, though its guard has not sent.
In the ideal game it wins with chance 2^-512 at most. -/
def ClashOpens : Prop := ∀ d, (real 2 2).Pr (clashing d) = 1 ∧ (ideal 2 2).Pr (clashing d) ≤ 1 / 2 ^ 512

/-! ## Proofs -/
theorem Pr_eq {Q : Type} {R : Q → Type} (E : Env Q R) (A : Prog Q R Prop) :
    E.Pr A = (mean E.start fun s => mean (lawWith E.answer A s) fun r => ind r.1).toReal := by
  rw [Env.Pr, ← mean_ind_true, Env.law, mean_bind]; simp only [mean_map]
theorem mean_one {α : Type} (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a = 1) : mean p g = 1 := by
  rw [show g = fun _ => 1 from funext h, mean_const]
theorem mean_zero' {α : Type} (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a = 0) : mean p g = 0 := by
  rw [show g = fun _ => 0 from funext h, mean_const]
theorem guards0 (f l s) : Record.guards (⟨2, univ, f, l, s⟩ : Record 2) 0 = ∅ := by
  refine filter_false_of_mem fun j _ => ?_; fin_cases j <;> simp [Gate.Guards]
theorem guards1 (f l s) : Record.guards (⟨2, univ, f, l, s⟩ : Record 2) 1 = {0} := by
  ext j; fin_cases j <;> simp [Record.guards, Gate.Guards]
theorem places_all (H f l s) : Record.places (⟨N, H, f, l, s⟩ : Record N) = univ := filter_true_of_mem fun j _ => j.2
theorem loads [NeZero N] (m H l s) : Record.Loads (⟨m, H, none, l, s⟩ : Record N) N univ ↔ True :=
  iff_true_intro ⟨rfl, le_rfl, univ_nonempty, fun i _ => i.2⟩

theorem takes (m) (H : Finset (Fin N)) (f s) : Record.Takes ⟨m, H, some f, none, s⟩ f.1 ↔ True := iff_true_intro ⟨rfl, f, rfl, fun _ _ => rfl⟩
theorem takes' (m) (H : Finset (Fin N)) (c y s) : Record.Takes ⟨m, H, some (c, y), none, s⟩ c ↔ True := takes m H (c, y) s

theorem outputs : Outputs := fun x d => by
  have r : (real 1 2).Pr (honest x d) = 1 := by
    rw [Pr_eq, real, mean_map, mean_one, ENNReal.toReal_one]
    intro ω
    simp only [honest, lawWith, PMF.pure_bind, mean_pure, answer, Record.empty, if_true, update_self, Option.getD_some, takes', loads, places_all, forall_const,
      Record.Sends, Record.send, mem_univ, Option.isSome_some, and_self, guards0, guards1, sum_empty,
      update_of_ne (show (1 : Fin 2) ≠ 0 by decide), update_of_ne (show (0 : Fin 2) ≠ 1 by decide), sum_singleton, zero_add,
      mem_singleton, add_sub_cancel_right, Option.filter, Option.bind_some, Fin.forall_fin_two, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Option.some.injEq]
    refine ind_pos ?_
    abel
  refine ⟨r, ?_⟩
  have := sealed 1 2 two_pos 2 1 (honest x d) (by simp [honest, Prog.Calls, Call.isOracle])
    (by simp [honest, Prog.Calls, Call.isCheck])
  have e : ends (honest x d) (· ∨ Clash ·) = (ideal 1 2).Pr (honest x d) := by
    have no (p : Fin 1 → Record 2) : Clash p = False := eq_false fun ⟨_, _, _, _, _, ne, _⟩ => ne (Subsingleton.elim ..)
    simp only [ends, no, or_false, Env.Pr, Env.law, ideal, PMF.pure_bind]
  rw [r, e] at this
  linarith [this.1]

theorem send_M (p : Record N) (s : Sim n N) (a i d k) : ∀ r ∈ (s.send p a i d k).support, r.2.M = s.M := fun r hr => by
  obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
theorem gate_M (P) (s : Sim n N) (y) : ∀ r ∈ (s.gate P y).support, r.2.M = s.M := fun r hr => by
  unfold Sim.gate at hr; dsimp only at hr; split_ifs at hr
  · cases (PMF.mem_support_pure_iff ..).1 hr; rfl
  · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
theorem mask_fresh (p : Record N) (s : Sim n N) (sum x c) (h : ¬ p.Shows x.2.1) (e : s.M x = none) :
    mean (s.mask p sum x) (fun a => ind (a.1.1 = c)) = (2 ^ 512 : ℝ≥0∞)⁻¹ := by
  unfold Sim.mask; dsimp only
  rw [if_neg (fun k => h k.1), mean_map, lookup, e]
  simp only [Option.elim, mean_map]
  rw [mean_unif_prod]; simp only [mean_const, mean_ind_eq, unif_apply]
  congr 1
  show ((Fintype.card (Fin 512 → ZMod 2) : ℕ) : ℝ≥0∞) = _
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
set_option exponentiation.threshold 600 in
set_option maxRecDepth 8000 in
theorem clash_ideal (d) : (ideal 2 2).Pr (clashing d) ≤ 1 / 2 ^ 512 := by
  rw [Pr_eq, show (1 : ℝ) / 2 ^ 512 = ((2 ^ 512 : ℝ≥0∞)⁻¹).toReal by
    rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat, one_div]]
  simp only [clashing, lawWith, ideal, simulate, Ideal.start, Record.empty, takes, loads, Record.Sends, Record.send, mean_pure, mean_bind,
    mean_map, if_true, update_self, Option.getD_some, mem_univ, Option.isSome_some, and_self,
    update_of_ne (show (1 : Fin 2) ≠ 0 by decide), update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
  refine ENNReal.toReal_mono (by simp) (Common.mean_le _ fun a _ => Common.mean_le _ fun b _ => Common.mean_le _ fun c hc =>
    Common.mean_le _ fun e he => Common.mean_le _ fun g hg => (mask_fresh _ _ _ _ _ ?_ ?_).le)
  · rintro ⟨-, x, h1, h2⟩
    have := h2 0 (by simp [guards1]); simp [Record.On] at this
  · rw [gate_M _ _ _ g hg, send_M _ _ _ _ _ _ e he, send_M _ _ _ _ _ _ c hc]; rfl
theorem clashOpens : ClashOpens := fun d => by
  refine ⟨?_, clash_ideal d⟩
  rw [Pr_eq, real, mean_map, mean_one, ENNReal.toReal_one]
  intro ω
  simp only [clashing, lawWith, PMF.pure_bind, mean_pure, answer, Record.empty, if_true, update_self, Option.getD_some, takes', loads,
    Record.Sends, Record.send, mem_univ, Option.isSome_some, and_self, guards0, guards1, sum_empty,
    update_of_ne (show (1 : Fin 2) ≠ 0 by decide), update_of_ne (show (0 : Fin 2) ≠ 1 by decide), sum_singleton, zero_add,
    mem_singleton, add_sub_cancel_right]
  exact ind_pos trivial
theorem gateNeeded : GateNeeded := fun d d' h => by
  refine ⟨fun x => ?_, fun x x' y => ?_⟩
  · rw [Pr_eq, game, mean_map, mean_one, ENNReal.toReal_one]
    intro ω
    simp [split, lawWith, noGate, answer, Record.empty, loads, Record.Takes, Record.Sends, Record.send]
    refine ind_pos ?_
    abel
  · have no (f l) : ¬ Record.Opened (⟨2, univ, f, l, update (update (fun _ => none) 0 (some (d, 0))) 1 (some (d', 0))⟩ : Record 2) :=
      fun ⟨_, e, k⟩ => by
        obtain ⟨_, a⟩ := k 0 (mem_univ _); obtain ⟨_, b⟩ := k 1 (mem_univ _)
        simp at a b; exact h (a.1.trans b.1.symm)
    rw [Pr_eq, Pr_eq]
    simp [split, lawWith, ideal, simulate, Ideal.start, Record.empty, takes, loads, Record.Sends, Record.send, Ideal.sum, no]

theorem checkNeeded : CheckNeeded := fun w w' h => by
  constructor
  · rw [Pr_eq, game, mean_map]
    have e : ∀ ω : Coins 1 1, (mean (lawWith (game noCheck).answer (twice w w') (ω, fun _ => .empty)) fun r => ind r.1) =
        ind (¬ (ω.2.1 (0, 0, w)).2 = (ω.2.1 (0, 0, w')).2) := fun ω => by
      simp [twice, game, lawWith, noCheck, answer, Record.empty, Record.Loads, Record.places, Record.Takes, Record.Sends, Record.send, Option.filter]
    have b : mean (unif (Coins 1 1)) (fun ω => ind ((ω.2.1 (0, 0, w)).2 = (ω.2.1 (0, 0, w')).2)) ≤ 2⁻¹ := by
      rw [mean_unif_prod]
      refine mean_le _ fun _ _ => ?_
      rw [mean_unif_prod]; simp only [mean_const]
      rw [mean_update ((0, 0, w) : MaskIn 1 1), mean_comm]
      refine mean_le _ fun g _ => ?_
      simp only [update_self, update_of_ne (show ((0, 0, w') : MaskIn 1 1) ≠ (0, 0, w) from fun e => h (congrArg (·.2.2) e).symm)]
      rw [mean_unif_prod]; simp only [mean_ind_eq, mean_const, unif_apply]
      refine ENNReal.inv_le_inv.2 ?_
      have : Nontrivial Digits := ⟨0, fun _ => 1, fun e => by have := congrFun e ⟨0, by decide⟩; revert this; decide⟩
      exact_mod_cast Fintype.one_lt_card
    have t := congrArg ENNReal.toReal (mean_ind_add_not (unif (Coins 1 1)) fun ω => (ω.2.1 (0, 0, w)).2 = (ω.2.1 (0, 0, w')).2)
    rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at t
    have b' := ENNReal.toReal_mono (by simp) b
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat] at b'
    refine le_of_le_of_eq (?_ : _ ≤ _) (congrArg ENNReal.toReal (congrArg (mean _) (funext fun ω => (e ω).symm)))
    linarith
  · rw [Pr_eq]
    simp only [twice, lawWith, ideal, mean_pure, mean_bind]
    rw [mean_zero', ENNReal.toReal_zero]
    intro r
    refine mean_zero' _ fun r₁ => mean_zero' _ fun r₂ => ?_
    have key (t : Ideal 1 1) (s : Fin 1 → Bits 512) : ∀ r ∈ (simulate (.check 0 0 s) t).support,
        (r.1 = none ∨ r.1 = (t.sum 0).map (· + t.rest 0)) ∧ r.2.sum 0 = t.sum 0 ∧ r.2.rest = t.rest := fun r hr => by
      rw [simulate] at hr
      rcases c : ((t.p 0).loaded.filter fun _ => ((t.p 0).sent 0).isSome) with _ | l <;> rw [c] at hr
      · cases (PMF.mem_support_pure_iff ..).1 hr; exact ⟨.inl rfl, rfl, rfl⟩
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        refine ⟨?_, rfl, rfl⟩
        dsimp only; split_ifs; exacts [.inr rfl, .inl rfl]
    refine le_antisymm (mean_le _ fun o ho => mean_le _ fun o' ho' => (ind_neg fun ⟨a, b, c⟩ => c ?_).le) zero_le
    obtain ⟨h1, h2, h3⟩ := key _ _ o ho
    obtain ⟨h4, -⟩ := key _ _ o' ho'
    rw [h2, h3] at h4
    rcases h1 with h1 | h1
    · rw [h1] at a; cases a
    rcases h4 with h4 | h4
    · rw [h4] at b; cases b
    exact h1.trans h4.symm
end Moulin.Streams.Witness
