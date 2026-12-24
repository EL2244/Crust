import OracleKit.Games
import OracleKit.Halting
import OracleKit.Resample
import OracleKit.LinkPrice
import OracleKit.Budgets
import OracleKit.Calls
/-! The small runs, evaluated. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y : Type} [Fintype X] [Fintype Y] [AddCommGroup Y]

section basics
variable {M : Type} {n T : ℕ} [Fintype M]
theorem wt_ket {W : Type} [Fintype W] (E : W → Prop) (w₀ : W) : wt E (ket w₀) = if E w₀ then 1 else 0 := by
  rw [wt, sum_eq_single w₀ (fun w _ ne => by simp [ket, ne]) (by simp)]; simp [ket]
theorem wt_zero {W : Type} [Fintype W] (E : W → Prop) : wt E 0 = 0 := by simp [wt]
theorem wt_smul {W : Type} [Fintype W] (E : W → Prop) (a : ℂ) (v : W → ℂ) : wt E (a • v) = ‖a‖ ^ 2 * wt E v := by
  simp [wt, mul_sum, mul_pow]
theorem cut_ket {W : Type} (E : W → Prop) (w₀ : W) : cut E (ket w₀) = if E w₀ then ket w₀ else 0 := by
  funext w; by_cases k : w = w₀ <;> by_cases e : E w₀ <;> simp [cut, ket, k, e]
omit [Fintype X] [Fintype Y] [Fintype M] in
theorem query_ket (O : X → Y) (inp : M → Fin n → Option X) (w : St Y M n T) : query O inp (ket w) =
    if h : Fits inp w then ket (⟨w.1 + wid (inp w.2.1), Nat.lt_succ_of_le h⟩, w.2.1, fun j => w.2.2 j + (inp w.2.1 j).elim 0 O)
    else 0 := by
  obtain ⟨c, m, η⟩ := w
  funext ⟨c', m', η'⟩
  by_cases k : m' = m
  swap; · unfold query; split_ifs <;> simp [ket, k]
  subst k
  have := c'.is_le
  unfold query Fits
  split_ifs with a b b <;> simp only [ket, Prod.mk.injEq, Fin.ext_iff, true_and, funext_iff, sub_eq_iff_eq_add, Pi.zero_apply] at *
  · simp only [show c' - wid (inp m') = c ↔ c' = c + wid (inp m') by omega]
  · exact if_neg fun e => by omega
  · exact (if_neg fun e => by omega).symm
omit [AddCommGroup Y] in
theorem coord_mean [Nonempty Y] (a : X) (f : Y → ℝ) : 𝔼 H : X → Y, f (H a) = 𝔼 y, f y :=
  (restrict_mean (fun _ : Unit => a) (fun _ _ _ => rfl) fun g => f (g ())).trans
    (Fintype.expect_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl)
theorem coord_eq (a : X) (y : Y) : 𝔼 H : X → Y, (if H a = y then 1 else 0 : ℝ) = 1 / Fintype.card Y := by
  rw [coord_mean a fun z => if z = y then 1 else 0]; simp [expect_eq_sum_div_card]
theorem coord_eq' (a : X) (y : Y) : 𝔼 H : X → Y, (if y = H a then 1 else 0 : ℝ) = 1 / Fintype.card Y := by
  simpa only [eq_comm] using coord_eq a y
omit [Fintype X] [Fintype M] in
theorem start_eq {C : Type} [Inhabited M] [Inhabited C] :
    (Cfg.start : Cfg X Y M C n T) = ⟨default, ∅, ∅, 0, 0, 0, fun _ _ => ket (0, default, 0)⟩ := by
  unfold Cfg.start ket; congr!
end basics

variable (a : X)
omit [Fintype X] in
theorem wid_one : wid (fun _ : Fin 1 => some a) = 1 := by simp [wid]
omit [Fintype X] [Fintype Y] in
theorem query_zero {M : Type} {n T : ℕ} (O : X → Y) (inp : M → Fin n → Option X) : query O inp (0 : St Y M n T → ℂ) = 0 := by
  funext w; simp [query]
theorem cut_zero {W : Type} (E : W → Prop) : cut E (0 : W → ℂ) = 0 := funext fun _ => ite_self _
/-- Evaluates a small run. -/
macro "run_it" : tactic => `(tactic| simp [Prog.prL, Prog.prR, Prog.alpha, Prog.pr, Prog.leaves, Prog.nodes, Prog.sum, Op.seq, askAt,
  callAt, compare, Cfg.next, Op.kraus, start_eq, query_ket, cut_ket, Fits, wid_one, apply_ite (wt _),
  apply_ite (query _ _), apply_ite (cut _), wt_ket, wt_zero, query_zero, cut_zero, agrees, merge, Op.Hits, coord_eq, coord_eq',
  Prog.Legal, Prog.Depth, Prog.Closes, Prog.Coined, Prog.All, Op.IsRound, unif])

theorem askClosed_eval : (askClosed a : One X Y).Legal ∧ (askClosed a : One X Y).prL agrees = 1 ∧
    (askClosed a : One X Y).prR agrees = 1 / Fintype.card Y ∧ (askClosed a : One X Y).alpha = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold askClosed <;> run_it
theorem askReleased_eval : (askReleased a : One X Y).Legal ∧ (askReleased a : One X Y).prL agrees = 1 ∧
    (askReleased a : One X Y).prR agrees = 1 ∧ (askReleased a : One X Y).alpha = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold askReleased <;> run_it
theorem askEarly_eval : (askEarly a : One X Y).Legal ∧ (askEarly a : One X Y).Coined 0 ∧ (askEarly a : One X Y).prL agrees = 1 ∧
    (askEarly a : One X Y).prR agrees = 1 / Fintype.card Y ∧ (askEarly a : One X Y).alpha = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold askEarly <;> run_it
theorem noClose_eval : ¬ (noClose a : One X Y).Legal ∧ (noClose a : One X Y).Depth 0 ∧ (noClose a : One X Y).Closes 0 ∧
    (noClose a : One X Y).Coined 0 ∧ (noClose a : One X Y).prL (fun l _ H => l = some (H a)) = 1 ∧
    (noClose a : One X Y).prR (fun l _ H => l = some (H a)) = 1 / Fintype.card Y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold noClose <;> run_it
theorem askCoined_eval : (askCoined a : One X Y).Legal ∧ (askCoined a : One X Y).Closes 0 ∧
    (askCoined a : One X Y).Coined (1 / Fintype.card X) ∧ (askCoined a : One X Y).prL agrees = 1 ∧
    (askCoined a : One X Y).prR agrees = 1 - 1 / Fintype.card X * (1 - 1 / Fintype.card Y) ∧
    (askCoined a : One X Y).alpha = 0 := by
  have c : (Fintype.card X : ℝ) ≠ 0 := by have : Nonempty X := ⟨a⟩; exact_mod_cast Fintype.card_ne_zero
  have s : ∀ (f : Cfg X Y Unit (Option Y) 1 1 → Op X Y Unit (Option Y) 1 1 → ℝ) g (P Q : One X Y) (c : X → Cfg X Y Unit (Option Y) 1 1),
      ∑ x, (if x = a then P else Q).sum f g (c x) = P.sum f g (c a) - Q.sum f g (c a) + ∑ x, Q.sum f g (c x) := fun f g P Q c => by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase _ (fun x => Q.sum f g (c x)) (mem_univ a), if_pos rfl,
      sum_congr rfl fun x m => by rw [if_neg (mem_erase.1 m).1]]
    ring
  have al : ∀ q (P Q : One X Y) (c : X → Cfg X Y Unit (Option Y) 1 1),
      P.All q (c a) → (∀ x, Q.All q (c x)) → ∀ x, (if x = a then P else Q).All q (c x) := fun q P Q c h k x => by
    split_ifs with e
    exacts [e ▸ h, k x]
  refine ⟨⟨?_, fun _ => ⟨?_, al _ _ _ _ ?_ ?_⟩⟩, ⟨?_, fun _ => ⟨?_, al _ _ _ _ ?_ ?_⟩⟩, ⟨?_, fun _ => ⟨?_, al _ _ _ _ ?_ ?_⟩⟩, ?_, ?_, ?_⟩
  iterate 12 run_it
  all_goals
    simp only [askCoined, Prog.prL, Prog.prR, Prog.alpha, Prog.pr, Prog.leaves, Prog.nodes, Prog.sum, Op.seq, s, askAt, Fintype.sum_bool]
    simp only [Prog.sum, callAt, Op.seq, Cfg.next, Op.kraus, apply_ite (wt _), wt_smul]
    run_it
  · simp [c]
  · have : ∀ (p : Prop) [Decidable p] (t : ℝ), (if p then t else 0) = t * if p then 1 else 0 := fun p _ t => by simp
    simp only [c, mul_inv_cancel₀, ne_eq, not_false_iff, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
      this _ (Fintype.card X : ℝ)⁻¹, ← mul_expect, coord_eq']
    ring
theorem compare_eval (H H' : X → Y) (y : Y) : (compare a y).Depth 1 ∧ (compare a y).Classic ∧
    (compare a y).pr H H' (fun l w => agrees l w H) = if H a = y then 1 else 0 := by
  refine ⟨?_, by simp [Prog.Classic, compare, Op.seq, Prog.All, askAt], ?_⟩ <;> run_it

section keys
variable {K Ms : Type} [Fintype K] [Nonempty K] [Fintype Ms] (row : K × Ms ↪ X) (m : Ms)
/-- A run that is told the key tells the two worlds apart. -/
theorem key_shown : 𝔼 k : Fin 1 → K, 𝔼 H : X → Y, (compare (row (k 0, m)) (rows row k H 0 m)).pr H 0 (agrees · · H) = 1 ∧
    𝔼 k : Fin 1 → K, 𝔼 H : X → Y, 𝔼 H' : X → Y, (compare (row (k 0, m)) (rows row k H' 0 m)).pr H 0 (agrees · · H)
      = 1 / Fintype.card Y := by
  simp [(compare_eval _ _ _ _).2.2, rows, coord_eq']
/-- A run that guesses the key k₀. -/
theorem key_guess (k₀ : K) : (𝔼 k : Fin 1 → K, 𝔼 H : X → Y, (compare (row (k₀, m)) (rows row k H 0 m)).pr H 0 (agrees · · H))
    - 𝔼 f : Fin 1 → Ms → Y, 𝔼 H : X → Y, (compare (row (k₀, m)) (f 0 m)).pr H 0 (agrees · · H)
      = 1 / Fintype.card K * (1 - 1 / Fintype.card Y) := by
  have e : ∀ (a : X) H (y : Y), (compare a y).pr H 0 (agrees · · H) = if H a = y then 1 else 0 :=
    fun a H y => (compare_eval a H 0 y).2.2
  have two : ∀ k : K, 𝔼 H : X → Y, (if H (row (k₀, m)) = H (row (k, m)) then 1 else 0 : ℝ)
      = 1 / Fintype.card Y + if k = k₀ then 1 - 1 / (Fintype.card Y : ℝ) else 0 := fun k => by
    split_ifs with a
    · simp [a]
    · rw [← merge_mean {row (k₀, m)}]
      simp [merge, a, coord_eq]
  simp only [e, rows, two, coord_eq, Fintype.expect_const, expect_add_distrib]
  rw [Fintype.expect_equiv (Equiv.funUnique (Fin 1) K) (fun i => if i 0 = k₀ then 1 - 1 / (Fintype.card Y : ℝ) else 0)
    (fun k => if k = k₀ then 1 - 1 / (Fintype.card Y : ℝ) else 0) fun _ => rfl]
  simp [expect_eq_sum_div_card, div_eq_inv_mul]
end keys

theorem stop_eval (J : Y → Prop) (H' : X → Y) :
    𝔼 H, (.stop : One X Y).pr H H' (fun _ _ => J (H a)) = #{y | J y} / Fintype.card Y := by
  run_it
  rw [coord_mean a fun y => if J y then 1 else 0]; simp [expect_eq_sum_div_card]
/-- With no budget, a round is refused and the oracle is not seen. -/
theorem refused_eval (H H' : X → Y) : (.round (fun _ _ => some a) ⨾ .stop : Prog X Y Unit Unit 1 0).pr H H' (fun _ w => w.2.2 = 0) = 1 := by
  run_it
theorem deutsch_eval (H H' : ZMod 2 → ZMod 2) : deutsch.Depth 1 ∧ deutsch.pr H H' (fun _ w => w.2.1 = H 0 + H 1) = 1 := by
  refine ⟨by unfold deutsch; run_it, ?_⟩
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have one : ∀ y : ZMod 2, (0 : ZMod 2) - y = y ∧ 1 - y = 1 + y := by decide
  have z : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := fun g => Fin.sum_univ_two g
  have z' : ∀ g : ZMod 2 → ℂ, ∑ a, g a = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [z', deutsch, Prog.pr, Prog.leaves, Prog.sum, Op.seq, Cfg.next, Op.kraus, start_eq, Fintype.sum_bool, Fintype.sum_unique,
    wt, Fintype.sum_prod_type, Fin.sum_univ_two, ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp, z, mulVec, dotProduct,
    two_sum, query, cut, Fits, wid_one, ket, had, merge]
  rcases z2 (H 0) with a | a <;> rcases z2 (H 1) with b | b <;>
    simp [a, b, sgn, two, one, merge, funext_iff, show (default : ZMod 2) = 0 from rfl] <;> norm_num

/-- Two inputs in one round put a collision of a constant digest into the database. -/
theorem askTwo_eval {a b : X} (ne : a ≠ b) (H' : X → Y) : (askTwo a b : Prog X Y _ _ 2 2).Depth 1 ∧
    1 - 4 / Fintype.card Y ≤ (askTwo a b).cpr H' fun _ _ => Collide (fun _ : Y => ()) fun _ _ => True := by
  have w2 : wid ![some a, some b] = 2 := by
    rw [wid, filter_true_of_mem fun j _ => by fin_cases j <;> simp]; simp
  refine ⟨by unfold askTwo; run_it, ?_⟩
  have := win_le_bad (askTwo a b) H' (fun l _ => l) (l := 2) (fun e η _ w => ⟨card_le_two, fun H z q m => by
      cases e
      · simp [Cfg.next, Op.kraus, start_eq, cut_ket, Fits, w2, cut_zero] at z
      · simp only [Cfg.next, Op.kraus, start_eq, query_ket, Fits, w2, cut_ket] at z
        have : η = fun j => (![some a, some b] j).elim 0 (merge ∅ H' H) := by
          by_contra k; exact z (by simp [cut_ket, Ne.symm k])
        rcases mem_insert.1 m with rfl | m
        · simp [this, merge]
        · simp [mem_singleton.1 m, this, merge]⟩)
    (fun l _ => ∃ y y', l = {(a, y), (b, y')}) (fun _ => Collide (fun _ : Y => ()) fun _ _ => True)
    fun l w Γ ⟨y, y', e⟩ k => ⟨a, b, y, y', ne, trivial, k (a, y) (by simp [e]), k (b, y') (by simp [e]), rfl⟩
  have one : ∀ H, (askTwo a b : Prog X Y _ _ 2 2).pr H H' (fun l _ => ∃ y y', l = {(a, y), (b, y')}) = 1 := fun H => by
    rw [← (askTwo a b).pr_true H H']
    simp only [askTwo, Prog.pr, Prog.leaves, Prog.sum, Op.seq, Cfg.next]
    simp [show ∀ η : Fin 2 → Y, ∃ y y', ({(a, η 0), (b, η 1)} : Finset (X × Y)) = {(a, y), (b, y')} from fun _ => ⟨_, _, rfl⟩]
  simp only [one, Fintype.expect_const] at this
  push_cast at this
  linarith
/-- A step of the challenger can make every database bad, with no round. -/
theorem note_eval (H' : X → Y) : (.note true ⨾ .stop : Prog X Y Unit Bool 1 1).Depth 0 ∧
    (.note true ⨾ .stop : Prog X Y Unit Bool 1 1).cpr H' (fun l _ _ => l = true) = 1 := by
  refine ⟨by run_it, ?_⟩
  rw [cpr_view]; run_it
omit [Fintype X] in
/-- A query moves the empty cell into L with probability equal to the density of L. -/
theorem empty_enters {χ : AddChar Y ℂ} (ne : χ ≠ 1) (L : Y → Prop) :
    wt (In L) (cellU χ *ᵥ ket none) = #{y | L y} / Fintype.card Y := by
  have : ∀ y, ‖(cellU χ *ᵥ ket none) (some y)‖ ^ 2 = 1 / Fintype.card Y := fun y => by
    rw [mulVec, dotProduct, sum_eq_single none (fun w _ ne => by simp [ket, ne]) (by simp),
      show cellU χ = cU χ from rfl, cU_ne (AddChar.sum_eq_zero_iff_ne_zero.2 ne) (by simp), ← alpha_some y y]
    simp [ket, alpha, sq, abs_of_nonneg]
  rw [wt, sum_in]
  simp [this, div_eq_mul_inv]
omit [Fintype X] [AddCommGroup Y] in
theorem flat_fst (A B : Type) [Fintype A] [Fintype B] [Nonempty A] : Flat (Prod.fst : A × B → A) (1 / Fintype.card A) := fun v => by
  have : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Thin, show univ.filter (fun y : A × B => y.1 = v) = {v} ×ˢ univ by ext ⟨_, _⟩; simp [eq_comm]]
  simp [← mul_assoc, this]
omit [Fintype X] [AddCommGroup Y] in
theorem chain_bounded {Dg : Type} [Fintype Dg] (dig : Y → Dg) (N L : ℕ) (v : Dg) :
    (chain dig N L v).Bounded (fun x => x.1 < L) L 1 := by
  refine ⟨fun l _ _ e x m => ?_, fun _ l _ n => by_contra fun k => n (if_neg k), fun Γ l x f => ?_⟩
  · simp only [chain] at e
    split_ifs at e with k
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj e)
    exact (mem_filter.1 m).2 ▸ k
  clear f
  have : ∀ l : List (Fin N × Dg), (l.tails.countP fun l' => l'.length = (x.1 : ℕ)) ≤ if (x.1 : ℕ) ≤ l.length then 1 else 0 := fun l => by
    induction l with
    | nil => by_cases k : (x.1 : ℕ) = 0 <;> simp [k, eq_comm]
    | cons y l ih =>
      rw [List.tails_cons, List.countP_cons]
      simp only [List.length_cons, decide_eq_true_eq]
      split_ifs at * <;> omega
  refine le_trans (List.countP_mono_left fun l' _ k => ?_) ((this l).trans (by split_ifs <;> simp))
  obtain ⟨w, El, e, m⟩ := (@decide_eq_true_iff _ (propDecidable _)).1 k
  simp only [chain] at e
  split_ifs at e
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj e)
  simpa [eq_comm] using m
omit [Fintype X] [AddCommGroup Y] in
/-- A chain of length 1 is complete once an entry at position 0 has the digest sought. -/
theorem chain_finds {Dg : Type} [Fintype Dg] (dig : Y → Dg) (y : Y) (d : Dg) :
    (chain dig 2 1 (dig y)).Finds (fun _ => some y) [(0, d)] ∧ (chain dig 2 1 (dig y)).nxt [(0, d)] = none :=
  ⟨.cons .nil rfl (by simp) ⟨y, rfl, rfl⟩, rfl⟩

theorem sqrt_two_pow {a : ℝ} {b : ℝ} (b0 : 0 ≤ b) (h : a = b ^ 2) : √a = b := by rw [h, Real.sqrt_sq b0]

end OracleKit
