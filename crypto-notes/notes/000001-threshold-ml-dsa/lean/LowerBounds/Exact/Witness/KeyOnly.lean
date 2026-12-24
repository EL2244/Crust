import LowerBounds.Exact.Main
import LowerBounds.Exact.Proof.Seldom
import Common.KeyOnly.Statement.Unguarded
import Common.KeyOnly.Proof.Swap
import Common.Ladder.Proof.StockLaw
import Common.Tools.Given
import Common.Tools.StatDist
/-! # One stock attempt meets the premises of the claims on key-only forgery

The signer draws a uniform nonce, opens `w₁`, runs the two norm tests of FIPS 204 in secret, and shows `z` if both pass. Anyone
then forms the hint and counts it. The simulator draws the hash value and `z` first. If the tests pass on `A z - c t`, it
writes the value at that point. Else it shows the high bits of a uniform vector that fails, and writes a fresh value there (`once`) or nothing (`sparing`). -/
noncomputable section
namespace LowerBounds.Exact.Once
open Classical Function Common Common.KeyOnly Common.Ladder Common.Regularity
open scoped ENNReal BigOperators

def Norms (z : Vec 5 Fq) (r : Vec 6 Fq) : Prop := size (centred z) < 524288 - 196 ∧ size (lowBits r) < 261888 - 196
/-- What an attempt shows beside the value of the hash: `w₁`, and `z` if the tests pass. -/
abbrev Outcome := High × Option (Vec 5 Fq)
def outcome (k : Key) (o : Out) (y : Vec 5 Fq) : Outcome :=
  let z := y + scale (sampleInBall o) (modq k.2.1)
  (highBits (k.1.2.app y), if Norms z (k.1.2.app y - scale (sampleInBall o) (modq k.2.2)) then some z else none)
def flat : PMF (Vec 5 Fq × Vec 6 Fq) := nonce.bind fun z => (unif _).map (z, ·)
/-- The high bits of a uniform draw that fails a test: draw again until one does. -/
def refused : PMF High := (given flat fun x => ¬ Norms x.1 x.2).map fun x => highBits x.2
def offer (k : Public) (o : Out) : PMF Outcome := nonce.bind fun z =>
  let r := k.1.2.app z - scale (sampleInBall o) k.2
  if Norms z r then .pure (highBits r, some z) else refused.map (·, none)
def seedOf (o : Out) : Seed := fun i => o (i.castLE (by norm_num))
def noted (m : Bytes) (x : Outcome) : Armed := if x.2.isSome then [(m, x.1)] else []
abbrev Reply : Option Bytes → Type | none => Public | some _ => Option Outcome
def opening (k : Key) : PMF (List High × Vec 5 Fq) := nonce.map fun y => ([highBits (k.1.2.app y)], y)
@[reducible] def once (C : Caps) : Signer where
  Call := Option Bytes
  State := Armed
  Side := Vec 5 Fq
  Sim := Armed × ℕ
  Reply := Reply
  key := ideal Stock.key
  start := []
  step k
    | none, s => .ret (k.pub, s)
    | some m, s => .ask (.attempt m (opening k)) fun
      | none => .ret (none, s)
      | some r => .ask (.ball (seedOf (r.1.headD (0, 0)).2)) fun o => .ret (some (outcome k o r.2), s ++ noted m (outcome k o r.2))
  valid _ := True
  simStart := ([], 0)
  sim k
    | none, s => .ret ((k, []), s)
    | some m, s => if s.2 < C.Q then .draw (unif Out) fun a => .ask (seedOf a) fun o => .draw (offer k o) fun x =>
        .draw (unif Out) fun b => .ret ((some x, [(m, [(x.1, if x.2.isSome then a else b)])]), s.1 ++ noted m x, s.2 + 1)
      else .ret ((none, []), s)
def planned (k : Public) (a o : Out) : PMF (List High × Out × Outcome) := (offer k o).map fun x => ([x.1], a, x)
@[reducible] def sparing (C : Caps) : Sparing (once C) where
  Sim := Unit
  Side := Out × Outcome
  start := ()
  step k
    | none, s => .ret (k, s)
    | some m, s => .draw (unif Out) fun a => .ask (.ball (seedOf a)) fun o => .ask (.attempt m (planned k a o)) fun r =>
        .ret (r.map (·.2.2), s)
  fix x _ := .ret (if x.2.2.isSome then [(x.2.1, x.1)] else [])
def Good (δ : ℝ) (k : Key) : Prop := fine k.1.2 ≤ δ ∧ size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4

/-! ## One attempt -/
variable {k : Key} (hs : size k.2.1 ≤ 4 ∧ size k.2.2 ≤ 4) (o : Out)
include hs in
theorem passing (g : Vec 5 Fq → High → ℝ≥0∞) :
    mean nonce (fun y => ind (Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))) *
      g (y + scale (sampleInBall o) (modq k.2.1)) (highBits (k.1.2.app y))) =
    mean nonce fun z => ind (Norms z (k.1.2.app z - scale (sampleInBall o) k.pub.2)) *
      g z (highBits (k.1.2.app z - scale (sampleInBall o) k.pub.2)) := by
  rw [mean_nonce, mean_nonce, ← sum_shift nonces (scale (sampleInBall o) (modq k.2.1)) (fun z =>
    ind (Norms z (k.1.2.app z - scale (sampleInBall o) k.pub.2)) *
      g z (highBits (k.1.2.app z - scale (sampleInBall o) k.pub.2))) fun z hz => ?_]
  · refine congrArg (· / (count : ℝ≥0∞)) (Finset.sum_congr rfl fun y _ => ?_)
    simp only [Key.pub, rest_eq]
    by_cases h : Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))
    · rw [high_rest (small_key o hs.2) h.2]
    · rw [ind_neg h, zero_mul, zero_mul]
  · have h : Norms z (k.1.2.app z - scale (sampleInBall o) k.pub.2) := by
      by_contra h; exact hz (by rw [ind_neg h, zero_mul])
    exact ⟨sub_zero z ▸ sub_mem_nonces (d := 0) h.1 fun _ => small_zero, sub_mem_nonces h.1 (small_key o hs.1)⟩
theorem norms_iff (z r ct0) : ((∀ i, (pattern z r ct0).1 i = true) ∧ ∀ j, (pattern z r ct0).2 j ≠ none) ↔ Norms z r := by
  simp only [pattern, decide_eq_true_eq, ne_eq, ite_eq_right_iff, reduceCtorEq, imp_false, not_not, Norms,
    Common.size_lt_iff (show 0 < 524288 - 196 by norm_num), Common.size_lt_iff (show 0 < 261888 - 196 by norm_num), centred]
  exact and_congr_right' (forall_congr' fun j => by rw [Int.abs_eq_natAbs]; omega)
/-- The mass of failing draws. -/
def fails : ℝ≥0∞ := flat.toOuterMeasure {x | ¬ Norms x.1 x.2}
/-- The mean of `φ` over rejected attempts. -/
def rejected (k : Key) (o : Out) (φ : High → ℝ≥0∞) : ℝ≥0∞ := mean nonce fun y =>
  ind (¬ Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))) * φ (highBits (k.1.2.app y))
include hs in
theorem failing {φ : High → ℝ≥0∞} (h : ∀ w, φ w ≤ 1) : rejected k o φ ≤ fails * mean refused φ + .ofReal (fine k.1.2 / 2) ∧
    fails * mean refused φ ≤ rejected k o φ + .ofReal (fine k.1.2 / 2) := by
  let Φ (v : View) := ind (¬ ((∀ i, v.2.2.1 i = true) ∧ ∀ j, v.2.2.2 j ≠ none)) * φ v.1
  have top (v) : Φ v ≤ 1 := mul_le_one' (ind_le_one _) (h _)
  have gap := (abs_mean_sub_le _ _ top).trans (one_attempt (fun _ => o) k.1.2 k.2 [] hs.1 hs.2)
  have e1 : mean (Exact.law (Prod.fst <$> attempt (fixedHash fun _ => o) k.1.2 k.2 [])) Φ = rejected k o φ := by
    rw [Exact.law, Env.closed, law_fixed]
    simp only [attempt, challengeOf, fixedHash, fixed_map, fixed_bind, fixed_pure, fixed_sample, PMF.pure_bind, KeyOnly.mean_map',
      mean_bind, mean_pure, Φ, norms_iff, rejected, nonce]
    exact (KeyOnly.mean_map' (boxInt 5 (-524287) 1048575) modq fun y => ind (¬ Norms (y + scale (sampleInBall o) (modq k.2.1))
      (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))) * φ (highBits (k.1.2.app y))).symm
  have e2 : mean (Exact.law (simulate (fixedHash fun _ => o) (image k.1.2 k.2) [])) Φ = fails * mean refused φ := by
    rw [Exact.law, Env.closed, law_fixed, refused, KeyOnly.mean_map', fails, mul_mean_given]
    simp only [simulate, challengeOf, fixedHash, fixed_bind, fixed_pure, fixed_sample, PMF.pure_bind, KeyOnly.mean_map',
      mean_bind, mean_pure, Φ, norms_iff, flat, nonce]
    refine Eq.trans ?_ (KeyOnly.mean_map' ..).symm
    exact mean_congr _ fun z _ => mean_congr _ fun u _ => by unfold ind; split_ifs <;> simp
  have t1 := mean_ne_top (Exact.law (Prod.fst <$> attempt (fixedHash fun _ => o) k.1.2 k.2 [])) top
  have t2 := mean_ne_top (Exact.law (simulate (fixedHash fun _ => o) (image k.1.2 k.2) [])) top
  rw [e1] at gap t1; rw [e2] at gap t2
  have pos : 0 ≤ fine k.1.2 / 2 := (abs_nonneg _).trans gap
  have turn {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a.toReal - b.toReal ≤ fine k.1.2 / 2) : a ≤ b + .ofReal (fine k.1.2 / 2) := by
    rw [← ENNReal.ofReal_toReal ha, ← ENNReal.ofReal_toReal hb, ← ENNReal.ofReal_add ENNReal.toReal_nonneg pos]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact ⟨turn t1 t2 (abs_le.1 gap).2, turn t2 t1 (by linarith [(abs_le.1 gap).1])⟩
/-- The chance that the simulator's draw fails. -/
def misses (k : Public) (o : Out) : ℝ≥0∞ := mean nonce fun z => ind (¬ Norms z (k.1.2.app z - scale (sampleInBall o) k.2))
include hs in
theorem misses_eq : misses k.pub o = rejected k o fun _ => 1 := by
  have a := passing hs o fun _ _ => 1
  simp only [mul_one] at a
  have b := mean_ind_add_not nonce fun z => Norms z (k.1.2.app z - scale (sampleInBall o) k.pub.2)
  rw [← a, ← mean_ind_add_not nonce fun y =>
    Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))] at b
  simp only [rejected, mul_one]
  exact (ENNReal.add_right_inj (mean_ind_ne_top _ _)).1 b
theorem mean_offer (k : Public) (φ : Outcome → ℝ≥0∞) : mean (offer k o) φ =
    mean nonce (fun z => ind (Norms z (k.1.2.app z - scale (sampleInBall o) k.2)) *
      φ (highBits (k.1.2.app z - scale (sampleInBall o) k.2), some z)) + misses k o * mean refused fun w => φ (w, none) := by
  rw [offer, mean_bind, misses, ← mean_mul_const, ← mean_add]
  refine mean_congr _ fun z _ => ?_
  by_cases h : Norms z (k.1.2.app z - scale (sampleInBall o) k.2)
  · rw [if_pos h, mean_pure, ind_pos h, ind_neg (not_not.2 h), one_mul, zero_mul, add_zero]
  · rw [if_neg h, KeyOnly.mean_map', ind_neg h, ind_pos h, one_mul, zero_mul, zero_add]
theorem mean_outcome (φ : Outcome → ℝ≥0∞) : mean nonce (fun y => φ (outcome k o y)) =
    mean nonce (fun y => ind (Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))) *
      φ (highBits (k.1.2.app y), some (y + scale (sampleInBall o) (modq k.2.1)))) + rejected k o fun w => φ (w, none) := by
  rw [rejected, ← mean_add]
  refine mean_congr _ fun y _ => ?_
  by_cases h : Norms (y + scale (sampleInBall o) (modq k.2.1)) (k.1.2.app y - scale (sampleInBall o) (modq k.2.2))
  · rw [outcome, if_pos h, ind_pos h, ind_neg (not_not.2 h), one_mul, zero_mul, add_zero]
  · rw [outcome, if_neg h, ind_neg h, ind_pos h, one_mul, zero_mul, zero_add]
theorem halves (A : Mat) : ENNReal.ofReal (fine A / 2) + .ofReal (fine A / 2) = .ofReal (fine A) := by
  have := Main.meanFine.1 A
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
include hs in
theorem attempt_le (ball : Out → Out) {φ : Out → Outcome → ℝ≥0∞} (h : ∀ a x, φ a x ≤ 1) :
    mean nonce (fun y => mean (unif Out) fun a => φ a (outcome k (ball a) y)) ≤ mean (unif Out) (fun a =>
      mean (offer k.pub (ball a)) fun x => mean (unif Out) fun b => φ (if x.2.isSome then a else b) x) + .ofReal (fine k.1.2) := by
  have hM : mean refused (fun w => mean (unif Out) fun b => φ b (w, none)) ≤ 1 :=
    mean_le_one refused fun w => mean_le_one (unif Out) fun b => h b (w, none)
  set M := mean refused fun w => mean (unif Out) fun b => φ b (w, none)
  rw [mean_comm]
  simp only [mean_outcome, mean_offer, mean_add, Option.isSome_some, Option.isSome_none, if_true, Bool.false_eq_true, if_false,
    mean_const, fun a => passing hs (ball a) fun z w => φ a (w, some z)]
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  calc mean (unif Out) (fun a => rejected k (ball a) fun w => φ a (w, none))
      ≤ mean (unif Out) fun a => fails * mean refused (fun w => φ a (w, none)) + .ofReal (fine k.1.2 / 2) :=
        mean_mono _ fun a _ => (failing hs _ fun _ => h ..).1
    _ = mean (unif Out) (fun _ => fails * M) + .ofReal (fine k.1.2 / 2) := by
        rw [mean_add_const, mean_mul, mean_comm, mean_const]
    _ ≤ mean (unif Out) (fun a => misses k.pub (ball a) * M + .ofReal (fine k.1.2 / 2)) + .ofReal (fine k.1.2 / 2) := by
        refine add_le_add_left (mean_mono _ fun a _ => ?_) _
        have := (failing hs (ball a) (φ := fun _ => 1) fun _ => le_rfl).2
        rw [mean_const, mul_one, ← misses_eq hs] at this
        refine (mul_le_mul_left this M).trans ?_
        rw [add_mul]; exact add_le_add_right (mul_le_of_le_one_right' hM) _
    _ = _ := by rw [mean_add_const, add_assoc, halves]
/-- The chance that a uniform vector lies in a product of sets of at most `n` values. -/
theorem cells_le {β : Type} [Fintype β] [Nonempty β] {m n j : ℕ} (W : Fin m → Finset β) (hW : ∀ i, (W i).card ≤ n)
    (h : n ^ m * 2 ^ j ≤ Fintype.card β ^ m) : mean (unif (Fin m → β)) (fun u => ind (∀ i, u i ∈ W i)) ≤ (2 ^ j)⁻¹ := by
  have e : (Finset.univ.filter fun u : Fin m → β => u ∈ Fintype.piFinset W).card ≤ n ^ m := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, Fintype.card_piFinset]
    exact (Finset.prod_le_pow_card _ _ n fun i _ => hW i).trans_eq (by rw [Finset.card_univ, Fintype.card_fin])
  have pos : 0 < Fintype.card β ^ m := pow_pos Fintype.card_pos _
  rw [mean_unif, sum_ind _ _ (· ∈ Fintype.piFinset W) fun _ => Fintype.mem_piFinset.symm, Fintype.card_fun, Fintype.card_fin]
  refine of_real pos ?_
  rw [div_le_iff₀ (by exact_mod_cast pos), inv_mul_eq_div, le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right _ e).trans h
theorem in_cells (W : Vec 6 (Finset Fq)) {n j : ℕ} (hW : ∀ i, (W i).card ≤ n) (h : n ^ 1536 * 2 ^ j ≤ 8380417 ^ 1536) :
    mean (unif (Vec 6 Fq)) (fun u => ind (∀ i, u i ∈ W i)) ≤ (2 ^ j)⁻¹ :=
  have : n ^ (6 * 256) * 2 ^ j ≤ Fintype.card Fq ^ (6 * 256) := by
    rw [show Fintype.card Fq = 8380417 from ZMod.card _, show 6 * 256 = 1536 from rfl]; exact h
  cells_le W hW this
theorem low_nat : 8374128 ^ 1536 * 2 ^ 1 ≤ 8380417 ^ 1536 := by decide +kernel
/-- A uniform draw fails with chance at least one half. -/
theorem half_fails : 1 ≤ 2 * fails := by
  have a : mean flat (fun x => ind (Norms x.1 x.2)) ≤ (2 ^ 1)⁻¹ := by
    simp only [flat, mean_bind, KeyOnly.mean_map']
    refine mean_le _ fun z _ => le_trans (mean_ind_mono _ fun u _ h i => ?_)
      (in_cells (fun _ => Finset.univ.filter fun w => |lo w| < 261888 - 196) (fun _ => count_low.le) low_nat)
    have := (natAbs_le_size _ i).trans_lt h.2
    rw [lowBits_apply] at this
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [Int.abs_eq_natAbs]; omega⟩
  have b := mean_ind_add_not flat fun x => Norms x.1 x.2
  rw [mean_ind flat fun x => ¬ Norms x.1 x.2, ← fails] at b
  have c : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ ≤ 2⁻¹ + fails := by
    rw [ENNReal.inv_two_add_inv_two, ← b]; exact add_le_add_left (by simpa using a) _
  have := mul_le_mul_right ((ENNReal.add_le_add_iff_left (by simp)).1 c) 2
  rwa [ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at this
theorem double (j : ℕ) : 2 * ((2 : ℝ≥0∞) ^ (j + 1))⁻¹ = (2 ^ j)⁻¹ := by
  rw [pow_succ', ENNReal.mul_inv (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
theorem refused_mass (w : High) : mean refused (fun v => ind (v = w)) ≤ (2 ^ 6142)⁻¹ := by
  have : ∀ a : ZMod 16, ∃ S : Finset Fq, ∀ s, s ∈ S ↔ hi s = a := fun a => ⟨_, mem_cell hi a⟩
  choose S hS using this
  have a : fails * mean refused (fun v => ind (v = w)) ≤ (2 ^ 6143)⁻¹ := by
    rw [refused, KeyOnly.mean_map', fails, mul_mean_given]
    simp only [flat, mean_bind, KeyOnly.mean_map']
    refine mean_le _ fun z _ => le_trans (mean_mono _ fun u _ => ?_)
      (in_cells (fun i => S (w i)) (fun i => cell_card (hS _)) share_nat)
    split_ifs
    · exact zero_le
    · exact ind_mono fun h i => (hS _ _).2 (congrFun h i)
  calc _ ≤ 2 * fails * mean refused (fun v => ind (v = w)) := le_mul_of_one_le_left' half_fails
    _ ≤ 2 * (2 ^ 6143)⁻¹ := by rw [mul_assoc]; exact mul_le_mul_right a _
    _ = _ := double 6142
include hs in
theorem offer_mass (hA : fine k.1.2 ≤ 1) (w : High) : mean (offer k.pub o) (fun x => ind (x.1 = w)) ≤ (2 ^ 6141)⁻¹ := by
  have e := mean_outcome (k := k) o fun x => ind (x.1 = w)
  have m := w1_mass hA w
  rw [show (fun y => ind (highBits (k.1.2.app y) = w)) = fun y => ind ((outcome k o y).1 = w) from rfl, e,
    passing hs o fun _ v => ind (v = w)] at m
  rw [mean_offer, ← double 6141, two_mul]
  exact add_le_add (le_self_add.trans m) ((mul_le_of_le_one_left' (mean_ind_le_one ..)).trans (refused_mass w))

/-! ## Many attempts -/
/-- Two hosts whose states are read from a common state, with an error `δ` for each unit that `left` falls. -/
theorem adaptive {Q α σ τ τ' : Type} {R : Q → Type} (H : (x : Q) → τ → PMF (R x × τ)) (H' : (x : Q) → τ' → PMF (R x × τ'))
    (e : σ → τ) (e' : σ → τ') (left : σ → ℕ) (δ : ℝ≥0∞) (step : ∀ x s (F : R x × τ → ℝ≥0∞) (F' : R x × τ' → ℝ≥0∞), (∀ r, F' r ≤ 1) →
      (∀ r s', F (r, e s') ≤ F' (r, e' s') + left s' * δ) → mean (H x (e s)) F ≤ mean (H' x (e' s)) F' + left s * δ)
    {E : α × τ → Prop} {E' : α × τ' → Prop} (fin : ∀ a s, E (a, e s) → E' (a, e' s)) (D : Prog Q R α) (s : σ) :
    mean (lawWith H D (e s)) (fun r => ind (E r)) ≤ mean (lawWith H' D (e' s)) (fun r => ind (E' r)) + left s * δ := by
  induction D generalizing s with
  | ret a => rw [lawWith, lawWith, mean_pure, mean_pure]; exact le_add_right (ind_mono (fin a s))
  | draw p f ih => rw [lawWith, lawWith, mean_bind, mean_bind, ← mean_add_const]; exact mean_mono _ fun b _ => ih b s
  | ask x f ih => rw [lawWith, lawWith, mean_bind, mean_bind]; exact step x s _ _ (fun _ => mean_ind_le_one ..) fun r s' => ih r s'
theorem one_value (φ : Out → ℝ≥0∞) : mean (unif (Fin 1 → Out)) (fun y => φ (y 0)) = mean (unif Out) φ :=
  mean_unif_congr (Equiv.funUnique (Fin 1) Out) φ
variable {C : Caps} {δ : ℝ} (h1 : δ ≤ 1) (hm : 1 ≤ C.m) (hε : 1 / 2 ^ 6141 ≤ C.ε) (good : Good δ k)
theorem allow_of {S : Type} (hm : 1 ≤ C.m) {β : Type} (p : PMF β) (w : β → High) (f : β → S)
    (mass : ∀ x, mean p (fun b => ind (w b = x)) ≤ .ofReal C.ε) (n : ℕ) : C.Allow n (p.map fun b => ([w b], f b)) ↔ n < C.Q := by
  refine ⟨fun h => h.1, fun h => ⟨h, fun z hz => ?_, fun x => le_trans (le_of_eq ?_) (mass x)⟩⟩
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
    exact ⟨List.nodup_singleton _, hm⟩
  · rw [PMF.map_comp, ← mean_ind_true, KeyOnly.mean_map']
    exact mean_congr _ fun b _ => ind_congr (List.mem_singleton.trans eq_comm)
include hε in
theorem room : ((2 : ℝ≥0∞) ^ 6141)⁻¹ ≤ .ofReal C.ε := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hε)
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
include h1 hm hε good
theorem allow_opening (n : ℕ) : C.Allow n (opening k) ↔ n < C.Q :=
  allow_of hm nonce _ id (fun x => (w1_mass (good.1.trans h1) x).trans (le_trans (by rw [← double 6141, two_mul]; exact le_self_add) (room hε))) n
theorem allow_planned (a o : Out) (n : ℕ) : C.Allow n (planned k.pub a o) ↔ n < C.Q :=
  allow_of hm _ Prod.fst (a, ·) (fun x => (offer_mass good.2 o (good.1.trans h1) x).trans (room hε)) n
theorem mean_detached (ball : Seed → Out) (m : Bytes) (s : Armed × ℕ) (F) : mean (detached (once C) C ball k (some m) s) F =
    if s.2 < C.Q then mean nonce fun y => mean (unif Out) fun a => F ((some (outcome k (ball (seedOf a)) y),
      [(m, [((outcome k (ball (seedOf a)) y).1, a)])]), s.1 ++ noted m (outcome k (ball (seedOf a)) y), s.2 + 1)
    else F ((none, []), s) := by
  rw [detached, KeyOnly.mean_map', lawWith, mean_bind, detach]
  split_ifs with a b b
  · show mean (PMF.bind _ fun z => PMF.bind _ fun y => PMF.pure _) _ = _
    simp only [mean_bind, mean_pure, opening, KeyOnly.mean_map', ← one_value]
    refine mean_congr _ fun y _ => mean_congr _ fun v _ => ?_
    simp only [lawWith, detach, mean_bind]
    refine (mean_pure ..).trans ((mean_pure ..).trans ?_)
    simp only [List.ofFn_succ, List.ofFn_zero, List.length_cons, List.length_nil, List.headD_cons, List.nil_append]
    rw [show ∀ o, (outcome k o y).1 = highBits (k.1.2.app y) from fun _ => rfl]
    exact congrArg (fun w => F ((_, [(m, [(w, v 0)])]), _)) (List.getElem_cons_zero ..)
  · exact absurd ((allow_opening h1 hm hε good _).1 a) b
  · exact absurd ((allow_opening h1 hm hε good _).2 b) a
  · exact (mean_pure ..).trans (mean_pure ..)
/-- A step of the signer against a step that draws as the simulator does. -/
theorem step_le (ball : Seed → Out) (m : Bytes) (s : Armed × ℕ) {τ : Type} (e : Armed × ℕ → τ) (F)
    (F' : (Option Outcome × Writes) × τ → ℝ≥0∞) (top : ∀ r, F' r ≤ 1)
    (le : ∀ r s', F (r, s') ≤ F' (r, e s') + (C.Q - s'.2 : ℕ) * ENNReal.ofReal δ) :
    mean (detached (once C) C ball k (some m) s) F ≤ (if s.2 < C.Q then mean (unif Out) fun a =>
      mean (offer k.pub (ball (seedOf a))) fun x => mean (unif Out) fun b =>
        F' ((some x, [(m, [(x.1, if x.2.isSome then a else b)])]), e (s.1 ++ noted m x, s.2 + 1))
      else F' ((none, []), e s)) + (C.Q - s.2 : ℕ) * ENNReal.ofReal δ := by
  rw [mean_detached h1 hm hε good]
  split_ifs with h
  · refine (mean_mono _ fun y _ => mean_mono _ fun a _ => le _ _).trans ?_
    simp only [mean_add_const]
    refine (add_le_add_left (attempt_le good.2 (fun a => ball (seedOf a))
      (φ := fun a x => F' ((some x, [(m, [(x.1, a)])]), e (s.1 ++ noted m x, s.2 + 1))) fun _ _ => top _) _).trans ?_
    rw [add_assoc, show C.Q - s.2 = C.Q - (s.2 + 1) + 1 by omega, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _)]
    gcongr; exact good.1
  · exact le _ s
omit h1 hm hε good
theorem finish {a b : ℝ≥0∞} (hb : b ≠ ⊤) (hδ : 0 ≤ δ) (h : a ≤ b + (C.Q - 0 : ℕ) * ENNReal.ofReal δ) :
    a.toReal ≤ chain [⟨1, 1, C.Q * δ⟩] b.toReal := by
  have := Common.toReal_le_add hb (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hδ, Nat.sub_zero] at this
  simpa [chain] using this
/-- **The premises of `Ordinary`, `Released` and `Unguarded` hold for one stock attempt,** with one stage whose error is `δ` for each
attempt, if the cap `ε` on the chance of a commitment is at least `2^-6141`. A release excuses its own commitment alone. Keys on a matrix with `fine A > δ`
are rare. Two premises hold by definition and are not listed: the key is
`ideal Stock.key`, so its ratio is 1, and `fix` makes no call. -/
theorem stock_attempt_fits (C : Caps) (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1) (hm : 1 ≤ C.m) (hε : 1 / 2 ^ 6141 ≤ C.ε) :
    Close (once C) C (Good δ) (chain [⟨1, 1, C.Q * δ⟩]) ∧
    CloseStrict C (sparing C) (fun st m w => (m, w) ∈ st) (Good δ) (chain [⟨1, 1, C.Q * δ⟩]) ∧
    Light (once C) 2 ∧ Fresh (once C) C (Good δ) ∧ (∀ k x s, ((sparing C).step k x s).Calls (fun _ => true) 2) ∧
    (∀ k x s, Good δ k → Only C.Fit ((sparing C).step k.pub x s)) ∧ spoilt (once C) (Good δ) ≤ 1 / 2 ^ 395 / δ := by
  refine ⟨fun ball k D good => ?_, fun ball k D good => ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [← mean_ind (E := fun r : Prop × Armed × ℕ => r.1 ∧ True), ← mean_ind (E := fun r : Prop × Armed × ℕ => r.1)]
    refine finish (mean_ind_ne_top _ _) h0.le (adaptive _ _ id id (fun s => C.Q - s.2) _ ?_ (fun _ _ h => h.1) D ([], 0))
    rintro (_ | m) s F F' top le
    · exact ((KeyOnly.mean_map' ..).trans (mean_pure ..)).trans_le ((le _ s).trans (by rw [show fixed ball _ = PMF.pure _ from rfl, mean_pure]))
    · refine (step_le h1 hm hε good ball m s id F F' top le).trans (add_le_add_left (le_of_eq ?_) _)
      show _ = mean (fixed ball (if s.2 < C.Q then _ else _)) F'
      split_ifs
      · simp only [fixed, mean_bind, mean_pure, id]
      · exact (mean_pure ..).symm
  · rw [← mean_ind (E := fun r : (Prop × Bytes × High) × Armed × ℕ => r.1.1 ∧ True ∧ ¬ (r.1.2.1, r.1.2.2) ∈ r.2.1),
      ← mean_ind (E := fun r : (Prop × Bytes × High) × Unit × ℕ × Armed => r.1.1 ∧ r.1.2 ∉ r.2.2.2)]
    refine finish (mean_ind_ne_top _ _) h0.le (adaptive _ _ id (fun s : Armed × ℕ => ((), s.2, s.1)) (fun s => C.Q - s.2) _ ?_
      (fun _ _ h => ⟨h.1, h.2.2⟩) D ([], 0))
    rintro (_ | m) s F F' top le
    · refine ((KeyOnly.mean_map' ..).trans (mean_pure ..)).trans_le ((le _ s).trans (add_le_add_left (le_of_eq ?_) _))
      rw [spared, KeyOnly.mean_map', show (sparing C).step k.pub none _ = .ret (k.pub, ()) from rfl, lawWith, mean_pure]
    · refine (step_le h1 hm hε good ball m s _ F F' top le).trans (add_le_add_left (le_of_eq ?_) _)
      rw [spared, KeyOnly.mean_map']
      simp only [lawWith, mean_bind, spare, allow_planned h1 hm hε good]
      split_ifs
      · refine mean_congr _ fun a _ => Eq.symm ((mean_pure ..).trans ?_)
        simp only [*, if_true]
        show mean (PMF.bind _ fun z => PMF.bind _ fun y => PMF.bind _ fun f => PMF.pure _) _ = _
        simp only [mean_bind, mean_pure, planned, KeyOnly.mean_map', ← one_value, fixed]
        refine mean_congr _ fun x _ => mean_congr _ fun v _ => ?_
        rcases x with ⟨w, _ | z⟩ <;> simp [patch, noted]
      · refine Eq.symm ((mean_congr _ fun a _ => (mean_pure ..).trans ?_).trans (mean_const ..))
        simp only [*, if_false]
        exact (mean_pure ..).trans (mean_pure ..)
  · rintro k (_ | m) s
    · trivial
    · exact ⟨by simp, fun | none => trivial | some _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rintro k (_ | m) s
    · exact ⟨trivial, Nat.zero_le _⟩
    · show Prog.Calls _ (if s.2 < C.Q then _ else _) 2 ∧ Leaves _ (if s.2 < C.Q then _ else _)
      split_ifs
      · exact ⟨fun _ => ⟨by simp, fun _ _ _ => trivial⟩, fun _ _ _ _ => one_le_two⟩
      · exact ⟨trivial, Nat.zero_le _⟩
  · rintro k (_ | m) s good
    · trivial
    · exact ⟨fun n hn => (allow_opening h1 hm hε good n).2 hn, fun | none => trivial | some _ => ⟨trivial, fun _ => trivial⟩⟩
  · rintro k (_ | m) s
    · trivial
    · exact fun _ => ⟨by simp, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  · rintro k (_ | m) s good
    · trivial
    · exact fun a _ => ⟨trivial, fun o => ⟨fun n hn => (allow_planned h1 hm hε good a o n).2 hn, fun _ => trivial⟩⟩
  · have : (ideal Stock.key).toOuterMeasure {k | ¬ Good δ k} ≤ .ofReal (1 / 2 ^ 395 / δ) := by
      rw [← mean_ind]
      show mean (PMF.bind _ fun a => PMF.bind _ fun s => PMF.pure (a, s)) _ ≤ _
      simp only [mean_bind, mean_pure]
      calc _ ≤ mean (unif (Rho × Mat)) fun a => ind (1 < fine a.2 / δ) := mean_mono _ fun a _ => mean_le _ fun s hs =>
            ind_mono fun h => by rw [one_lt_div h0]; exact not_le.1 fun l => h ⟨l, Stock.key_short hs⟩
        _ = mean (unif Mat) fun A => ind (1 < fine A / δ) := by
            rw [mean_unif_prod]; exact mean_const (unif Rho) (mean (unif Mat) fun A => ind (1 < fine A / δ))
        _ ≤ _ := (mean_ind_lt _ fun A => div_nonneg (Main.meanFine.1 A) h0.le).trans (ENNReal.ofReal_le_ofReal (by
            rw [← Finset.expect_div]; exact div_le_div_of_nonneg_right Main.meanFine.2 h0.le))
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this
end LowerBounds.Exact.Once
