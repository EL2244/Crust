import ExactSeeds.Statement.Gated
import ExactSeeds.Joined.Proof.SignsValues
import ExactSeeds.Shares.Witness.FurtherRelease
/-! # The loop with a number of gates: its law, its rate, and the output of a run on the first attempts and gates of a batch -/
noncomputable section
namespace ExactSeeds.Proof.Gated
open Classical Finset Function Common Completes
open ExactSeeds.Proof.Runs ExactSeeds.Proof.Loop
open ExactSeeds.Joined.Proof (mean_many_take wired_new)
open LowerBounds.Exact (law fixedHash cAt)
open scoped ENNReal

section Numbers
variable {p a : ℝ}
theorem fails_nonneg (pa : p ≤ a) (a1 : a ≤ 1) : ∀ m g, 0 ≤ fails p a m g
  | 0, _ | _ + 1, 0 => by rw [fails]; exacts [zero_le_one, by simp]
  | m + 1, g + 1 => by
    rw [fails]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 pa) (fails_nonneg pa a1 m g)) (mul_nonneg (sub_nonneg.2 a1) (fails_nonneg pa a1 m _))
variable (p0 : 0 ≤ p) (pa : p ≤ a) (a1 : a ≤ 1)
include p0 pa a1
theorem fails_le_one : ∀ m g, fails p a m g ≤ 1
  | 0, _ | _ + 1, 0 => by rw [fails]; simp
  | m + 1, g + 1 => by
    rw [fails]
    nlinarith [mul_nonneg (sub_nonneg.2 pa) (sub_nonneg.2 (fails_le_one m g)),
      mul_nonneg (sub_nonneg.2 a1) (sub_nonneg.2 (fails_le_one m (g + 1)))]
/-- A further gate lowers the chance to fail. -/
theorem fails_anti : ∀ m g, fails p a m (g + 1) ≤ fails p a m g
  | 0, _ => by rw [fails, fails] <;> simp
  | m + 1, 0 => (fails_le_one p0 pa a1 _ _).trans_eq (by rw [fails]; simp)
  | m + 1, g + 1 => by
    rw [fails, fails]
    exact add_le_add (mul_le_mul_of_nonneg_left (fails_anti m g) (sub_nonneg.2 pa))
      (mul_le_mul_of_nonneg_left (fails_anti m (g + 1)) (sub_nonneg.2 a1))
end Numbers
theorem toReal_not {α : Type} (p : PMF α) (E : α → Prop) :
    (mean p fun a => ind ¬ E a).toReal = 1 - (mean p fun a => ind (E a)).toReal := by
  have := congrArg ENNReal.toReal (mean_ind_add_not p E)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at this
  linarith

section Values
variable (H : Bytes → Out) (σ : Slots) (A : Mat) (s : Pair) (mu : Bytes)
/-- The result of the loop on given nonces. -/
def turn : List (Vec 5 ℤ) → ℕ → Option Sig
  | y :: ys, g + 1 => if AllClear H σ A s mu y then (Loop.capped H σ A s mu y).elim (turn ys g) some else turn ys (g + 1)
  | _, _ => none
variable {H σ A s mu}
theorem pass_clear {y} (c : AllClear H σ A s mu y) : pass (fixedHash H) A s mu y = pure (Loop.capped H σ A s mu y) := by
  obtain ⟨⟨a, -⟩, ⟨b, -⟩, d, -⟩ := c
  rw [near_leakW _ _ 0] at a
  rw [keptOf_leakY, near_leakY _ _ (keptOf 0), ← keptOf_leakY] at b
  rw [freshOf_leakY, near_leakY _ _ (freshOf 0), ← freshOf_leakY] at d
  rw [← capped_eq, if_neg fun o => o.elim a (·.elim b d)]
theorem gated_zero (g) : gated (fixedHash H) σ A s mu 0 g = pure none := by rw [gated]; simp
theorem gated_no_gate (m) : gated (fixedHash H) σ A s mu m 0 = pure none := by rw [gated]; simp
theorem gated_succ (m g) : gated (fixedHash H) σ A s mu (m + 1) (g + 1) = sample (nonce 5) >>= fun y =>
    if AllClear H σ A s mu y then (Loop.capped H σ A s mu y).elim (gated (fixedHash H) σ A s mu m g) fun x => pure (some x)
    else gated (fixedHash H) σ A s mu m (g + 1) := by
  rw [gated]
  refine congrArg _ (funext fun y => ?_)
  dsimp only
  rw [challengeOf_fixed, pure_bind]
  by_cases c : AllClear H σ A s mu y
  · rw [if_pos c, pass_clear c, pure_bind]
    simp only [AllClear, LowClear, chal] at c
    rw [if_pos c]
  · rw [if_neg c]
    simp only [AllClear, LowClear, chal] at c
    rw [if_neg c]
/-- A signature of the loop is that of a pass. -/
theorem gated_pass {x : Sig} : ∀ m g, some x ∈ (law (gated (fixedHash H) σ A s mu m g)).support → ∃ y, Loop.capped H σ A s mu y = some x
  | 0, _, h => by rw [gated_zero, law_pure] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  | _ + 1, 0, h => by rw [gated_no_gate, law_pure] at h; cases (PMF.mem_support_pure_iff _ _).1 h
  | m + 1, g + 1, h => by
    rw [gated_succ, law_sample_seq, PMF.mem_support_bind_iff] at h
    obtain ⟨y, -, h⟩ := h
    split_ifs at h
    · cases e : Loop.capped H σ A s mu y with
      | none => rw [e] at h; exact gated_pass m g h
      | some z =>
        rw [e, Option.elim_some, law_pure] at h
        exact ⟨y, e.trans ((PMF.mem_support_pure_iff _ _).1 h).symm⟩
    · exact gated_pass m _ h
/-- The loop on nonces that are drawn ahead, by parts. -/
theorem ahead (φ : Option Sig → ℝ≥0∞) : ∀ m g, (mean (many m (nonce 3) 0) fun kept => mean (many m (nonce 2) 0) fun fresh =>
      φ (turn H σ A s mu ((List.range m).map fun i => join (kept i) (fresh i)) g)) = mean (law (gated (fixedHash H) σ A s mu m g)) φ
  | 0, g => by simp only [List.range_zero, List.map_nil, turn, mean_const, gated_zero, law_pure, mean_pure]
  | m + 1, 0 => by simp only [map_range_succ, turn, mean_const, gated_no_gate, law_pure, mean_pure]
  | m + 1, g + 1 => by
    simp only [many_succ, mean_bind, mean_map, map_range_succ, Loop.cons, turn, gated_succ, law_sample_seq, mean_nonce_join]
    refine congrArg _ (funext fun a => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun b => ?_)
    by_cases c : AllClear H σ A s mu (join a b)
    · simp only [eq_true c, if_true]
      cases Loop.capped H σ A s mu (join a b) with
      | none => exact ahead φ m g
      | some x => simp only [mean_const, Option.elim_some, law_pure, mean_pure]
    · simp only [eq_false c, if_false]
      exact ahead φ m (g + 1)
variable (h1 : size s.1 ≤ 4) (h2 : size s.2 ≤ 4)
include h1 h2
theorem capped_marked {y} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (c : ¬ AllClear H σ A s mu y) : Loop.capped H σ A s mu y = none :=
  (Prog.ret.inj ((honest_marked (B := 0) c 0).symm.trans (honest_capped h1 h2 hy fun _ => ⟨le_rfl, le_rfl⟩))).symm
theorem inTurn_turn {B : ℤ} : ∀ (ys : List (Vec 5 ℤ)) (ms : List (Vec 6 ℤ)), (∀ y ∈ ys, ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) →
    (∀ m ∈ ms, ∀ k, 0 ≤ m k ∧ m k ≤ B) → inTurn (fixedHash H) σ B A s mu ys ms = pure (turn H σ A s mu ys ms.length)
  | [], _, _, _ => by rw [inTurn_nil, turn]; simp
  | _ :: _, [], _, _ => inTurn_no_gate ..
  | y :: ys, m :: ms, hy, hm => by
    have hy' := fun z hz => hy z (.tail _ hz)
    rw [inTurn_cons, List.length_cons, turn]
    split_ifs with c
    · rw [honest_capped h1 h2 (hy y (.head _)) (hm m (.head _)), pure_bind]
      cases Loop.capped H σ A s mu y with
      | none => exact inTurn_turn ys ms hy' fun z hz => hm z (.tail _ hz)
      | some x => rfl
    · exact inTurn_turn ys (m :: ms) hy' hm
theorem loop_eq (φ : Option Sig → ℝ≥0∞) : ∀ m g, m ≤ g → mean (law (gated (fixedHash H) σ A s mu m g)) φ =
    mean (law (firstSome (cappedPass (fixedHash H) σ A s mu) m)) φ
  | 0, _, _ => by rw [gated_zero, firstSome_zero]
  | _ + 1, 0, h => absurd h (by omega)
  | m + 1, g + 1, h => by
    rw [gated_succ, firstSome_succ, cappedPass_eq, bind_assoc, law_sample_seq, law_sample_seq, mean_bind, mean_bind, ← cappedPass_eq]
    refine mean_congr _ fun y hy => ?_
    rw [pure_bind]
    split_ifs with c
    · cases Loop.capped H σ A s mu y with
      | none => exact loop_eq φ m g (by omega)
      | some x => rfl
    · rw [capped_marked h1 h2 (nonce_range hy) c]
      exact loop_eq φ m (g + 1) (by omega)
/-- An attempt takes a gate only if all places pass. -/
theorem clear_le (B : ℕ) : mean (nonce 5) (fun y => ind (AllClear H σ A s mu y)) ≤ .ofReal (0.195356 + wide B A) := by
  have three := mean_three middle_low middle_nonce (eW := fun a => scale (cAt H mu a) s.2) (eY := fun a => scale (cAt H mu a) s.1)
    (fun a => Regularity.abs_scale_key _ h2) (fun a => Regularity.abs_scale_key _ h1) (always 6) (always 3) (always 2)
  have real := leaks_real_le B A (fun a => scale (cAt H mu a) s.2) (fun a => scale (cAt H mu a) s.1) (φ := fun _ lw ly =>
    ind (Spills (always 6) lw) * (ind (Spills (always 3) (keptOf ly)) * ind (Spills (always 2) (freshOf ly))))
    fun _ _ _ => mul_le_one' (ind_le_one _) (mul_le_one' (ind_le_one _) (ind_le_one _))
  rw [three, mean_realDraw] at real
  simp only [rate_always, mul_one] at real
  rw [ENNReal.ofReal_add (by norm_num) (wide_nonneg B A)]
  refine le_trans (mean_mono _ fun y _ => ?_) (real.trans (add_le_add (ENNReal.ofReal_le_ofReal allPass_le) le_rfl))
  simp only [← ind_and]
  exact ind_mono fun ⟨⟨_, a⟩, ⟨_, b⟩, _, c⟩ => ⟨⟨a, trivial⟩, ⟨b, trivial⟩, c, trivial⟩
/-- The loop fails with chance at most `fails p a`, if an attempt signs with chance at least `p` and takes a gate with chance at most `a`. -/
theorem gated_fails {p a : ℝ} (p0 : 0 ≤ p) (hp : p ≤ (mean (nonce 5) fun y => ind (Loop.capped H σ A s mu y ≠ none)).toReal)
    (ha : (mean (nonce 5) fun y => ind (AllClear H σ A s mu y)).toReal ≤ a) (a1 : a ≤ 1) :
    p ≤ a ∧ ∀ m g, (mean (law (gated (fixedHash H) σ A s mu m g)) fun o => ind ¬ o ≠ none).toReal ≤ fails p a m g := by
  set u := mean (nonce 5) fun y => ind (AllClear H σ A s mu y ∧ Loop.capped H σ A s mu y = none)
  have split : u + (mean (nonce 5) fun y => ind (Loop.capped H σ A s mu y ≠ none)) = mean (nonce 5) fun y => ind (AllClear H σ A s mu y) := by
    rw [← mean_add]
    refine mean_congr _ fun y hy => ?_
    by_cases c : AllClear H σ A s mu y
    · by_cases e : Loop.capped H σ A s mu y = none
      · rw [ind_pos ⟨c, e⟩, ind_neg (not_not.2 e), ind_pos c, add_zero]
      · rw [ind_neg fun d => e d.2, ind_pos e, ind_pos c, zero_add]
    · rw [ind_neg fun d => c d.1, ind_neg (not_not.2 (capped_marked h1 h2 (nonce_range hy) c)), ind_neg c, add_zero]
  have ut : u ≠ ⊤ := mean_ind_ne_top _ _
  have e₁ := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add ut (mean_ind_ne_top _ _)] at e₁
  have e₂ := toReal_not (nonce 5) (AllClear H σ A s mu)
  have u0 : 0 ≤ u.toReal := ENNReal.toReal_nonneg
  have pa : p ≤ a := by linarith
  have one (m g) : (mean (law (gated (fixedHash H) σ A s mu m g)) fun o => ind ¬ o ≠ none).toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (ENNReal.ofReal_one ▸ mean_ind_le_one _ _)
  refine ⟨pa, fun m => ?_⟩
  induction m with
  | zero => exact fun g => (one 0 g).trans_eq (by rw [fails]; simp)
  | succ m ih =>
    rintro (_ | g)
    · exact (one _ 0).trans_eq (by rw [fails]; simp)
    have f₀ := fails_nonneg pa a1 m g
    have f₁ := fails_nonneg pa a1 m (g + 1)
    have f₂ := fails_anti p0 pa a1 m g
    have step : mean (law (gated (fixedHash H) σ A s mu (m + 1) (g + 1))) (fun o => ind ¬ o ≠ none) ≤ u * .ofReal (fails p a m g) +
        (mean (nonce 5) fun y => ind ¬ AllClear H σ A s mu y) * .ofReal (fails p a m (g + 1)) := by
      rw [gated_succ, law_sample_seq, mean_bind, ← mean_mul_const, ← mean_mul_const, ← mean_add]
      refine mean_mono _ fun y _ => ?_
      have up (g) := (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) (fails_nonneg pa a1 m g)).2 (ih g)
      split_ifs with c
      · cases e : Loop.capped H σ A s mu y with
        | none => exact (up g).trans (le_self_add.trans' (by rw [ind_pos ⟨c, rfl⟩, one_mul]))
        | some x => rw [Option.elim_some, law_pure, mean_pure, ind_neg (by simp)]; exact zero_le
      · exact (up (g + 1)).trans (le_add_self.trans' (by rw [ind_pos c, one_mul]))
    have vt : (mean (nonce 5) fun y => ind ¬ AllClear H σ A s mu y) ≠ ⊤ := mean_ind_ne_top _ _
    refine (ENNReal.toReal_mono (by finiteness) step).trans ?_
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal f₀, ENNReal.toReal_ofReal f₁, e₂, fails]
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 f₂), mul_nonneg (sub_nonneg.2 hp) f₀]
end Values

theorem gatedLoop : GatedLoop := fun _ _ _ _ _ m g h1 h2 h => ext_mean fun φ => loop_eq h1 h2 φ m g h

/-- The output of a run on the first `m` attempts and `g` gates of a first batch has the law of the loop. -/
theorem mean_output_part {E : Scene} {q : BatchReq E.Γ.N} {r : RunReq E.Γ.N} {k m g : ℕ} {named : ℕ → Vec 6 ℤ} (M : Protocol.Marks)
    (h1 : size E.s.1 ≤ 4) (h2 : size E.s.2 ≤ 4) (small : E.Γ.f ≤ 127) (range : ∀ g p, 0 ≤ named g p ∧ named g p ≤ E.Γ.f * 1023)
    (e : q.attempts = (List.range k).map fun i => ((0, i), (0, i))) (le : m ≤ k ∧ k ≤ q.kept ∧ k ≤ q.fresh)
    (er : r.attempts = (List.range m).map (0, ·) ∧ r.gates = (List.range g).map (0, ·)) (z : E.ρ.Z) (φ : Option Sig → ℝ≥0∞) :
    mean (law (E.vals.go 0 q z named (Held.empty E.ρ))) (fun h => φ (output r h)) =
      mean (law (gated (fixedHash E.H) E.Γ.σ E.a.2 E.s (E.mu r.msg) m g)) φ := by
  let out (kp : ℕ → Vec 3 ℤ) (f : ℕ → Vec 2 ℤ) := turn E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) ((List.range m).map fun i => join (kp i) (f i)) g
  have one kp (hk : kp ∈ (many q.kept (nonce 3) 0).support) f (hf : f ∈ (many q.fresh (nonce 2) 0).support) w ω ζ :
      output r (laid E q 0 named (Held.empty E.ρ) kp f w ω ζ) = out kp f := by
    have a := output_eq (E := E) (r := r) (h := laid E q 0 named (Held.empty E.ρ) kp f w ω ζ) M h2 small
      (fun y hy => by
        rw [er.1] at hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        exact (wired_new e ((List.mem_range.1 hi).trans_le le.1)).1)
      (fun y hy => by
        rw [er.2] at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
        exact gate_range (range i) (w i))
    have b : (List.range m).map ((laid E q 0 named (Held.empty E.ρ) kp f w ω ζ).nonce ∘ (0, ·)) =
        (List.range m).map fun i => join (kp i) (f i) :=
      List.map_congr_left fun i hi => (wired_new e ((List.mem_range.1 hi).trans_le le.1)).2
    rw [er.1, er.2, List.map_map, List.map_map, b, inTurn_turn h1 h2 _ _ (fun y hy => ?_) fun y hy => ?_, List.length_map,
      List.length_range] at a
    · exact (Prog.ret.inj a).symm
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      have hi := List.mem_range.1 hi
      exact join_range (mem_many hk i (by omega)) (mem_many hf i (by omega))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact gate_range (range i) (w i)
  have same kp kp' f f' (a : ∀ i < m, kp i = kp' i) (b : ∀ i < m, f i = f' i) : out kp f = out kp' f' :=
    congrArg (turn _ _ _ _ _ · g) (List.map_congr_left fun i hi => by rw [a i (List.mem_range.1 hi), b i (List.mem_range.1 hi)])
  rw [← ahead, ← mean_many_take _ _ m q.kept _ (by omega) fun v v' a =>
    mean_congr _ fun f _ => congrArg φ (same v v' f f a fun _ _ => rfl), go_eq]
  simp only [law_bind, mean_bind, law_pure, mean_pure]
  refine mean_congr _ fun kp hk => ?_
  rw [← mean_many_take _ _ m q.fresh _ (by omega) fun v v' a => congrArg φ (same kp kp v v' (fun _ _ => rfl) a)]
  refine mean_congr _ fun f hf => ?_
  simp only [one kp hk f hf, mean_const]
end ExactSeeds.Proof.Gated
