import Moulin.Proof.LockTop
/-! # The game of release with locks can be played and won, and its parts are needed

One attempt at one party, at the small row, with corrupt shares 0. -/
noncomputable section
namespace Moulin.Locks.Witness
open Classical Common Finset Function Moulin.Proof
open scoped ENNReal

/-- The two places of a lock at one party. -/
def at0 : Fin (2 * 1) := ⟨0, by decide⟩
def at1 : Fin (2 * 1) := ⟨1, by decide⟩
/-- A coordinator on one attempt that returns the value `v'` and `f` of the round-2 message as the sum. It reads each lock
as a seed, asks `G` there, and wins if the response less the stream is `z`. -/
def player (v : Fp) (cel : Fin 120) (v' : Fp) (f : F → F) (z : Vec 5 Fq) : Player 1 1 :=
  .ask (0, .second v cel 0) fun r =>
  .ask (0, .third v' (f (r.getD 0)) z) fun y =>
  match y with
  | none => .ret False
  | some (L, resp) =>
    .ask (0, .hide (L 0 at0, L 0 at1)) fun g0 =>
    .ask (0, .hide (L 1 at0, L 1 at1)) fun g1 =>
    .ret (g0.map (resp - ·) = some z ∨ g1.map (resp - ·) = some z)

/-- **Shows.** Every value has a cell that passes, and on a passing attempt an honest coordinator gets the response for
certain, in both games. -/
def Shows : Prop := (∀ v : Fp, ∃ cel : Fin 120, outcome Row.small v cel ≠ none) ∧
  ∀ v (cel : Fin 120) z, outcome Row.small v cel ≠ none →
    (attempts 1 (none, .start) (real Row.small (0 : Fin 1))).Pr (player v cel v id z) = 1 ∧
    (attempts 1 (.inl .start) (ideal Row.small (0 : Fin 1))).Pr (player v cel v id z) = 1

theorem zero_lock {m : ℕ} (ρ : Row) (v' : Fp) (δ₂ : F) (l : Fin 2) : (0 : Shares m).lock ρ v' δ₂ l = 0 := by
  have := lock_sub ρ v' δ₂ l (0 : Shares m) 0; rwa [sub_self, sub_self] at this

theorem exists_cel (v : Fp) : ∃ cel : Fin 120, outcome Row.small v cel ≠ none := by
  have : Fact (Intervals.Wide Row.small) := ⟨by norm_num [Intervals.Wide, Row.small]⟩
  obtain ⟨ha, -⟩ := Select.top_run (ρ := Row.small) v
  obtain ⟨-, -, -, -, h⟩ := Select.holds (ρ := Row.small) v
  obtain ⟨d, hd⟩ := h 0 (by norm_num)
  have e : Select.down (Select.top Row.small v) 0 = Select.top Row.small v := by unfold Select.down; omega
  rw [e] at hd
  refine ⟨⟨_, ha⟩, fun ho => ?_⟩
  simp only [outcome] at ho
  fin_cases d <;> simp_all
  all_goals split_ifs at ho
theorem mean_one {α : Type} (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a = 1) : mean p g = 1 := by
  rw [show g = fun _ => 1 from funext h, Proof.mean_const]

theorem real_shows (v : Fp) (cel : Fin 120) (z : Vec 5 Fq) (ho : outcome Row.small v cel ≠ none) :
    win (par (real Row.small (0 : Fin 1))) (player v cel v id z) (fun _ => (none, .start)) = 1 := by
  simp only [player, win_ask, win_ret, par, real, realAt, Seed.get, Seed.read, Proof.mean_map, Proof.mean_bind, Proof.mean_pure,
    update_self, Option.getD_some, id, PMF.pure_bind, Option.elim]
  refine mean_one _ fun ks => mean_one _ fun K => mean_one _ fun g => ?_
  obtain ⟨l₀, hl₀⟩ := Option.ne_none_iff_exists'.1 ho
  have o := oneOpens Row.small (by simp) v cel cel.2 l₀
  have hz : (total v cel K - 0).lock Row.small v (total v cel K - 0).second l₀ = 0 := by
    rw [sub_zero, ((sums 1 Row.small v _ l₀).2 v cel K o.2.1).2]
    have hf : (lockPoly (set Row.small v l₀)).eval (arg cel l₀ : Fp) = 0 :=
      (vanishes _ _ o.2.2 (by have := cel.2; simp only [arg]; split_ifs <;> omega)).2 (o.1.2 hl₀)
    have hd : K.2.1 + (total v cel K).second - algebraMap Fp F v * K.1 = 0 := by
      simp only [Shares.second, total]; ring
    rw [hf, hd]; exact gather_zero_element _
  have hks : (place (0 : Fin 1) ks at0, place (0 : Fin 1) ks at1) = ks := by simp [place, at0, at1]
  fin_cases l₀
  · simp only [Fin.zero_eta] at hz
    simp only [hz, zero_add, hks, if_true, PMF.pure_map, Proof.mean_pure]
    refine mean_one _ fun a => ?_
    simp
  · simp only [Fin.mk_one] at hz
    split_ifs with h0
    · simp only [PMF.pure_map, Proof.mean_pure]
      refine mean_one _ fun a => ?_
      simp
    · simp only [Proof.mean_pure, hz, zero_add, hks, if_true, PMF.pure_map]
      simp
theorem pmf_bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl

theorem ideal_shows (v : Fp) (cel : Fin 120) (z : Vec 5 Fq) (ho : outcome Row.small v cel ≠ none) :
    win (par (ideal Row.small (0 : Fin 1))) (player v cel v id z) (fun _ => .inl .start) = 1 := by
  obtain ⟨l₀, hl₀⟩ := Option.ne_none_iff_exists'.1 ho
  have h2 : (0 : Shares 1).second = 0 := by simp [Shares.second]
  simp only [player, win_ask, win_ret, par, ideal, Proof.mean_map, update_self, Option.getD_some, id,
    h2, sub_zero, true_and, hl₀, Option.map_some, simThird, pmf_bind_eq, pmf_pure_eq]
  simp only [if_true, Proof.mean_bind, Proof.mean_pure]
  refine mean_one _ fun u => mean_one _ fun ks => mean_one _ fun R => mean_one _ fun W => ?_
  have hks : (place (0 : Fin 1) ks at0, place (0 : Fin 1) ks at1) = ks := by simp [place, at0, at1]
  fin_cases l₀
  · simp [zero_lock, hks]
  · by_cases h0 : (W at0, W at1) = ks
    · simp [zero_lock, hks, h0]
    · simp [zero_lock, hks, h0]
theorem shows : Shows := ⟨exists_cel, fun v cel z ho => by
  rw [Pr_attempts, Pr_attempts, real_shows v cel z ho, ideal_shows v cel z ho]; simp⟩

/-! ## Controls -/
/-- A broken party at place 0 among one. Its lock rows check the claims `c`, and if `masked` is false its mask `φ` is 0. -/
def brokenAt (c : Fp → F → Fin 2 → ℕ → Claim (Fin 9)) (masked : Bool) :
    (x : Call 1) → Seed → Phase (Shares 1) → PMF (x.Reply × (Option Seed × Phase (Shares 1)))
  | .second v cel C, s, .start => (unif (Keys 1)).map fun K =>
      let K' : Keys 1 := (K.1, if masked then K.2.1 else 0, K.2.2)
      (some (total v cel K' - C).second, (some s, .sent (total v cel K' - C)))
  | .third v' δ₂ z, s, .sent S => s.read.map fun r =>
      (some (fun l => (gather 1 fun j => (c v' δ₂ l j).check (S.2.2 l j)) + place 0 s.ks, z + r.1), (some r.2, .done))
  | x, s, t => realAt Row.small 0 x s t
def broken (c : Fp → F → Fin 2 → ℕ → Claim (Fin 9)) (masked : Bool) (x : Call 1)
    (σ : Option Seed × Phase (Shares 1)) : PMF (x.Reply × (Option Seed × Phase (Shares 1))) :=
  (Seed.get σ.1).bind fun s => brokenAt c masked x s σ.2

/-- The lock rows with no polynomial: row `j` checks `Ext_j(δ')` alone. -/
def noPoly (v' : Fp) (δ₂ : F) (_ : Fin 2) (j : ℕ) : Claim (Fin 9) :=
  ⟨Fin.cons 1 (Fin.cons (-algebraMap Fp F v') fun _ => 0), -algebraMap Fp F (extend δ₂ (point j))⟩

/-- **The polynomial is needed.** Some cell fails the test at every value. With no polynomial in the lock rows, an honest
reply to such an attempt gives the coordinator the response for certain; the ideal game never does. -/
def PolyNeeded : Prop := ∀ v : Fp, ∃ cel : Fin 120, outcome Row.small v cel = none ∧ ∀ z,
  (attempts 1 (none, .start) (broken (fun v' δ₂ l j => noPoly v' δ₂ l j) true)).Pr (player v cel v id z) = 1 ∧
  (attempts 1 (.inl .start) (ideal Row.small (0 : Fin 1))).Pr (player v cel v id z) = 0

theorem exists_fail (v : Fp) : ∃ cel : Fin 120, outcome Row.small v cel = none := by
  have : Fact (Intervals.Wide Row.small) := ⟨by norm_num [Intervals.Wide, Row.small]⟩
  obtain ⟨m', n, l', ml, hn, tot, n6, m7, l1, l2, s1, s2, adm⟩ := Select.shape (ρ := Row.small) v
  have ha := (Select.top_run (ρ := Row.small) v).1
  refine ⟨⟨Select.down (Select.top Row.small v) 100, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
  have n0 : ¬ Select.Opens Row.small v 0 (Select.down (Select.top Row.small v) 100) := fun h => by
    simp only [Select.Opens] at h
    obtain ⟨i, hi, e⟩ := (s1 _).1 h
    clear s1 s2 adm; unfold Select.down at *; omega
  have n1 : ¬ Select.Opens Row.small v 1 (Select.down (Select.top Row.small v) 100) := fun h => by
    simp only [Select.Opens, show ((1 : Fin 2) = 0) = False from by decide, if_false] at h
    obtain ⟨i, hi, e⟩ := (s2 _).1 h
    clear s1 s2 adm; unfold Select.down at *; omega
  simp only [outcome, n0, n1, if_false]
theorem mean_zero' {α : Type} (p : PMF α) {g : α → ℝ≥0∞} (h : ∀ a, g a = 0) : mean p g = 0 := by
  rw [show g = fun _ => 0 from funext h, Proof.mean_const]

theorem noPoly_zero (v : Fp) (cel : ℕ) (K : Keys 1) (l : Fin 2) (j : Fin (2 * 1 + 2)) :
    (noPoly v (total v cel K).second l j).check ((total v cel K).2.2 l j) = 0 := by
  simp only [Claim.check, noPoly, total, masks, Shares.second]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, zero_mul, sum_const_zero, add_zero, extend_sub, extend_smul, map_sub, map_mul]
  ring

theorem broken_poly (v : Fp) (cel : Fin 120) (z : Vec 5 Fq) :
    win (par (broken (fun v' δ₂ l j => noPoly v' δ₂ l j) true)) (player v cel v id z) (fun _ => (none, .start)) = 1 := by
  simp only [player, win_ask, win_ret, par, broken, brokenAt, realAt, Seed.get, Seed.read, Proof.mean_map, Proof.mean_bind, Proof.mean_pure,
    update_self, Option.getD_some, id, PMF.pure_bind, Option.elim, if_true, sub_zero]
  refine mean_one _ fun ks => mean_one _ fun K => mean_one _ fun g => ?_
  have hz : ∀ l, (gather 1 fun j => (noPoly v (total v cel (K.1, K.2.1, K.2.2)).second l j).check
      ((total v cel (K.1, K.2.1, K.2.2)).2.2 l j)) = 0 := fun l => by
    funext ι; simp only [gather, noPoly_zero, mul_zero, sum_const_zero, Pi.zero_apply]
  have hks : (place (0 : Fin 1) ks at0, place (0 : Fin 1) ks at1) = ks := by simp [place, at0, at1]
  simp [hz, hks, PMF.pure_map, Proof.mean_pure]

theorem ideal_fails (v : Fp) (cel : Fin 120) (z : Vec 5 Fq) (ho : outcome Row.small v cel = none) :
    win (par (ideal Row.small (0 : Fin 1))) (player v cel v id z) (fun _ => .inl .start) = 0 := by
  have h2 : (0 : Shares 1).second = 0 := by simp [Shares.second]
  simp only [player, win_ask, win_ret, par, ideal, Proof.mean_map, update_self, Option.getD_some, id,
    h2, sub_zero, true_and, ho, Option.map_none, simThird, pmf_bind_eq, pmf_pure_eq, if_true, Proof.mean_bind, Proof.mean_pure]
  refine mean_zero' _ fun u => mean_zero' _ fun W => mean_zero' _ fun R => ?_
  simp

theorem polyNeeded : PolyNeeded := fun v => by
  obtain ⟨cel, ho⟩ := exists_fail v
  refine ⟨cel, ho, fun z => ?_⟩
  rw [Pr_attempts, Pr_attempts, broken_poly, ideal_fails v cel z ho]; simp
/-- **The mask is needed.** With no mask `φ`, round 2 shows `Δ v`, so a coordinator that knows `v ≠ 0` can return any
`v'` with the matching sum, and it gets the response for certain on a cell that passes at `v'`; the ideal game never
gives it. -/
def MaskNeeded : Prop := ∀ v v' : Fp, v ≠ 0 → v' ≠ v → ∃ cel : Fin 120, ∀ z,
  (attempts 1 (none, .start) (broken (fun v' δ₂ l j => claim Row.small v' δ₂ l j) false)).Pr
    (player v cel v' (fun r => algebraMap Fp F v' * r / algebraMap Fp F v) z) = 1 ∧
  (attempts 1 (.inl .start) (ideal Row.small (0 : Fin 1))).Pr
    (player v cel v' (fun r => algebraMap Fp F v' * r / algebraMap Fp F v) z) = 0

theorem broken_mask (v v' : Fp) (hv : v ≠ 0) (cel : Fin 120) (z : Vec 5 Fq) (ho : outcome Row.small v' cel ≠ none) :
    win (par (broken (fun v' δ₂ l j => claim Row.small v' δ₂ l j) false))
      (player v cel v' (fun r => algebraMap Fp F v' * r / algebraMap Fp F v) z) (fun _ => (none, .start)) = 1 := by
  simp only [player, win_ask, win_ret, par, broken, brokenAt, realAt, Seed.get, Seed.read, Proof.mean_map, Proof.mean_bind, Proof.mean_pure,
    update_self, Option.getD_some, PMF.pure_bind, Option.elim, Bool.false_eq_true, if_false, sub_zero]
  refine mean_one _ fun ks => mean_one _ fun K => mean_one _ fun g => ?_
  obtain ⟨l₀, hl₀⟩ := Option.ne_none_iff_exists'.1 ho
  have o := oneOpens Row.small (by simp) v' cel cel.2 l₀
  have hz : (total v cel (K.1, 0, K.2.2)).lock Row.small v'
      (algebraMap Fp F v' * (total v cel (K.1, 0, K.2.2)).second / algebraMap Fp F v) l₀ = 0 := by
    rw [((sums 1 Row.small v' _ l₀).2 v cel _ o.2.1).2]
    have hf : (lockPoly (set Row.small v' l₀)).eval (arg cel l₀ : Fp) = 0 :=
      (vanishes _ _ o.2.2 (by have := cel.2; simp only [arg]; split_ifs <;> omega)).2 (o.1.2 hl₀)
    have hva : algebraMap Fp F v ≠ 0 := (map_ne_zero_iff _ (algebraMap Fp F).injective).2 hv
    have hd : (0 : F) + algebraMap Fp F v' * (total v cel (K.1, 0, K.2.2)).second / algebraMap Fp F v -
        algebraMap Fp F v' * K.1 = 0 := by
      simp only [Shares.second, total, sub_zero, zero_add]; field_simp; ring
    simp only [hf, hd]; exact gather_zero_element _
  have hz' : (gather 1 fun j => (claim Row.small v' (algebraMap Fp F v' * (total v cel (K.1, 0, K.2.2)).second /
      algebraMap Fp F v) l₀ j).check ((total v cel (K.1, 0, K.2.2)).2.2 l₀ j)) = 0 := hz
  have hks : (place (0 : Fin 1) ks at0, place (0 : Fin 1) ks at1) = ks := by simp [place, at0, at1]
  fin_cases l₀
  · simp only [Fin.zero_eta] at hz'
    simp only [hz', zero_add, hks, if_true, PMF.pure_map, Proof.mean_pure]
    refine mean_one _ fun a => ?_
    simp
  · simp only [Fin.mk_one] at hz'
    split_ifs with h0
    · simp only [PMF.pure_map, Proof.mean_pure]
      refine mean_one _ fun a => ?_
      simp
    · simp only [Proof.mean_pure, hz', zero_add, hks, if_true, PMF.pure_map]
      simp

theorem ideal_lie (v v' : Fp) (h : v' ≠ v) (cel : Fin 120) (f : F → F) (z : Vec 5 Fq) :
    win (par (ideal Row.small (0 : Fin 1))) (player v cel v' f z) (fun _ => .inl .start) = 0 := by
  simp only [player, win_ask, win_ret, par, ideal, Proof.mean_map, update_self, Option.getD_some, h, false_and, if_false,
    simThird, pmf_bind_eq, pmf_pure_eq, Proof.mean_bind, Proof.mean_pure]
  refine mean_zero' _ fun u => mean_zero' _ fun W => mean_zero' _ fun R => ?_
  simp

theorem maskNeeded : MaskNeeded := fun v v' hv hv' => by
  obtain ⟨cel, ho⟩ := exists_cel v'
  refine ⟨cel, fun z => ?_⟩
  rw [Pr_attempts, Pr_attempts, broken_mask v v' hv cel z ho, ideal_lie v v' hv' cel _ z]; simp
/-- **Tight.** A false value opens a lock with probability `P^-3` at least in the real game, when the key of the test row
is 0, and never in the ideal game. So the term `n P^-3` of the bound is met up to a small factor. -/
def Tight : Prop := ∀ v v' : Fp, v' ≠ v → ∃ cel : Fin 120, ∀ z,
  1 / (P : ℝ) ^ 3 ≤ (attempts 1 (none, .start) (real Row.small (0 : Fin 1))).Pr (player v cel v' id z) ∧
  (attempts 1 (.inl .start) (ideal Row.small (0 : Fin 1))).Pr (player v cel v' id z) = 0

theorem real_lie (v v' : Fp) (cel : Fin 120) (z : Vec 5 Fq) (ho : outcome Row.small v' cel ≠ none) :
    Cover.eps ≤ win (par (real Row.small (0 : Fin 1))) (player v cel v' id z) (fun _ => (none, .start)) := by
  simp only [player, win_ask, win_ret, par, real, realAt, Seed.get, Seed.read, Proof.mean_map, Proof.mean_bind, Proof.mean_pure,
    update_self, Option.getD_some, id, PMF.pure_bind, Option.elim, sub_zero]
  have e : Cover.eps = mean (unif (F × F)) fun ks => mean (unif (Keys 1)) fun K =>
      mean (unif (Vec 5 Fq)) fun g => if K.1 = 0 then 1 else 0 := by
    have h1 : (mean (unif (Keys 1)) fun K : Keys 1 => if K.1 = 0 then (1 : ℝ≥0∞) else 0) = Cover.eps := by
      rw [Proof.mean_unif_prod]
      have : ∀ a : F, (mean (unif (F × (Fin 2 → Fin (2 * 1 + 2) → F))) fun _ => if a = 0 then (1 : ℝ≥0∞) else 0) =
          if a = 0 then 1 else 0 := fun a => Proof.mean_const _ _
      simp only [this]
      rw [Proof.mean_point, PMF.uniformOfFintype_apply, Cover.eps]
    rw [← h1]; simp only [Proof.mean_const]
  rw [e]
  refine Proof.mean_mono _ fun ks => Proof.mean_mono _ fun K => Proof.mean_mono _ fun g => ?_
  by_cases h0 : K.1 = 0
  swap; · rw [if_neg h0]; exact zero_le
  rw [if_pos h0]
  refine le_of_eq (Eq.symm ?_)
  obtain ⟨l₀, hl₀⟩ := Option.ne_none_iff_exists'.1 ho
  have o := oneOpens Row.small (by simp) v' cel cel.2 l₀
  have hz : (total v cel K).lock Row.small v' (total v cel K).second l₀ = 0 := by
    rw [((sums 1 Row.small v' _ l₀).2 v cel K o.2.1).2]
    have hf : (lockPoly (set Row.small v' l₀)).eval (arg cel l₀ : Fp) = 0 :=
      (vanishes _ _ o.2.2 (by have := cel.2; simp only [arg]; split_ifs <;> omega)).2 (o.1.2 hl₀)
    have hd : K.2.1 + (total v cel K).second - algebraMap Fp F v' * K.1 = 0 := by
      simp only [Shares.second, total, h0]; ring
    rw [hf, hd]; exact gather_zero_element _
  have hks : (place (0 : Fin 1) ks at0, place (0 : Fin 1) ks at1) = ks := by simp [place, at0, at1]
  fin_cases l₀
  · simp only [Fin.zero_eta] at hz
    simp only [hz, zero_add, hks, if_true, PMF.pure_map, Proof.mean_pure]
    refine mean_one _ fun a => ?_
    simp
  · simp only [Fin.mk_one] at hz
    split_ifs with h1
    · simp only [PMF.pure_map, Proof.mean_pure]
      refine mean_one _ fun a => ?_
      simp
    · simp only [Proof.mean_pure, hz, zero_add, hks, if_true, PMF.pure_map]
      simp

theorem tight : Tight := fun v v' hv' => by
  obtain ⟨cel, ho⟩ := exists_cel v'
  refine ⟨cel, fun z => ⟨?_, ?_⟩⟩
  · rw [Pr_attempts]
    have h := real_lie v v' cel z ho
    have hw := win_le_one (par (real Row.small (0 : Fin 1))) (player v cel v' id z) (fun _ => (none, .start))
    have := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top hw) h
    refine le_trans (le_of_eq ?_) this
    rw [Cover.eps, Cover.fieldSize, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, one_div]
  · rw [Pr_attempts, ideal_lie v v' hv' cel _ z]; simp
end Moulin.Locks.Witness
