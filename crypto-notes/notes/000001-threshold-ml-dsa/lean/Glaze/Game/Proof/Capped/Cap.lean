import Glaze.Game.Statement.Capped
import JointTest.Proof.NearTools
import Common.Tools.Calls
/-! # The cap on requests, for any program -/
noncomputable section
namespace Glaze.Game.Capped
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open scoped ENNReal
variable {Q W V α : Type} {R : Q → Type} {Z : ℝ} {plain heavy : W → PMF V} {K : ℕ}

theorem coin_true (hZ : 1 ≤ Z) : coin Z true = .ofReal (1 / Z) := by
  have h1 : (1 / Z).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one (one_pos.trans_le hZ)).2 hZ)
  rw [coin, PMF.bernoulli_apply]
  simp only [min_eq_left h1, cond_true]; rfl
theorem coin_false (hZ : 1 ≤ Z) : coin Z false = .ofReal (1 - 1 / Z) := by
  have h1 : (1 / Z).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one (one_pos.trans_le hZ)).2 hZ)
  rw [coin, PMF.bernoulli_apply]
  simp only [min_eq_left h1, cond_false]
  rw [ENNReal.coe_sub, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]; rfl
theorem rate_nonneg (hZ : 1 ≤ Z) : 0 ≤ 1 - 1 / Z := sub_nonneg.2 ((div_le_one (one_pos.trans_le hZ)).2 hZ)
theorem true_mem (hZ : 1 ≤ Z) : true ∈ (coin Z).support := by
  rw [PMF.mem_support_iff, coin_true hZ]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
theorem false_mem (hZ : 1 < Z) : false ∈ (coin Z).support := by
  rw [PMF.mem_support_iff, coin_false hZ.le]
  exact (ENNReal.ofReal_pos.2 (sub_pos.2 ((div_lt_one (one_pos.trans hZ)).2 hZ))).ne'
theorem statDist_coin {β : Type} (hZ : 1 ≤ Z) {f f' : Bool → PMF β} {a b : ℝ} (ha : statDist (f true) (f' true) ≤ a)
    (hb : statDist (f false) (f' false) ≤ b) : statDist ((coin Z).bind f) ((coin Z).bind f') ≤ a + (1 - 1 / Z) * b := by
  have a0 := (statDist_nonneg _ _).trans ha
  have b0 := (statDist_nonneg _ _).trans hb
  have r := rate_nonneg hZ
  refine (statDist_bind_le_mean ..).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  rw [mean, tsum_bool, coin_false hZ, add_comm, ENNReal.ofReal_add a0 (by positivity), ENNReal.ofReal_mul r]
  exact add_le_add ((mul_le_of_le_one_left' (PMF.coe_le_one _ _)).trans (ENNReal.ofReal_le_ofReal ha))
    (mul_le_mul_right (ENNReal.ofReal_le_ofReal hb) _)

variable (Z plain K) in
/-- The program under the cap, from the count `c` on. -/
def cappedFrom (c : ℕ) (p : Asks R W V α) : Asks R W V α := Prod.fst <$> p.serve (capping Z plain K) c
theorem from_request (c : ℕ) (w : W) (k : V → Asks R W V α) : cappedFrom Z plain K c (.ask (.inr w) k) = .draw (coin Z) fun b =>
    if b ∨ K ≤ c then .draw (plain w) fun v => cappedFrom Z plain K c (k v) else .ask (.inr w) fun v => cappedFrom Z plain K (c + 1) (k v) := by
  refine congrArg (Prog.draw _) (funext fun b => ?_)
  show Prog.bind (Prog.bind (if b ∨ K ≤ c then _ else _) _) _ = _
  split_ifs <;> rfl
variable (Z plain heavy) in
/-- The draw with no cap. -/
abbrev mixed (w : W) : PMF V := do if ← coin Z then plain w else heavy w

theorem within_from (hZ : 1 ≤ Z) (p : Asks R W V α) : ∀ m c j, c + j = K → Law.Calls Sum.isRight p m →
    Proof.Within (m.choose (j + 1) * (1 - 1 / Z) ^ (j + 1)) (drawn heavy (cappedFrom Z plain K c p)) (drawn (mixed Z plain heavy) p) := by
  have r := rate_nonneg hZ
  induction p with
  | ret a => exact fun _ _ _ _ _ => (Proof.Within.refl _).mono (by positivity)
  | draw l k ih => exact fun m c j e h σ g s => statDist_bind_right l fun b hb => ih b m c j e (h b hb) σ g s
  | ask x k ih =>
    intro m c j e h
    rcases x with x | w
    · exact Proof.Within.after (X := call x) (Proof.leaves_all _) fun r _ => ih r m c j e (h.2 r)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from h.1)
    intro σ g s
    rw [from_request]
    have split : lawWith g (drawn (mixed Z plain heavy) (.ask (.inr w) k)) s = (coin Z).bind fun b =>
        (if b then plain w else heavy w).bind fun v => lawWith g (drawn (mixed Z plain heavy) (k v)) s := PMF.bind_bind ..
    rw [split]
    refine (statDist_coin (a := m.choose (j + 1) * (1 - 1 / Z) ^ (j + 1)) (b := m.choose j * (1 - 1 / Z) ^ j) hZ ?_ ?_).trans_eq ?_
    · simp only [true_or, if_true]
      exact statDist_bind_right _ fun v _ => ih v m c j e (h.2 v) σ g s
    · cases j with
      | zero => simpa using statDist_le_one _ _
      | succ j =>
        have : ¬ (false = true ∨ K ≤ c) := by simp; omega
        simp only [if_neg this, if_neg Bool.false_ne_true]
        exact statDist_bind_right _ fun v _ => ih v m (c + 1) j (by omega) (h.2 v) σ g s
    · rw [Nat.choose_succ_succ']; push_cast; ring
theorem costs : Costs := fun _ _ _ _ _ _ _ _ K p m hZ h => within_from hZ p m 0 K (zero_add _) h

theorem calls_from (p : Asks R W V α) : ∀ c, (cappedFrom Z plain K c p).Calls Sum.isRight (K - c) := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun c b => ih b c
  | ask x k ih =>
    intro c
    rcases x with x | w
    · exact ⟨Nat.zero_le _, fun r => ih r c⟩
    rw [from_request]
    intro b
    dsimp only
    split_ifs with h
    · exact fun v => ih v c
    · exact ⟨show 1 ≤ K - c by omega, fun v => ih v (c + 1)⟩
theorem only_from {P : Q ⊕ W → Prop} {p : Asks R W V α} (h : Only P p) : ∀ c, Only P (cappedFrom Z plain K c p) := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw l k ih => exact fun c b hb => ih b (h b hb) c
  | ask x k ih =>
    intro c
    rcases x with x | w
    · exact ⟨h.1, fun r => ih r (h.2 r) c⟩
    rw [from_request]
    intro b _
    dsimp only
    split_ifs
    · exact fun v _ => ih v (h.2 v) c
    · exact ⟨h.1, fun v => ih v (h.2 v) _⟩
theorem same_from (hZ : 1 ≤ Z) {o : Q → Bool} (p : Asks R W V α) : ∀ c q, Law.Calls o (drawn (mixed Z plain heavy) p) q →
    Law.Calls o (drawn heavy (cappedFrom Z plain K c p)) q := by
  induction p with
  | ret a => exact fun _ _ _ => trivial
  | draw l k ih => exact fun c q h b hb => ih b c q (h b hb)
  | ask x k ih =>
    intro c q h
    rcases x with x | w
    · exact ⟨h.1, fun r => ih r c _ (h.2 r)⟩
    rw [from_request]
    intro b hb
    dsimp only
    split_ifs with e
    · exact fun v hv => ih v c q (h v ((PMF.mem_support_bind_iff ..).2 ⟨true, true_mem hZ, hv⟩))
    · refine fun v hv => ih v _ q (h v ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, ?_⟩))
      rwa [if_neg fun t => e (.inl t)]

end Glaze.Game.Capped
