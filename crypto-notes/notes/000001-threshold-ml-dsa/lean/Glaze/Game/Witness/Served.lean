import Common.Ladder.Proof.Law
import Glaze.Game.Statement.Closed
import JointTest.Witness.Idle
/-! # Glaze over ideal coins: what parties and coins serve, and what the caps admit

`Statement/Pinned` fixes the win, the steps that the model lets through and the counts. The honest runs play one pool and one approval. The claims here
hold in each state: a party takes further approvals and pools, the coins take each pool, serve corrupt members and keep the shares that the network names, and the public
output shows the estimate. The last claims fix the caps and rows of `Closed` and the size of its bound. -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Served
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function

/-- **A party takes each approval and each new pool**, whatever it approved or joined before. -/
def Takes : Prop := ∀ (Γ : Setting) k i run (l : Ledger Γ),
  (∀ r, r.share = holding k → control k i run (.inl (.sign r)) l = pure (.done, { l with approved := update l.approved run (some r.msg) })) ∧
  ∀ id S B, l.pools id = none → i ∈ S → Γ.Δ.listed S →
    ∃ f, control k i run (.inr (.join id S B)) l = op (.join id S B) >>= f ∧ Leaves (·.1 matches .done) (f true)
/-- **The coins serve each member once, corrupt or not, and keep the named shares.** -/
def Deals : Prop := ∀ (Γ : Setting) bad (z : Ideal Γ) id p, z.coins id = some p →
  (∀ i ∈ p.set, i ∉ p.taken → ∃ μ : PMF _, (scheme₃ Γ).ideal bad (some i) ⟨.take id p.set p.blocks, rfl⟩ z = sample μ ∧ ∀ y ∈ μ.support, y.1.isSome) ∧
  ∀ u ∈ p.deal.support, ∀ n < p.blocks * Γ.ρ.K, ∀ l ≠ p.last, u n l = p.named n l
/-- **The network makes each pool** under a new name, for `T` members and fewer than `2¹⁶` attempts, if the last member is honest. -/
def Makes : Prop := ∀ (Γ : Setting) (bad : Party Γ.ρ → Prop) (z : Ideal Γ) id S B last named, z.coins id = none → S.card = Γ.ρ.T → B * Γ.ρ.K < 2 ^ 16 → last ∈ S → ¬ bad last →
  (scheme₃ Γ).ideal bad none ⟨.make id S B last named, rfl⟩ z = sample (pure ((), { z with coins := update z.coins id (some { set := S, blocks := B, last, named }) }))
/-- **The public output holds the estimate that all parties hold.** -/
def Shows : Prop := ∀ Γ : Setting, Leaves (fun y => ∀ i, y.1.2 = (y.2.1 i).1.1.2.2.key.estimate ∅) (scheme₃ Γ).setup
/-- **The caps admit their numbers.** A claim at the counts holds on twelve rows, for the list of sets as given, at `2⁷²` attempts, `2⁶⁴` blocks,
`2¹⁷⁹` oracle calls and `2¹²⁸` other moves. -/
def Admits : Prop := (rows.map fun ρ => (ρ.T, ρ.N)) =
    [(5, 7), (6, 9), (7, 10), (8, 12), (9, 13), (11, 15), (13, 19), (14, 20), (8, 8), (12, 12), (16, 16), (20, 20)] ∧
  (∀ ρ L, (Row.written ρ L).Δ.listed = L) ∧
  ∀ claim, AtCounts claim → ∀ ρ ∈ rows, ∀ L, claim (ρ.written L) (.proved (2 ^ 72) (2 ^ 64) (2 ^ 179) (2 ^ 128))
/-- **The bound is small.** At `2¹²⁸` oracle calls, `2⁹⁶` other moves and `2⁶⁴` first steps of pools it is at most `2⁻⁶¹` plus 3.1 times the advantages. -/
def Small : Prop := ∀ x : ℝ, 0 ≤ x → (Numbers.proved (2 ^ 72) (2 ^ 64) (2 ^ 128) (2 ^ 96)).inPrint (2 ^ 64) x ≤ 1 / 2 ^ 61 + 3.1 * x
/-- **The advantages at the end are 0 for a forger whose response is always too long.** -/
def Idle : Prop := ∀ (Γ : Setting) (U : PieceSet Γ.ρ) B, JointTest.Witness.Long B → hardness U B = 0

theorem takes : Takes := fun Γ k i run l =>
  ⟨fun r h => by rw [control, if_pos h], fun id S B h₁ h₂ h₃ => by
    rw [control, if_pos ⟨h₁, h₂, h₃⟩]
    exact ⟨_, rfl, rfl⟩⟩
theorem deals : Deals := fun Γ bad z id p h => by
  refine ⟨fun i hi hn => ⟨_, rfl, fun y hy => ?_⟩, fun u hu n hn l hl => ?_⟩
  · simp only [ideal₂, h, hi, hn, not_false_eq_true, and_self, if_true] at hy
    obtain ⟨_, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [(PMF.mem_support_pure_iff ..).1 hy]; rfl
  · obtain ⟨_, -, hu⟩ := (PMF.mem_support_bind_iff ..).1 hu
    rw [(PMF.mem_support_pure_iff ..).1 hu]
    simp only [dif_pos hn, update_of_ne hl]
theorem makes : Makes := fun Γ bad z id S B last named h₁ h₂ h₃ h₄ h₅ =>
  congrArg sample (by rw [ideal₂, if_pos ⟨rfl, h₁, h₂, h₃, h₄, h₅⟩])
theorem shows : Shows := fun _ _ _ _ _ => by simp [dealt, Deal.heldBy]
theorem admits : Admits :=
  ⟨rfl, fun _ _ => rfl, fun _ h ρ hρ L => h ρ hρ L _ _ _ _ le_rfl le_rfl (by norm_num [Numbers.total, Numbers.proved])⟩
theorem small : Small := fun x hx => by
  have up (a : ℝ) (n : ℕ) (h : (n : ℝ) ≤ a) : (2 : ℝ) ^ n ≤ 2 ^ a := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one_le_two h
  have a := one_div_le_one_div_of_le (by positivity) (up 191.8 191 (by norm_num))
  have b := one_div_le_one_div_of_le (by positivity) (up 130.7 130 (by norm_num))
  have c : (2 : ℝ) ^ (0.47 : ℝ) ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (0.47 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
  have d (y : ℝ) (h : y ≤ x + 1 / 2 ^ 192) : (2 : ℝ) ^ (0.47 : ℝ) * 1.55 * max (2⁻¹ ^ 192) y ≤ 2 * 1.55 * (x + 1 / 2 ^ 192) :=
    mul_le_mul (by linarith) (max_le (by rw [inv_pow, ← one_div]; linarith) h) (le_max_of_le_left (by positivity)) (by norm_num)
  simp only [Numbers.inPrint, Numbers.total, Numbers.proved]
  refine (add_le_add_right (d _ ?_) _).trans ?_
  · rw [add_assoc]; gcongr; norm_num
  · rw [div_eq_mul_one_div _ ((2 : ℝ) ^ (191.8 : ℝ)), div_eq_mul_one_div _ ((2 : ℝ) ^ (130.7 : ℝ))]
    push_cast
    norm_num at a b ⊢
    linarith
theorem idle : Idle := fun Γ U B h => by
  obtain ⟨a, s⟩ := JointTest.Witness.idle _ B h
  unfold hardness
  split_ifs <;> dsimp only
  · rw [s, World.mlwe, lwe, Witness.Idle.pr_zero, Witness.Idle.pr_zero, sub_zero, add_zero] <;> exact fun _ _ _ => a ..
  · rw [s, gridMlwe, JointTest.decides, JointTest.Witness.never, JointTest.Witness.never, sub_zero, add_zero, mul_zero]
    · exact fun _ _ _ _ => a ..
    · exact fun _ _ _ => a ..
end Glaze.Game.Served
