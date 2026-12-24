import SeedEngine.Proof.Game.Tape
/-! What rows and folded claims read of a view. -/
noncomputable section
namespace SeedEngine.Proof.Game.ChainLuck
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}

variable {P : G.Program} {v w : G.Seen} {c : G.Rg} {o : Option G.H} {W : G.World}

/-- The views agree through round `r`, but for the coins of the chain. -/
def Agree (r : ℕ) (v w : G.Seen) : Prop :=
  ∀ k ≤ r, (v.step k).e = (w.step k).e ∧ (v.step k).opened = (w.step k).opened ∧ (v.step k).z = (w.step k).z

theorem step_append (v a : G.Seen) {k : ℕ} (h : k ≤ v.length) : Seen.step (v ++ a) k = v.step k := by
  unfold Seen.step
  split_ifs with h0
  · rfl
  · rw [List.getElem?_append_left (by omega)]

theorem step_last (v : G.Seen) (a : G.Step) : Seen.step (v ++ [a]) (v.length + 1) = a := by
  simp [Seen.step]

theorem Agree.mono {r r' : ℕ} (h : Agree r v w) (l : r' ≤ r) : Agree r' v w := fun k hk => h k (hk.trans l)

theorem Agree.of_steps {r : ℕ} (h : ∀ k ≤ r, v.step k = w.step k) : Agree r v w := fun k hk => by
  rw [h k hk]; exact ⟨rfl, rfl, rfl⟩

/-- Two last steps that differ in their coins alone. -/
theorem agree_last (v : G.Seen) (m : G.Msg) (k k' : G.Coins) (e : G.Expansion) (z : G.H → ℕ → G.K.Λ) :
    Agree (v.length + 1) (v ++ [⟨m, k, e, z⟩]) (v ++ [⟨m, k', e, z⟩]) := fun n hn => by
  rcases hn.eq_or_lt with rfl | hn
  · rw [step_last, step_last]; exact ⟨rfl, rfl, rfl⟩
  · rw [step_append _ _ (by omega), step_append _ _ (by omega)]; exact ⟨rfl, rfl, rfl⟩

theorem reply_congr {r : ℕ} (h : Agree r v w) {x : G.Spot} (hx : P.when x ≤ r) : P.reply v x = P.reply w x := by
  unfold Program.reply
  rw [(h _ hx).1]

theorem replies_congr {r : ℕ} (h : Agree r v w) {p : G.Place} (hp : P.round p ≤ r) : P.replies v p = P.replies w p := by
  refine reply_congr h ?_
  simp only [Program.when]
  split <;> omega

theorem before_congr {r : ℕ} (h : Agree P.depth v w) (hr : r ≤ P.depth + 1) :
    P.before r (P.replies v) = P.before r (P.replies w) := by
  funext p
  unfold Program.before
  split_ifs with hp
  exacts [replies_congr h (by omega), rfl]

section Link
variable (hP : P.Shape X) (h : Agree P.depth v w) {j : G.H} (hj : j ∈ P.dealers)
include hP h hj

theorem lam_congr : P.lam v = P.lam w := by
  have := (hP.link ⟨j, hj⟩).2.1
  unfold Program.lam
  rw [(h _ (by omega)).2.1]

theorem chi_congr : P.chi v = P.chi w := by
  have := (hP.link ⟨j, hj⟩).2.1
  unfold Program.chi
  rw [(h _ (by omega)).2.1]

theorem eta_congr : P.eta j v = P.eta j w := by
  have := (hP.link ⟨j, hj⟩).2.1
  funext l
  cases l <;> simp only [Program.eta, Program.hatted, lam_congr hP h hj, chi_congr hP h hj,
    before_congr h (show P.tied + 1 ≤ _ by omega)]

theorem leafBit_congr : P.leafBit j o W v = P.leafBit j o W w := by
  have := (hP.link ⟨j, hj⟩).2.1
  funext l
  cases l with
  | num l i => simp only [Program.leafBit, before_congr h (show P.tied + 1 ≤ _ by omega)]
  | nu t i => simp only [Program.leafBit]; rw [reply_congr h (by simp only [Program.when]; split_ifs <;> omega)]
  | quot t i => simp only [Program.leafBit]; rw [reply_congr h (by simp only [Program.when]; split_ifs <;> omega)]

theorem partWire_congr : P.partWire j o W v = P.partWire j o W w := by
  have := (hP.link ⟨j, hj⟩).2.1
  funext i
  unfold Program.partWire
  split_ifs with hi
  · rw [reply_congr h (by simp only [Program.when]; split_ifs <;> omega)]
  · rfl

theorem goal_congr : P.goal j v = P.goal j w := by
  have := (hP.link ⟨j, hj⟩).2.1
  have e (t : G.Sums) : P.reply v (.note j t) = P.reply w (.note j t) :=
    reply_congr h (by simp only [Program.when]; split_ifs <;> omega)
  simp only [Program.goal, chi_congr hP h hj, e]

theorem stage_congr : P.stage j o W v = P.stage j o W w := by
  have := (hP.link ⟨j, hj⟩).2.1
  funext i
  unfold Program.stage
  rw [goal_congr hP h hj, partWire_congr hP h hj, (h _ this).2.2]
end Link

theorem linkRow_congr (hP : P.Shape X) (h : Agree P.depth v w) (l : G.Line) : P.linkRow o W v l = P.linkRow o W w l := by
  cases l with
  | place p => rfl
  | claim n => rfl
  | coin b =>
    simp only [Program.linkRow]
    split_ifs with hl
    · have := (hP.link hl).2.1
      rw [reply_congr h (by simp only [Program.when, if_pos hl]; split_ifs <;> omega)]
    · rfl
  | layer j i =>
    by_cases hj : j ∈ P.dealers
    · simp only [Program.linkRow, stage_congr hP h hj, partWire_congr hP h hj]
    · simp only [Program.linkRow, hj, false_and, if_false]
  | leaves j =>
    by_cases hj : j ∈ P.dealers
    · simp only [Program.linkRow, stage_congr hP h hj, eta_congr hP h hj, leafBit_congr hP h hj]
    · simp only [Program.linkRow, hj, if_false]

theorem row_congr (hP : P.Shape X) (h : Agree P.depth v w) (l : G.Line) : P.row c o W v l = P.row c o W w l := by
  cases l with
  | place p =>
    by_cases hl : P.Loose p
    · obtain ⟨S, φ, t, e⟩ := hl
      simp only [Program.row, e]
    · have := hP.round_depth hl
      simp only [Program.row, replies_congr h this, before_congr h (this.trans (Nat.le_succ _))]
  | claim n => simp only [Program.row, before_congr h le_rfl]
  | coin b => cases c <;> simp only [Program.row, linkRow_congr hP h]
  | layer j i => cases c <;> simp only [Program.row, linkRow_congr hP h]
  | leaves j => cases c <;> simp only [Program.row, linkRow_congr hP h]

theorem levelWire_congr {i : ℕ} (h : Agree (P.depth + i + 1) v w) : P.levelWire c o W v i = P.levelWire c o W w i := by
  funext m
  unfold Program.levelWire
  split_ifs with hi
  · rw [reply_congr h (by simp only [Program.when]; split_ifs <;> omega)]
  · rfl

theorem omega_congr (h : v.step P.depth = w.step P.depth) : P.omega c v = P.omega c w := by
  funext l
  unfold Program.omega
  rw [h]

theorem batch_congr (hP : P.Shape X) (h : ∀ k ≤ P.depth, v.step k = w.step k) : P.batch c o W v = P.batch c o W w := by
  have e : P.row c o W v = P.row c o W w := funext (row_congr hP (.of_steps h))
  have e' : P.entries c o W v = P.entries c o W w := by
    funext s
    unfold Program.entries
    rw [e, omega_congr (h _ le_rfl)]
  unfold Program.batch Program.products
  rw [e, e', omega_congr (h _ le_rfl)]

theorem folded_congr (hP : P.Shape X) {i : ℕ} (h : ∀ k ≤ P.depth + i, v.step k = w.step k) :
    P.folded c o W v i = P.folded c o W w i := by
  induction i with
  | zero => exact batch_congr hP h
  | succ i ih =>
    simp only [Program.folded]
    rw [ih fun k hk => h k (by omega), levelWire_congr (.of_steps h), h (P.depth + i + 1) le_rfl]

end SeedEngine.Proof.Game.ChainLuck
