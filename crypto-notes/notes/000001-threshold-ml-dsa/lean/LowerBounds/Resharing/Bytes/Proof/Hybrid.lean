import LowerBounds.Resharing.Bytes.Statement
import Common.Ladder.Proof.Stock
/-! # From the true signers to the simulator, for many keys -/
noncomputable section
namespace LowerBounds.Resharing.Bytes
open Classical Common Common.Ladder Common.Ladder.Sim
open scoped ENNReal
variable {Z α : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {f L : ℕ}

/-- The value of `φ` after a played run. -/
def val (L : ℕ) (k : Shown f) (φ : α → Written → Tab ν → ℝ≥0∞) (p : Prog (Ask Z f) (Reply V f) α) (T : Written)
    (G : Tab ν) : ℝ≥0∞ := run ν (p.serve (player ν L k) T) G fun r G' => φ r.1 r.2 G'
variable {k : Shown f} {φ : α → Written → Tab ν → ℝ≥0∞}

theorem val_ret (a : α) : val L k φ (.ret a) = φ a := by
  funext T G
  exact run_pure (ν := ν) (G := G) (φ := fun (r : α × Written) G' => φ r.1 r.2 G') (a, T)
theorem val_draw {β : Type} (p : PMF β) (g : β → Prog (Ask Z f) (Reply V f) α) :
    val L k φ (.draw p g) = fun T G => mean p fun b => val L k φ (g b) T G :=
  funext fun _ => funext fun G => mean_lawWith_sample_seq _ _ p _ G
theorem val_ask (x : Ask Z f) (g) (T G) : val L k φ (.ask x g) T G =
    run ν (player ν L k x T) G fun r G' => val L k φ (g r.1) r.2 G' := run_bind _ _
theorem val_hash (y : Bytes) (g) : val L k φ (.ask (.inl (.inl y)) g) = fun T G =>
    run ν (overlay ν T y) G fun o G' => val L k φ (g o) T G' := by
  funext T G; rw [val_ask]; exact run_map _ _
theorem val_side (z : Z) (g) : val L k φ (.ask (.inl (.inr z)) g) = fun T G =>
    run ν (callSide ν z) G fun v G' => val L k φ (g v) T G' := by
  funext T G; rw [val_ask]; exact run_map _ _
theorem val_sign (i : Fin f) (m : Bytes) (g) : val L k φ (.ask (.inr (i, m)) g) = fun T G =>
    run ν (digest (overlay ν T) (.of (k i).1 (k i).2) m) G fun mu G' =>
      sim (k i).1.2 (k i).2 mu L (fun σ => val L k φ (g σ)) T G' := by
  funext T G; rw [val_ask]; exact run_bind _ _

theorem smooth_val {m qh qs : ℕ} (h : ∀ a, Smooth m (φ a)) {p : Prog (Ask Z f) (Reply V f) α}
    (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs) :
    Smooth (m + qh + (L + 2) * qs) (val L k φ p) := by
  induction p generalizing qh qs with
  | ret a => rw [val_ret]; exact (h a).mono (by omega)
  | draw p g ih => rw [val_draw]; exact Smooth.avg p fun b => ih b (h1 b) (h2 b)
  | ask x g ih =>
    obtain (y | z) | ⟨i, msg⟩ := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      rw [val_hash]
      exact (Smooth.read (fun o => ih o (qh := qh) (qs := qs) (h1.2 o) (h2.2 o)) y).mono (by omega)
    · rw [val_side]; exact Smooth.readSide fun v => ih v (qh := qh) (qs := qs) (h1.2 v) (h2.2 v)
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      rw [val_sign]
      exact (Smooth.digest (fun mu => smooth_sim fun σ => ih σ (qh := qh) (qs := qs) (h1.2 σ) (h2.2 σ)) _ _).mono
        (by rw [Nat.mul_succ]; omega)

/-- The true signers beside the simulator, from any table of the oracles. -/
theorem hybrid {k : OwnKeys f} (hA : ∀ i, Regularity.fine (k i).1.2 ≤ 1)
    (hs : ∀ i, size (k i).2.1 ≤ 4 ∧ size (k i).2.2 ≤ 4) {m qh qs N h : ℕ} (hφ : ∀ b, Smooth m (φ b))
    {p : Prog (Ask Z f) (Reply V f) α} (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs)
    {G : Tab ν} (hG : Small h G) (hN : h + qh + (2 * L + 2) * qs + m ≤ N) :
    run ν (p.via (signer ν L k)) G (fun r G' => φ r [] G') ≤
      val L (shown k) φ p [] G + qs * (L * (2 * N * tiny)) := by
  induction p generalizing qh qs h G with
  | ret b => rw [val_ret]; exact (run_pure b).le.trans le_self_add
  | draw p g ih =>
    rw [val_draw]
    refine (mean_lawWith_sample_seq _ _ p _ G).le.trans ((mean_mono _ fun b _ => ih b (h1 b) (h2 b) hG hN).trans ?_)
    exact (mean_add_const _ _ _).le
  | ask x g ih =>
    refine (run_bind _ _).le.trans ?_
    obtain (y | z) | ⟨i, msg⟩ := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      rw [val_hash]
      refine le_trans ?_ (run_add_const _ _).le
      exact run_mono ((World.romWith ν).hash y) fun r hr =>
        ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) (hG.run (calls_hash y) hr) (by omega)
    · rw [val_side]
      refine le_trans ?_ (run_add_const _ _).le
      exact run_mono (callSide ν z) fun r hr => ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1)
        (hG.run (p := callSide ν z) (n := 0) ⟨le_rfl, fun _ => trivial⟩ hr) hN
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      rw [val_sign]
      rw [Nat.mul_succ] at hN
      have hsm σ := smooth_val (L := L) (k := shown k) hφ (qh := qh) (qs := qs) (h1.2 σ) (h2.2 σ)
      refine (run_mono (φ' := fun σ G' => val L (shown k) φ (g σ) [] G' + qs * (L * (2 * N * tiny)))
        (Stock.sign (World.romWith ν).hash 55 L (k i).1 (k i).2 msg) fun r hr =>
        ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1)
        (hG.run (Prog.Calls.sign calls_hash 55 L (k i).1 (k i).2 msg) hr) (by omega)).trans ((run_add_const _ _).le.trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, add_comm (qs * _ : ℝ≥0∞), ← add_assoc]
      refine add_le_add_left (le_trans ?_ (run_add_const _ _).le) _
      refine (run_bind _ _).le.trans (run_mono _ fun r hr => ?_)
      exact attempts_le (hA i) (hs i) (digest_length hr) hsm (hG.run (calls_digest _ _ calls_hash) hr) (by omega)
        (by have : (L + 2) * qs ≤ (2 * L + 2) * qs := Nat.mul_le_mul_right _ (by omega); omega)

theorem calls_signer {qh qs : ℕ} {k : OwnKeys f} {p : Prog (Ask Z f) (Reply V f) α}
    (h1 : p.Calls (· matches .inl (.inl _)) qh) (h2 : p.Calls Sum.isRight qs) :
    (p.via (signer ν L k)).Calls Sum.isLeft (qh + (2 * L + 2) * qs) := by
  induction p generalizing qh qs with
  | ret a => trivial
  | draw p g ih => exact fun b => ih b (h1 b) (h2 b)
  | ask x g ih =>
    obtain (y | z) | ⟨i, m⟩ := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      exact calls_mono (calls_bind (calls_hash y) fun r => ih r (qh := qh) (qs := qs) (h1.2 r) (h2.2 r)) (by omega)
    · exact ⟨Nat.zero_le _, fun v => ih v (qh := qh) (qs := qs) (h1.2 v) (h2.2 v)⟩
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      exact calls_mono (calls_bind (Prog.Calls.sign calls_hash 55 L (k i).1 (k i).2 m)
        fun r => ih r (qh := qh) (qs := qs) (h1.2 r) (h2.2 r)) (by rw [mul_add (2 * L + 2) qs]; omega)

theorem calls_player {qh qs : ℕ} {p : Prog (Ask Z f) (Reply V f) α} (h1 : p.Calls (· matches .inl (.inl _)) qh)
    (h2 : p.Calls Sum.isRight qs) (T : Written) : (p.serve (player ν L k) T).Calls Sum.isLeft (qh + (L + 2) * qs) := by
  induction p generalizing qh qs T with
  | ret a => trivial
  | draw p g ih => exact fun b => ih b (h1 b) (h2 b) T
  | ask x g ih =>
    obtain (y | z) | ⟨i, m⟩ := x
    · obtain ⟨qh, rfl⟩ : ∃ j, qh = j + 1 := ⟨qh - 1, by have : 1 ≤ qh := h1.1; omega⟩
      exact calls_mono (calls_bind (Prog.Calls.map (calls_overlay T y)) fun r =>
        ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) r.2) (by omega)
    · exact ⟨Nat.zero_le _, fun v => ih v (qh := qh) (qs := qs) (h1.2 v) (h2.2 v) T⟩
    · obtain ⟨qs, rfl⟩ : ∃ j, qs = j + 1 := ⟨qs - 1, by have : 1 ≤ qs := h2.1; omega⟩
      exact calls_mono (calls_bind (calls_bind (calls_digest _ _ (calls_overlay T)) fun mu => calls_simAttempts _ _ mu T L)
        fun r => ih r.1 (qh := qh) (qs := qs) (h1.2 r.1) (h2.2 r.1) r.2) (by rw [mul_add (L + 2)]; omega)

end LowerBounds.Resharing.Bytes
