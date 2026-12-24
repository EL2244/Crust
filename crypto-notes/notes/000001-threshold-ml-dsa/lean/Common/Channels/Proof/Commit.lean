import Common.Channels.Statement.Commit
import Common.Channels.Proof.Par
/-! # The proof for commitments

While a commitment is unopened, the real state is the ideal one with `G` set at a uniform point. -/
noncomputable section
namespace Common.Channels.Commit
open Classical Function
open scoped ENNReal
variable {Rnd Fp W : Type} [Fintype Rnd] [Inhabited Rnd] [Fintype Fp] [Inhabited Fp] [AddCommGroup W] [Fintype W]

def kernel : State Rnd Fp W → PMF (State Rnd Fp W)
  | (T, some (c, some x, none)) => (unif Rnd).map fun r => (update T r (some (c.1, c.2 - x)), some (c, some x, some r))
  | s => .pure s
theorem encard_update (T : Rnd → Option (Fp × W)) (r y) :
    {z | update T r (some y) z ≠ none}.encard ≤ {z | T z ≠ none}.encard + 1 :=
  (Set.encard_le_encard fun z hz => by
    by_cases e : z = r
    exacts [.inl e, .inr (by simpa [update_of_ne e] using hz)]).trans (Set.encard_insert_le {z | T z ≠ none} r)
theorem win_le (A : Prog (Call Rnd W) (fun _ => (Fp × W) × Rnd) Prop) {t : ℕ} (hA : A.Spent (fun _ => 1) t) :
    win (host true) A (fun _ => none, none) ≤ win (host false) A (fun _ => none, none) + 2 * t / Fintype.card Rnd := by
  let ε : ℝ≥0∞ := (Fintype.card Rnd : ℝ≥0∞)⁻¹
  have := kernel_le (host true) (host false) kernel (fun n s => s.2 = none → {z | s.1 z ≠ none}.encard + n ≤ t)
    (fun n s => n * ε + if s.2 = none then t * ε else 0) (fun _ => 1) (fun x s n hn hs => ?_) A hA
    (t := (fun _ => none, none)) (by simp)
  · simpa only [kernel, mean_pure, if_true, ← add_mul, ← two_mul, ε, ← div_eq_mul_inv, ← mul_div_assoc] using this
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have down (b : ℝ≥0∞) : ε + (n * ε + b) = (n + 1 : ℕ) * ε + b := by push_cast; ring
  have same {y : PMF (((Fp × W) × Rnd) × State Rnd Fp W)} (h1 : kernel s = .pure s) (h2 : host true x s = y)
      (h3 : ∀ r ∈ y.support, kernel r.2 = .pure r.2) (F : _ → ℝ≥0∞) :
      mean (kernel s) (fun a => mean (host true x a) F) ≤ mean y (fun r => mean (kernel r.2) fun a => F (r.1, a)) + ε := by
    rw [h1, mean_pure, h2]
    exact (mean_congr _ fun r m => by rw [h3 r m, mean_pure]).le.trans le_self_add
  simp only [Nat.add_sub_cancel]
  obtain ⟨T, o⟩ := s
  cases x with
  | G r =>
    refine ⟨ε, fun F hF => ?_, fun y hy => ?_⟩
    swap
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine ⟨fun e => le_trans ?_ (hs e), (down _).le⟩
      push_cast; rw [add_comm (n : ℕ∞), ← add_assoc]; exact add_le_add_left (encard_update ..) _
    rcases o with _ | ⟨c, _ | x, _ | r₀⟩
    case some.some.none =>
      simp only [kernel, host, mean_map]
      rw [mean_comm (hash T r)]
      refine (mean_le_add_bad _ (B := (· = r)) (fun _ => mean_le_one _ fun _ => hF _) fun r' _ ne => ?_).trans
        (add_le_add_right ((mean_ind_eq _ _).trans (unif_apply _)).le _)
      rw [hash, update_of_ne (Ne.symm ne)]
      exact (mean_congr _ fun y _ => by rw [update_comm ne]).le
    all_goals exact same rfl rfl (fun y hy => by obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy; rfl) F
  | commit x =>
    rcases o with _ | ⟨c, x', r'⟩
    swap
    · refine ⟨ε, fun F hF => ?_, fun y hy => ?_⟩
      · rcases x' with _ | x' <;> rcases r' with _ | r' <;> simp only [kernel, host, mean_map, mean_pure] <;> exact le_self_add
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨nofun, (down _).le⟩
    refine ⟨t * ε, fun F hF => ?_, fun y hy => ?_⟩
    swap
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      refine ⟨nofun, ?_⟩
      simp only [reduceCtorEq, if_false, if_true, add_zero]
      rw [add_comm]; gcongr; exact Nat.le_succ n
    cases x with
    | none => simp only [kernel, host, mean_map, mean_pure]; exact le_self_add
    | some x =>
      simp only [kernel, host, mean_map, mean_pure, mean_bind]
      rw [mean_comm (unif (Fp × W))]
      refine (mean_le_add_bad _ (B := (T · ≠ none)) (fun _ => mean_le_one _ fun _ => hF _) fun r _ e => ?_).trans
        (add_le_add_right ((mean_unif_set {z | T z ≠ none} t (le_self_add.trans (hs rfl))).trans (div_eq_mul_inv ..).le) _)
      rw [hash, not_not.1 e, Option.elim]
      refine le_of_eq (.trans ?_ (mean_unif_equiv ((Equiv.refl Fp).prodCongr (Equiv.addRight x)) _))
      exact mean_congr _ fun y _ => by simp [Prod.map]
  | reveal x =>
    refine ⟨ε, fun F hF => ?_, fun y hy => ?_⟩
    · rcases o with _ | ⟨c, _ | x', _ | r'⟩ <;> simp only [kernel, host, mean_map, mean_pure, Option.getD] <;> exact le_self_add
    · rcases o with _ | ⟨c, x', _ | r'⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨fun e => le_trans (by gcongr; exact Nat.le_succ n) (hs e), (down _).le⟩
      · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact ⟨nofun, (down _).le⟩
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
        exact ⟨nofun, (down _).le⟩
theorem claim : Claim := fun Rnd Fp W _ _ _ _ _ _ A t hA => by
  have := win_le A (Prog.Spent.of_calls hA)
  rw [← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  exact this
end Common.Channels.Commit
