import Gyre.Circuit.Proof.ReduceSym
/-! # Under a blind weight, the hidden values may be drawn at the message -/
noncomputable section
namespace Gyre.Circuit.Reduce
open Common Classical
open scoped ENNReal
variable {σ α ρ D : Type} {len : ℕ} {G : Runs len ρ} {sign : ρ → Bytes → σ → PMF (List (List Fq) × σ)}

/-- The map F on the tape of a prepared attempt at place j and on the draw. -/
def move (G : Runs len ρ) (j : ℕ) (F : Tp len × D → Tp len × D) (y : St len σ × D) : St len σ × D :=
  match y.1.1[j]? with
  | some (.before τ n) =>
    if (ready G τ n).isSome then ((y.1.1.set j (.before (F (τ, y.2)).1 n), y.1.2), (F (τ, y.2)).2) else y
  | _ => y
theorem move_cases (j : ℕ) (y : St len σ × D) :
    (∃ τ n r, y.1.1[j]? = some (.before τ n) ∧ ready G τ n = some r ∧ ∀ F : Tp len × D → Tp len × D,
      move G j F y = ((y.1.1.set j (.before (F (τ, y.2)).1 n), y.1.2), (F (τ, y.2)).2)) ∨
    (readyAt G y.1.1 j = none ∧ ∀ F : Tp len × D → Tp len × D, move G j F y = y) := by
  unfold move readyAt
  rcases y.1.1[j]? with _ | ⟨τ, n⟩ | _ | _
  · exact .inr ⟨rfl, fun _ => rfl⟩
  · cases h : ready G τ n with
    | none => exact .inr ⟨h, fun _ => by simp [h]⟩
    | some r => exact .inl ⟨τ, n, r, rfl, h, fun _ => by simp [h]⟩
  · exact .inr ⟨rfl, fun _ => rfl⟩
  · exact .inr ⟨rfl, fun _ => rfl⟩
theorem get_set {as : List (Attempt len)} {j : ℕ} {a : Attempt len} (h : as[j]? = some a) (b : Attempt len) : (as.set j b)[j]? = some b := by
  rw [List.getElem?_set, if_pos rfl, if_pos (List.getElem?_eq_some_iff.1 h).1]
theorem set_same {as : List (Attempt len)} {j : ℕ} {a : Attempt len} (h : as[j]? = some a) : as.set j a = as := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.set_getElem_self h1
theorem move_move {j : ℕ} {F F' : Tp len × D → Tp len × D} (hF : ∀ y, Alike G (F y).1 y.1) (h : ∀ y, F' (F y) = y)
    (y : St len σ × D) : move G j F' (move G j F y) = y := by
  rcases move_cases (G := G) j y with ⟨τ, n, r, h1, h2, h3⟩ | ⟨-, h3⟩
  · have h4 : (ready G (F (τ, y.2)).1 n).isSome := by rw [ready_alike (hF _), h2]; rfl
    rw [h3]
    unfold move
    simp only [get_set h1, if_pos h4, Prod.mk.eta, h, List.set_set, set_same h1]
  · rw [h3, h3]
theorem Blind.move {w : St len σ → ℝ≥0∞} (hw : Blind G w) (j : ℕ) {F : Tp len × D → Tp len × D}
    (hF : ∀ y, Alike G (F y).1 y.1) (y : St len σ × D) : w (move G j F y).1 = w y.1 := by
  rcases move_cases (G := G) j y with ⟨τ, n, r, h1, -, h3⟩ | ⟨-, h3⟩
  · have h := hF (τ, y.2)
    rw [h3, ← hw j (Equiv.swap τ (F (τ, y.2)).1) (fun t => ?_) y.1]
    · congr 1
      refine Prod.ext ?_ rfl
      show _ = y.1.1.modify j _
      conv_rhs => rw [← set_same h1, modify_set, modify_set_self, if_pos rfl, turn, Equiv.swap_apply_left]
    · rw [Equiv.swap_apply_def]
      split_ifs with e e'
      · exact e ▸ h
      · exact e' ▸ ⟨h.1.symm, h.2.symm⟩
      · exact ⟨rfl, rfl⟩
  · rw [h3]

variable [Fintype D] [Nonempty D] (Φ : Tp len × D ≃ Tp len × D) {rd : D → ρ → ρ}
  (hΦ : ∀ τ δ, G (Φ (τ, δ)).1 = ((G τ).1, (G τ).2.map (rd δ)))
/-- The signer that first redraws the hidden values. -/
def late (rd : D → ρ → ρ) (sign : ρ → Bytes → σ → PMF (List (List Fq) × σ)) (r : ρ) (m : Bytes)
    (t : σ) : PMF (List (List Fq) × σ) := (unif D).bind fun δ => sign (rd δ r) m t
include hΦ
omit [Fintype D] [Nonempty D] in
theorem alike_of (y : Tp len × D) : Alike G (Φ y).1 y.1 := by
  obtain ⟨τ, δ⟩ := y
  unfold Alike
  rw [hΦ]
  exact ⟨rfl, Option.isSome_map⟩
theorem step_late (j : ℕ) (m : Bytes) (s : St len σ) :
    step G (late rd sign) (.message j m) s = (unif D).bind fun δ => step G sign (.message j m) (move G j Φ (s, δ)).1 := by
  by_cases h : (readyAt G s.1 j).isSome
  · refine Eq.trans (b := (unif D).bind fun δ => (readyAt G s.1 j).elim (.pure ([], s)) fun r =>
      (sign (rd δ r) m s.2).map fun x => ([], s.1.set j (.after x.1), x.2)) ?_ (congrArg _ (funext fun δ => ?_))
    · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
      simp only [step, hr, Option.elim, late, PMF.map_bind]
    · rcases move_cases (G := G) j (s, δ) with ⟨τ, n, r, h1, h2, h3⟩ | ⟨h2, -⟩
      · have e : readyAt G s.1 j = some r := by unfold readyAt; rw [show s.1[j]? = _ from h1]; exact h2
        have e' : readyAt G (s.1.set j (.before (Φ (τ, δ)).1 n)) j = some (rd δ r) := by
          unfold readyAt
          rw [get_set h1]
          unfold ready at h2 ⊢
          simp only [hΦ]
          split_ifs at h2 ⊢
          rw [h2]; rfl
        simp only [h3, step, e, e', Option.elim, List.set_set]
      · rw [show readyAt G s.1 j = none from h2] at h; cases h
  · have h1 : readyAt G s.1 j = none := by simpa using h
    have h2 (δ : D) : move G j Φ (s, δ) = (s, δ) := by
      rcases move_cases (G := G) j (s, δ) with ⟨τ, n, r, h1', h2, -⟩ | ⟨-, h3⟩
      · unfold readyAt at h1; rw [show s.1[j]? = _ from h1'] at h1; rw [show ready G τ n = none from h1] at h2; cases h2
      · exact h3 _
    simp only [h2, step, h1, Option.elim, PMF.bind_const]
theorem mix_step {w : St len σ → ℝ≥0∞} (hw : Blind G w) (x : Call) (z : List Fq × St len σ) :
    ∑' s, w s * step G (late rd sign) x s z = ∑' s, w s * step G sign x s z := by
  cases x with
  | start => rfl
  | step => rfl
  | disclose => rfl
  | message j m =>
    have h' (y) : Alike G (Φ.symm y).1 y.1 := by
      have := alike_of Φ hΦ (Φ.symm y); rw [Φ.apply_symm_apply] at this; exact ⟨this.1.symm, this.2.symm⟩
    let e : St len σ × D ≃ St len σ × D := ⟨move G j Φ, move G j Φ.symm, move_move (alike_of Φ hΦ) Φ.symm_apply_apply,
      move_move h' Φ.apply_symm_apply⟩
    let c : ℝ≥0∞ := (Fintype.card D : ℝ≥0∞)⁻¹
    let f (y : St len σ × D) := c * (w y.1 * step G sign (.message j m) y.1 z)
    calc ∑' s, w s * step G (late rd sign) (.message j m) s z = ∑' y : St len σ × D, f (e y) := by
          rw [ENNReal.tsum_prod' (f := fun y : St len σ × D => f (e y))]
          show ∑' s, w s * step G (late rd sign) (.message j m) s z = ∑' s, ∑' δ, f (e (s, δ))
          refine tsum_congr fun s => ?_
          rw [step_late Φ hΦ, PMF.bind_apply, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun δ => ?_
          show w s * (unif D δ * step G sign (.message j m) (move G j Φ (s, δ)).1 z) = c * (w (move G j Φ (s, δ)).1 * step G sign (.message j m) (move G j Φ (s, δ)).1 z)
          rw [hw.move j (alike_of Φ hΦ), PMF.uniformOfFintype_apply, mul_left_comm]
      _ = ∑' y, f y := e.tsum_eq f
      _ = _ := by
          rw [ENNReal.tsum_prod']
          refine tsum_congr fun s => ?_
          show ∑' _ : D, c * (w s * step G sign (.message j m) s z) = _
          rw [ENNReal.tsum_mul_right, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
/-- The two runs have one mean under each blind weight. -/
theorem mix_run (p : Prog Call (fun _ => List Fq) α) (φ : α × St len σ → ℝ≥0∞) {w : St len σ → ℝ≥0∞} (hw : Blind G w) :
    ∑' s, w s * avg (lawWith (step G (late rd sign)) p s) φ = ∑' s, w s * avg (lawWith (step G sign) p s) φ := by
  induction p generalizing w with
  | ret a => rfl
  | draw κ k ih =>
    simp only [lawWith, avg_bind, ← ENNReal.tsum_mul_left, mul_left_comm (w _)]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun s b => κ b * (w s * avg (lawWith (step G sign) (k b) s) φ))]
    refine tsum_congr fun b => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ih b hw]
  | ask x k ih =>
    have key (h h' : Call → St len σ → PMF (List Fq × St len σ)) : ∑' s, w s * avg ((h x s).bind fun r => lawWith h' (k r.1) r.2) φ =
        ∑' o, ∑' s', (∑' s, w s * h x s (o, s')) * avg (lawWith h' (k o) s') φ := by
      simp only [avg_bind, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
      rw [ENNReal.tsum_comm, ENNReal.tsum_prod']
    simp only [lawWith]
    rw [key, key]
    refine tsum_congr fun o => ?_
    simp only [mix_step Φ hΦ hw]
    exact ih o (hw.step x o)
/-- From the empty state the two runs have one distribution. -/
theorem late_run (p : Prog Call (fun _ => List Fq) α) (φ : α × St len σ → ℝ≥0∞) (t : σ) :
    avg (lawWith (step G (late rd sign)) p ([], t)) φ = avg (lawWith (step G sign) p ([], t)) φ := by
  have hw : Blind G fun s : St len σ => if s = ([], t) then 1 else 0 := fun j π _ s => by
    have e : act j π (([], t) : St len σ) = ([], t) := by simp [act]
    have : act j π s = ([], t) ↔ s = ([], t) := by
      conv_lhs => rw [← e]
      exact (actEquiv j π).injective.eq_iff
    simp only [this]
  have h := mix_run (sign := sign) Φ hΦ p φ hw
  rw [tsum_eq_single ([], t) fun s hs => by simp [hs], tsum_eq_single ([], t) fun s hs => by simp [hs]] at h
  simpa using h
end Gyre.Circuit.Reduce
