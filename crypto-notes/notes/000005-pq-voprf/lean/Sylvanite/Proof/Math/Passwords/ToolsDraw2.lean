import Sylvanite.Proof.Math.Passwords.ToolsFlat
import Sylvanite.Proof.Math.Oracle.Hidden
import Sylvanite.Proof.Math.Quantum.Defs
/-! Tests that two passwords rarely pass together are passed with little more than the mass of the likeliest passwords. -/
open ENNReal
namespace Sylvanite.Pw
open Final Privacy Quantum

/-- Two independent draws. -/
noncomputable def two (D : Option (PMF Bytes)) : PMF (Bytes × Bytes) :=
  D.elim (PMF.pure ([], [])) fun D => D.bind fun w => D.map (w, ·)

/-- Two different passwords pass one of the tests. -/
def Twins (ts : List (Bytes → Prop)) (x : Bytes × Bytes) : Prop := x.1 ≠ x.2 ∧ ∃ t ∈ ts, t x.1 ∧ t x.2

variable {δ : ℝ≥0∞} (h0 : δ ≠ 0) (h1 : δ ≠ ⊤)

theorem amgm (a b : ℝ≥0∞) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases eq_or_ne a ⊤ with rfl | ha; · simp
  rcases eq_or_ne b ⊤ with rfl | hb; · simp
  lift a to NNReal using ha
  lift b to NNReal using hb
  norm_cast
  rw [← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]

include h0 h1 in
theorem one_test (D : PMF Bytes) (t : Bytes → Prop) : ∃ s : Finset Bytes, s.card ≤ 1 ∧
    Pr D (fun w => t w ∧ w ∉ s) ≤ δ + (4 * δ)⁻¹ * Pr (two (some D)) (Twins [t]) := by
  classical
  set Q := Pr (two (some D)) (Twins [t]) with hQ
  set c := δ + (4 * δ)⁻¹ * Q with hc
  by_contra! n
  have a0 : c < Pr D t := by simpa using n ∅ (by simp)
  have a1 (r) : c < Pr D (fun w => t w ∧ w ≠ r) := by simpa using n {r} (by simp)
  have c0 : c ≠ 0 := by simp [hc, h0]
  have c1 : c ≠ ⊤ := (a0.trans_le (Pr_le_one ..)).ne_top
  have q1 : Pr D t * c ≤ Q := by
    rw [hQ, two, Option.elim, pr_bind_ex, pr_eq_ex, ← ex_mul_const]
    refine ex_mono _ fun w _ => ?_
    split_ifs with hw
    · rw [one_mul, Pr_map]
      exact (a1 w).le.trans (Pr_mono _ fun u _ e => ⟨e.2.symm, t, by simp, hw, e.1⟩)
    · simp
  have q2 : Q ≤ c * c := by
    refine le_trans (le_of_eq ?_) (amgm ..)
    rw [← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel (by simp [h0]) (by finiteness), one_mul]
  exact absurd (q1.trans q2) (not_le.2 (ENNReal.mul_lt_mul_left c0 c1 a0))

theorem pr_add_le {α} (μ : PMF α) {E F G : α → Prop} (d : ∀ a, E a → ¬ F a) (e : ∀ a, E a → G a) (f : ∀ a, F a → G a) :
    Pr μ E + Pr μ F ≤ Pr μ G := by
  classical
  simp only [pr_eq_ex, ← ex_add]
  refine ex_mono _ fun a _ => ?_
  by_cases x : E a
  · simp [x, d a x, e a x]
  · by_cases y : F a <;> simp [x, y, f a]

include h0 h1 in
theorem many_tests (D : PMF Bytes) (k : ℕ) : ∀ ts : List (Bytes → Prop), ts.length = k → ∃ s : Finset Bytes, s.card ≤ k ∧
    Pr D (fun w => (∃ t ∈ ts, t w) ∧ w ∉ s) ≤ k * δ + (4 * δ)⁻¹ * Pr (two (some D)) (Twins ts) := by
  classical
  induction k with
  | zero => intro ts h; cases List.length_eq_zero_iff.1 h; exact ⟨∅, le_rfl, by simp [Pr_false]⟩
  | succ k ih =>
    rintro (_ | ⟨t, ts⟩) h; · cases h
    obtain ⟨s, c, e⟩ := one_test h0 h1 D t
    obtain ⟨s', c', e'⟩ := ih (ts.map fun u w => u w ∧ ¬ t w) (by simpa using h)
    refine ⟨s ∪ s', (Finset.card_union_le ..).trans (by omega), ?_⟩
    refine (Pr_mono _ fun w _ z => ?_).trans ((Pr_or _ _ _).trans ((add_le_add e e').trans ?_))
    · obtain ⟨⟨u, hu, x⟩, y⟩ := z
      rw [Finset.mem_union, not_or] at y
      by_cases a : t w
      · exact .inl ⟨a, y.1⟩
      · exact .inr ⟨⟨_, List.mem_map_of_mem ((List.mem_cons.1 hu).resolve_left fun b => a (b ▸ x)), x, a⟩, y.2⟩
    · rw [add_add_add_comm, ← mul_add]
      refine add_le_add (le_of_eq (by push_cast; ring)) (mul_le_mul_right (pr_add_le _ ?_ ?_ ?_) _)
      · rintro a ⟨-, u, hu, x, -⟩ ⟨-, _, hv, y, -⟩
        obtain ⟨v, -, rfl⟩ := List.mem_map.1 hv
        cases List.mem_singleton.1 hu; exact y.2 x
      · rintro a ⟨n, u, hu, x⟩
        cases List.mem_singleton.1 hu; exact ⟨n, _, List.mem_cons_self, x⟩
      · rintro a ⟨n, _, hv, x, y⟩
        obtain ⟨v, hu, rfl⟩ := List.mem_map.1 hv
        exact ⟨n, v, List.mem_cons_of_mem _ hu, x.1, y.1⟩

include h0 h1 in
/-- At most `g` tests, under a law that gives any `g` passwords at most `p`. -/
theorem tests_le {D : PMF Bytes} {g : ℕ} {p : ℝ≥0∞} (hD : ∀ s : Finset Bytes, s.card ≤ g → Pr D (· ∈ s) ≤ p)
    {ts : List (Bytes → Prop)} (hl : ts.length ≤ g) :
    Pr D (fun w => ∃ t ∈ ts, t w) ≤ (4 * δ)⁻¹ * Pr (two (some D)) (Twins ts) + (p + g * δ) := by
  obtain ⟨s, c, e⟩ := many_tests h0 h1 D _ ts rfl
  refine (Pr_mono _ (F := fun w => w ∈ s ∨ ((∃ t ∈ ts, t w) ∧ w ∉ s)) fun w _ z => by tauto).trans
    ((Pr_or _ _ _).trans ((add_le_add (hD s (c.trans hl)) e).trans ?_))
  rw [← add_assoc, add_comm]
  gcongr

/-- The best choice of `δ`. -/
theorem le_rt {x p c C : ℝ≥0∞} {g : ℕ} (hc : c ≤ 1) (hC : c ≤ C)
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → δ ≠ ⊤ → x ≤ (4 * δ)⁻¹ * c + (p + g * δ)) : x ≤ p + rt (g * C) := by
  have ct : c ≠ ⊤ := (hc.trans_lt one_lt_top).ne
  refine le_trans ?_ (add_le_add le_rfl (ENNReal.rpow_le_rpow (mul_le_mul_right hC _) (by norm_num)))
  rcases eq_or_ne g 0 with rfl | g0
  · refine le_add_right (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
    have e0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using e.ne'
    refine (h (ε : ℝ≥0∞)⁻¹ (by simp) (by simpa using e0)).trans ?_
    rw [Nat.cast_zero, zero_mul, add_zero, add_comm, ENNReal.mul_inv (by simp) (by simp), inv_inv]
    gcongr
    calc 4⁻¹ * (ε : ℝ≥0∞) * c ≤ 1 * ε * 1 := by gcongr; simp
      _ = ε := by simp
  have g1 : (g : ℝ≥0∞) ≠ 0 := by simpa using g0
  rcases eq_or_ne c 0 with rfl | c0
  · refine le_add_right (ENNReal.le_of_forall_pos_le_add fun ε e _ => ?_)
    have e0 : (ε : ℝ≥0∞) ≠ 0 := by simpa using e.ne'
    refine (h (ε / g) (by simp [e0]) (by finiteness)).trans ?_
    rw [mul_zero, zero_add, ENNReal.mul_div_cancel g1 (by simp)]
  set r := ((g : ℝ≥0∞) * c) ^ (1 / 2 : ℝ) with hr
  have rr : r * r = g * c := by rw [hr, ← ENNReal.rpow_add _ _ (by simp [g0, c0]) (by finiteness)]; norm_num
  have r0 : r ≠ 0 := by rintro e; rw [e] at rr; simp [g0, c0] at rr
  have r1 : r ≠ ⊤ := by rintro e; rw [e] at rr; exact absurd rr.symm (by simp; finiteness)
  refine (h (r / (2 * g)) (by simp [r0]; finiteness) (by finiteness)).trans (le_of_eq ?_)
  clear_value r
  clear hr
  lift r to NNReal using r1
  lift c to NNReal using ct
  have a : (4 * ((r : ℝ≥0∞) / (2 * g)))⁻¹ * c + g * (r / (2 * g)) = r := by
    have r0' : r ≠ 0 := by simpa using r0
    have rr' : r * r = g * c := by exact_mod_cast rr
    have : (4 * (r / (2 * g)))⁻¹ * c + g * (r / (2 * g)) = r := by
      have : (g : NNReal) ≠ 0 := by simpa using g0
      field_simp
      rw [mul_assoc (2 ^ 2 : NNReal), ← rr']; ring
    have e := congrArg ((↑) : NNReal → ℝ≥0∞) this
    simp only [ENNReal.coe_add, ENNReal.coe_mul] at e
    rw [ENNReal.coe_inv (by simp [r0', g0]), ENNReal.coe_mul, ENNReal.coe_div (by simp [g0])] at e
    simpa using e
  rw [add_left_comm, a]

/-- The price of `g` tests that two passwords pass together only through a collision found with `T` queries. -/
noncomputable def twinErr (L : Loss) (g T : ℕ) : ℝ≥0∞ := rt (g * L.coll T)

theorem transfer_mul {O : Type} [Fintype O] [Nonempty O] {ef : Effect O} {blank : O} {P α β : Type} {RP : P → Type}
    [DecidableEq P] [∀ p, Fintype (RP p)] [∀ p, Nonempty (RP p)]
    {c : (ef.model blank).Adv P RP α} {c₁ : (ef.model blank).Adv P RP β} {E E₁} {κ ε : ℝ≥0∞}
    (h : ∀ ω, Pr (ef.ev blank ω c) E ≤ κ * Pr (ef.ev blank ω c₁) E₁ + ε) :
    Pr (runP (ef.model blank) c) E ≤ κ * Pr (runP (ef.model blank) c₁) E₁ + ε := by
  simp only [runP_eq_out, ev_eq_eval, pr_out] at h ⊢
  refine (MeasureTheory.lintegral_mono h).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const_mul _ (meas_pr_eval _ _)]
  simp

/-! ### A password drawn on the side -/
variable {Q τ α : Type} {R : Q → Type} (h : ∀ q, τ → PMF (R q × τ)) (dr : Q → Option (PMF Bytes))

/-- The handler `h`, with a password drawn on the side at the first call that names a law. -/
noncomputable def ghost (q : Q) (t : τ × Option (PMF Bytes × Bytes)) :
    PMF (R q × τ × Option (PMF Bytes × Bytes)) :=
  match dr q, t.2 with
  | some D, none => D.bind fun w => (h q t.1).map fun o => (o.1, o.2, some (D, w))
  | _, z => (h q t.1).map fun o => (o.1, o.2, z)

theorem ghost_some (c : Comp Q R α) (t z) :
    c.run (ghost h dr) (t, some z) = (c.run h t).map fun o => (o.1, o.2, some z) :=
  (Comp.run_map_state' (fun t => (t, some z)) (fun q s => by unfold ghost; cases dr q <;> rfl) c t).symm

/-- An event on a password drawn on the side from the law named at the end is no more likely than with a draw at
the end. -/
theorem ghost_defer (law : α × τ → Option (PMF Bytes)) (E : α × τ → Bytes → Prop) (c : Comp Q R α) (t : τ) :
    Pr (c.run (ghost h dr) (t, none)) (fun o => ∃ D w, o.2.2 = some (D, w) ∧ law (o.1, o.2.1) = some D ∧
      E (o.1, o.2.1) w) ≤ Ex (c.run h t) fun o => (law o).elim 0 fun D => Pr D (E o) := by
  induction c generalizing t with
  | pure a => rw [pr_eq_zero (by simp)]; exact zero_le
  | sample μ k ih => rw [Comp.run_sample, Comp.run_sample, pr_bind_ex, ex_bind]; exact ex_mono _ fun b _ => ih b t
  | query q k ih =>
    rw [Comp.run_query, Comp.run_query, pr_bind_ex, ex_bind, ghost]
    cases dr q with
    | none => rw [ex_map]; exact ex_mono _ fun o _ => ih o.1 o.2
    | some D =>
      classical
      simp only [ex_bind, ex_map, ghost_some, Pr_map]
      rw [Hidden.ex_comm]
      refine ex_mono _ fun o _ => ?_
      simp only [pr_eq_ex]
      rw [Hidden.ex_comm]
      refine ex_mono _ fun r _ => ?_
      rw [← pr_eq_ex]
      by_cases hD : law r = some D
      · simp only [hD, Option.elim, ← pr_eq_ex]
        refine Pr_mono _ fun w _ => ?_
        rintro ⟨_, _, ⟨⟩, -, hw⟩; exact hw
      · rw [pr_eq_zero]; · exact zero_le
        rintro w - ⟨_, _, ⟨⟩, h1, -⟩; exact hD h1

end Sylvanite.Pw
