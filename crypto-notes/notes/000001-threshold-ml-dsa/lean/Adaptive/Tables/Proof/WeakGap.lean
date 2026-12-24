import Adaptive.Tables.Proof.WeakReal
import Quantum.Weak.Proof.SharpTop
/-! # Theorem K1 from bounds on the finds of the tested runs -/
noncomputable section
namespace Adaptive.Tables
open Classical Common Quantum Quantum.Puncture Reset Function Box
open Textbook (ind pr ind_le avg_le_one pr_nonneg)
open scoped ENNReal

theorem sqrt_add_le' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : √(u + v) ≤ √u + √v := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v, mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
theorem le_sq_of_sqrt {a b x : ℝ} (ha : 0 ≤ a) (h : √a ≤ √b + x) : a ≤ (√b + x) ^ 2 := by
  calc a = √a ^ 2 := (Real.sq_sqrt ha).symm
    _ ≤ (√b + x) ^ 2 := by gcongr

theorem sqrt_add_any (u : ℝ) {v : ℝ} (hv : 0 ≤ v) : √(u + v) ≤ √u + √v := by
  by_cases hu : 0 ≤ u
  · exact sqrt_add_le' hu hv
  · exact (Real.sqrt_le_sqrt (by linarith)).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
/-- A term under both roots. -/
theorem root_add {a b c y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hy : 0 ≤ y) (h : √a ≤ √b + y) : √(a + c) ≤ √(b + c) + y := by
  have h1 := le_sq_of_sqrt ha h
  have h2 : √b ≤ √(b + c) := Real.sqrt_le_sqrt (by linarith)
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hb, Real.sq_sqrt (add_nonneg hb hc), mul_le_mul_of_nonneg_left h2 hy]
theorem reach_nonneg {s : ℝ} (hs : 0 < s) (J d : ℕ) (B W : ℝ) : 0 ≤ reach s J d B W := by
  have := Weak.sigma_nonneg hs.le
  have : 0 ≤ √(d : ℝ) + Real.exp (J * s) - 1 := by
    linarith [Real.one_le_exp (x := J * s) (by positivity), Real.sqrt_nonneg (d : ℝ)]
  unfold reach; positivity
theorem sigma_le {s : ℝ} (hs : 0 < s) : Weak.sigma s * Real.exp (s / 2) ≤ Real.exp s - 1 := by
  have sh : 0 ≤ Real.sinh (s / 2) := Real.sinh_nonneg_iff.2 (by linarith)
  have c0 := Real.cosh_pos s
  have two : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by rw [← Real.sinh_two_mul]; ring_nf
  have c2 : Real.cosh s = 2 * Real.cosh (s / 2) ^ 2 - 1 := by
    have := Real.cosh_two_mul (s / 2); have := Real.cosh_sq (s / 2); rw [show 2 * (s / 2) = s by ring] at *; linarith
  have le : Real.cosh (s / 2) ≤ √(Real.cosh s) :=
    Real.le_sqrt_of_sq_le (by nlinarith [Real.one_le_cosh (s / 2)])
  have sg : Weak.sigma s ≤ 2 * Real.sinh (s / 2) := by
    rw [Weak.sigma, div_le_iff₀ (Real.sqrt_pos.2 c0), two]; gcongr
  have e : Real.exp s = Real.exp (s / 2) * Real.exp (s / 2) := by rw [← Real.exp_add]; ring_nf
  have i : Real.exp (s / 2) * Real.exp (-(s / 2)) = 1 := by rw [← Real.exp_add]; simp
  calc _ ≤ 2 * Real.sinh (s / 2) * Real.exp (s / 2) := by gcongr
    _ = _ := by rw [Real.sinh_eq, e]; linear_combination -i
/-- The cost of the walk in closed form. -/
theorem cost_reach {J : ℕ} {s : ℝ} (hs : 0 < s) (d : ℕ) {F : ℝ → ℝ} {B W : ℝ} (hW : 0 ≤ W)
    (h : Passes s J fun y => F y ≤ B + 4 * Real.exp (2 * y) * W) :
    Weak.sigma s * ∑ j ∈ Finset.range J, √(F ((j + 1 / 2) * s)) + √d * Real.exp (-(J * s)) * √(F (J * s)) ≤ reach s J d B W := by
  have sg := Weak.sigma_nonneg hs.le
  have root (y : ℝ) (hy : F y ≤ B + 4 * Real.exp (2 * y) * W) : √(F y) ≤ √B + 2 * Real.exp y * √W := by
    refine (Real.sqrt_le_sqrt hy).trans ((sqrt_add_any B (by positivity)).trans (le_of_eq ?_))
    rw [show 4 * Real.exp (2 * y) * W = (2 * Real.exp y) ^ 2 * W by rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have sum (m : ℕ) (hm : m ≤ J) : Weak.sigma s * ∑ j ∈ Finset.range m, √(F ((j + 1 / 2) * s)) ≤
      m * Weak.sigma s * √B + 2 * (Real.exp (m * s) - 1) * √W := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have r := mul_le_mul_of_nonneg_left (root _ (h.1 m hm)) sg
      have ex : Real.exp (((m + 1 : ℕ) : ℝ) * s) = Real.exp (m * s) * Real.exp s := by rw [← Real.exp_add]; push_cast; ring_nf
      have ex' : Real.exp ((m + 1 / 2) * s) = Real.exp (m * s) * Real.exp (s / 2) := by rw [← Real.exp_add]; ring_nf
      have st := mul_le_mul_of_nonneg_left (sigma_le hs) (show 0 ≤ 2 * Real.exp (m * s) * √W by positivity)
      rw [ex'] at r
      rw [ex]
      have := ih (by omega)
      push_cast
      nlinarith
  have last : √d * Real.exp (-(J * s)) * √(F (J * s)) ≤ √d * Real.exp (-(J * s)) * √B + 2 * √d * √W := by
    have i : Real.exp (-(J * s)) * Real.exp (J * s) = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ √d * Real.exp (-(J * s)) * (√B + 2 * Real.exp (J * s) * √W) := mul_le_mul_of_nonneg_left (root _ h.2) (by positivity)
      _ = √d * Real.exp (-(J * s)) * √B + 2 * √d * √W * (Real.exp (-(J * s)) * Real.exp (J * s)) := by ring
      _ = _ := by rw [i, mul_one]
  have := sum J le_rfl
  unfold reach; linarith
theorem pr_apart {β : Type} (p : PMF β) {P P' : β → Prop} (h : ∀ b, P b → ¬ P' b) : pr p (fun b => P b ∨ P' b) = pr p P + pr p P' := by
  rw [Textbook.pr_eq, Textbook.pr_eq, Textbook.pr_eq, ← ENNReal.toReal_add (Textbook.avg_ne_top _ _) (Textbook.avg_ne_top _ _)]
  simp only [avg, ← ENNReal.tsum_add, ← mul_add]
  refine congrArg _ (tsum_congr fun b => congrArg _ ?_)
  by_cases a : P b
  · simp [Textbook.ind, a, h b a]
  · simp [Textbook.ind, a]

variable {K G α : Type} {RG : G → Type} [Fintype K] [Nonempty K] {M : Box K} {E : Env G RG} {A : M.Player RG α} {a : G → Bool}
  {q d h : ℕ} (hA : A.Meets strings (Law.Plain (queried a) · 1) q d h) (hE : Tabled E a)
/-- The chances of the tested runs with no stop. -/
abbrev wfound (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (E : Env G RG) (A : M.Player RG α) (w : ℝ) : ℝ :=
  Weak.found (game pt α) E () A hiddenCall (fun _ _ => False) w
abbrev wcalls (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (E : Env G RG) (A : M.Player RG α) (w : ℝ) : ℝ :=
  Weak.calls (game pt α) E () A hiddenCall (fun _ _ => False) w
abbrev wout (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) (E : Env G RG) (A : M.Player RG α) (w : ℝ)
    (V : Verdict α → Prop) : ℝ := Weak.outcome (game pt α) E () A hiddenCall (fun _ _ => False) w V
include hA hE
omit [Fintype K] [Nonempty K]
theorem fits_pt (pt : M.State → (Fin M.ν → M.Place) → M.X → (Fin M.ν → M.E ⊕ K) × M.X) :
    Puncture.Fits (game pt α) E A (queried a) strings a 1 q d h :=
  ⟨hA, host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩, hE⟩
omit hA hE in
theorem cost_pt (pt) {s : ℝ} (hs : 0 < s) {J : ℕ} {B W : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => wfound pt E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W) :
    Weak.cost (game pt α) E () A hiddenCall (fun _ _ => False) d s J ≤ reach s J d B W :=
  cost_reach (F := fun y => wfound pt E A (Real.tanh y)) hs d hW hF
theorem walk_pt (pt) {s : ℝ} (hs : 0 < s) {J : ℕ} {B W : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => wfound pt E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W) {V : Verdict α → Prop}
    (hV : ¬ V (.found true)) : |√(wout pt E A 1 V) - √(wout pt E A 0 V)| ≤ reach s J d B W :=
  ((Complex.abs_re_le_norm _).trans (Weak.sharp _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt)
    hiddenCall (fun _ _ => False) s J V hV hs).1).trans (cost_pt pt hs hW hF)
/-- At full tests the two games are one. -/
theorem zero_eq (V : Verdict α → Prop) : wout symbols E A 0 V = wout State.entry E A 0 V := by
  have En (pt) := (Weak.ends _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt) hiddenCall
    (fun _ _ => False) (fun _ => True) (fun _ _ h => h.elim)).2.1 V
  refine (En symbols).trans (Eq.trans ?_ (En State.entry).symm)
  exact Puncture.blinded _ _ _ _ _ _ _ _ (game State.entry α) E () A (queried a) strings a 1 q d h (fits_pt hA hE State.entry)
    (game symbols α).host hiddenCall (fun _ _ => False) V
    (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) fun s y hy _ => symbols_agrees s y hy _ _
/-- With no test the run is the game up to classical finds. -/
theorem one_ends (pt) (P : α → Prop) : wout pt E A 1 (fun v => ∃ b, v = .done b ∧ P b) ≤ Box.chance pt E A P ∧
    Box.chance pt E A P ≤ wout pt E A 1 (fun v => ∃ b, v = .done b ∧ P b) + wcalls pt E A 1 ∧
    wout pt E A 1 (fun v => (∃ b, v = .done b ∧ P b) ∨ v = .found false) =
      wout pt E A 1 (fun v => ∃ b, v = .done b ∧ P b) + wcalls pt E A 1 := by
  have En := Weak.ends _ _ _ _ _ _ _ _ (game pt α) E () A (queried a) strings a 1 q d h (fits_pt hA hE pt) hiddenCall
    (fun _ _ => False) P (fun _ _ h => h.elim)
  refine ⟨En.2.2.2.1, En.2.2.2.2.1.trans (add_le_add le_rfl (stops_le_calls (i := ()) (fits_pt hA hE pt) hiddenCall zero_le_one le_rfl)),
    pr_apart _ ?_⟩
  rintro _ ⟨b, rfl, -⟩ u; cases u
/-- One side, from bounds on the finds in layers along the walk, and on classical finds and clashes. -/
theorem core_one {s : ℝ} (hs : 0 < s) {J : ℕ} {B W Λ : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => wfound symbols E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hC : wcalls symbols E A 1 + M.clashes ≤ Λ) (P : α → Prop) :
    Box.chance State.point E A P ≤ (√(Weak.event (game State.entry α) E () A hiddenCall (fun _ _ => False) 0 P) + reach s J d B W) ^ 2 +
      Λ + Fintype.card M.E * M.fails + M.twins := by
  have wk := (abs_sub_le_iff.1 (walk_pt hA hE symbols hs hW hF (V := fun v => ∃ b, v = .done b ∧ P b) (by simp))).1
  rw [zero_eq hA hE] at wk
  have sq := le_sq_of_sqrt (a := wout symbols E A 1 fun v => ∃ b, v = .done b ∧ P b) (pr_nonneg _ _) (sub_le_iff_le_add'.1 wk)
  have en := (one_ends hA hE symbols P).2.1
  have ps := (point_symbols E A P).1
  have bad : badness M ≤ M.clashes + Fintype.card M.E * M.fails + M.twins := badness_le
  change _ ≤ (√(wout State.entry E A 0 fun v => ∃ b, v = .done b ∧ P b) + _) ^ 2 + _ + _ + _
  linarith
/-- Both sides, from bounds on the finds in layers in both games, and on classical finds in the table game and clashes. -/
theorem core_both {s : ℝ} (hs : 0 < s) {J : ℕ} {B W Λ : ℝ} (hW : 0 ≤ W)
    (hF : Passes s J fun y => wfound symbols E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hF' : Passes s J fun y => wfound State.entry E A (Real.tanh y) ≤ B + 4 * Real.exp (2 * y) * W)
    (hC : wcalls State.entry E A 1 + M.clashes ≤ Λ) (P : α → Prop) :
    let x := reach s J d B W; let ε := Λ + Fintype.card M.E * M.fails + M.twins
    let p := Box.chance State.point E A P; let p' := Box.chance State.entry E A P
    √p ≤ √(p' + ε) + 2 * x ∧ √p' ≤ √(p + ε) + 2 * x ∧ |p - p'| ≤ 2 * x + ε := by
  intro x ε p p'
  have x0 : 0 ≤ x := reach_nonneg hs J d B W
  have two {V : Verdict α → Prop} (hV : ¬ V (.found true)) : |√(wout symbols E A 1 V) - √(wout State.entry E A 1 V)| ≤ 2 * x ∧
      |wout symbols E A 1 V - wout State.entry E A 1 V| ≤ 2 * x := by
    have th := Weak.twoHosts _ _ _ _ _ _ _ _ (game State.entry α) E () A (queried a) strings a 1 q d h (fits_pt hA hE State.entry)
      (game symbols α).host hiddenCall (fun _ _ => False) s J V
      (host_pointwise _ _ _ fun _ hy => by exact ⟨hy, one_pos, fun _ => trivial⟩) (fun s y hy => symbols_agrees s y hy _ _)
      (fun _ _ u => u.elim) hV hs
    have c : Weak.cost (game State.entry α) E () A hiddenCall (fun _ _ => False) d s J +
        Weak.cost (game symbols α) E () A hiddenCall (fun _ _ => False) d s J ≤ 2 * x := by
      linarith [cost_pt (d := d) symbols hs hW hF, cost_pt (d := d) State.entry hs hW hF']
    exact ⟨(abs_sub_comm _ _).trans_le (th.1.trans c), (abs_sub_comm _ _).trans_le (th.2.trans c)⟩
  have V₁ := two (V := fun v => (∃ b, v = .done b ∧ P b) ∨ v = .found false) (by simp)
  have V₀ := two (V := fun v => ∃ b, v = .done b ∧ P b) (by simp)
  obtain ⟨s1, s2, s3⟩ := one_ends hA hE symbols P
  obtain ⟨e1, e2, e3⟩ := one_ends hA hE State.entry P
  obtain ⟨ps, sp⟩ := point_symbols E A P
  have bad : badness M ≤ M.clashes + Fintype.card M.E * M.fails + M.twins := badness_le
  have b0 : 0 ≤ badness M := pr_nonneg _ _
  have c0 : 0 ≤ wcalls State.entry E A 1 := pr_nonneg _ _
  have p0 : 0 ≤ p := pr_nonneg _ _
  have p0' : 0 ≤ p' := pr_nonneg _ _
  rw [s3, e3] at V₁
  generalize wout symbols E A 1 (fun v => ∃ b, v = .done b ∧ P b) = a₁ at *
  generalize hb : wout State.entry E A 1 (fun v => ∃ b, v = .done b ∧ P b) = b₁ at *
  have b₁0 : 0 ≤ b₁ := hb ▸ pr_nonneg _ _
  have ps0 : 0 ≤ Box.chance symbols E A P := pr_nonneg _ _
  have r1 := abs_sub_le_iff.1 V₁.1
  have r0 := abs_sub_le_iff.1 V₀.1
  have k1 := abs_sub_le_iff.1 V₁.2
  have k0 := abs_sub_le_iff.1 V₀.2
  refine ⟨?_, ?_, abs_sub_le_iff.2 ⟨by simp only [ε]; linarith, by simp only [ε]; linarith⟩⟩
  · have one : √(Box.chance symbols E A P) ≤ √(b₁ + wcalls State.entry E A 1) + 2 * x :=
      (Real.sqrt_le_sqrt s2).trans (by linarith)
    refine (Real.sqrt_le_sqrt ps).trans ((root_add ps0 (add_nonneg b₁0 c0) b0 (by linarith) one).trans ?_)
    exact add_le_add (Real.sqrt_le_sqrt (by simp only [ε]; linarith)) le_rfl
  · have one : √b₁ ≤ √(p + badness M) + 2 * x := by
      have : √a₁ ≤ √(p + badness M) := Real.sqrt_le_sqrt (by linarith)
      linarith
    refine (Real.sqrt_le_sqrt e2).trans ((root_add b₁0 (add_nonneg p0 b0) c0 (by linarith) one).trans ?_)
    exact add_le_add (Real.sqrt_le_sqrt (by simp only [ε]; linarith)) le_rfl
end Adaptive.Tables
