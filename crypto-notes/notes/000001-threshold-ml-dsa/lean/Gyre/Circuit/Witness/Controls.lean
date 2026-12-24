import Gyre.Circuit.Witness.Tapes
import Common.Tools.Ring
/-! # Controls: what fails when a premise or a rule of the box is dropped -/
noncomputable section
namespace Gyre.Circuit.Witness
open Common Classical
attribute [local irreducible] List.range prepare Circ.run

/-- Without φ 1 = 1 the circuits do not commute with φ: the zero map already fails on the first opening of finish. -/
theorem natural_needs_one (H : Bytes → Out) (A : Mat) (t : Vec 6 Fq) (mu : Bytes) :
    let φ : Fq →ₗ[Fq] Fq := 0
    let r : Ready Fq := ⟨0, 0, 0, 0, 0⟩
    finish H A t (φ ∘ 0) (Ready.map φ r) mu ≠ (finish H A t 0 r mu).image φ id := by
  intro φ r h
  have h1 := congrArg (fun x : Round Fq => x.plain.getD 0 0) (Circ.ask.inj h).1
  have e (f : ℕ → Fq) : ((List.range 308).map f).getD 0 0 = f 0 := by simp
  simp only [List.map_map, e] at h1
  have h2 : pack 5 16 ((Ready.map φ r).e - 1) 0 = -69905 := by
    have (i : ℕ) (hi : i < 5) : nth ((Ready.map φ r).e - 1) (5 * 0 + i) = -1 := by
      rw [nth_lt _ (by omega)]; simp [Ready.map, φ]
    rw [pack, Finset.sum_congr rfl fun i hi => by rw [this i (Finset.mem_range.1 hi)]]
    simp [Finset.sum_range_succ]
    norm_num
  rw [h2] at h1
  exact absurd h1 (by show ¬ (-69905 : Fq) = 0; decide +kernel)
/-- A circuit that branches on a held value. -/
def peek {S : Type} [Zero S] (x : S) : Circ S Bool := pure (decide (x = 0))
/-- It does not commute with the map from a pair of shares to its first share. -/
theorem peek_not_natural : let φ := LinearMap.fst Fq Fq Fq
    φ 1 = 1 ∧ peek (φ (0, 1)) ≠ (peek ((0, 1) : Fq × Fq)).image φ id := by
  refine ⟨rfl, fun h => ?_⟩
  have := Circ.ret.inj h
  simp at this

/-- The preparation with one more opening, of a coefficient of ξ. -/
def leaky (A : Mat) (τ : Tape Fq) : Circ Fq (Option (Ready Fq)) :=
  prepare A τ >>= fun o => orVoid o fun r => opens 0 0 1 (nth r.xi) >>= fun _ => pure (some r)
theorem leaky_run {A : Mat} {τ : Tape Fq} {r : Ready Fq} (h : (leaky A τ).run.2 = some r) :
    (leaky A τ).run.1.getLast? = some [r.xi 0] := by
  rw [leaky, run_bind] at h ⊢
  generalize (prepare A τ).run = x at h ⊢
  obtain ⟨os, _ | r'⟩ := x
  · exact absurd h (by simp [orVoid, run_pure])
  · simp only [orVoid, Option.elim, run_opens, run_pure, shown_zero] at h ⊢
    obtain rfl := Option.some.inj h
    rw [List.getLast?_append_cons, List.range_one]
    exact congrArg (fun x => some [x]) (nth_val r'.xi 0)
/-- For it no bijection of the kind that Prepares gives exists. -/
theorem leaky_fails (A : Mat) : ¬ ∃ Φ : Tape Fq × Draw ≃ Tape Fq × Draw, ∀ τ δ,
    (leaky A (Φ (τ, δ)).1).run = ((leaky A τ).run.1, (leaky A τ).run.2.map fun r => δ.ready A r.d) := by
  rintro ⟨Φ, hΦ⟩
  obtain ⟨τ, r, h, -⟩ := ten_rounds A
  have h0 : (leaky A τ).run.2 = some r := by
    rw [leaky, run_bind, h]; simp only [orVoid, Option.elim, run_opens, run_pure]
  have key (xi : Vec 5 Fq) : xi 0 = r.xi 0 := by
    have h1 := hΦ τ (xi, fun _ => 0, fun _ => 0, 0)
    have h2 := leaky_run (A := A) (τ := (Φ (τ, xi, fun _ => 0, fun _ => 0, 0)).1) (by rw [h1, h0]; rfl)
    rw [h1, leaky_run h0] at h2
    exact (List.singleton_inj.1 (Option.some.inj h2)).symm
  exact zero_ne_one ((key 0).trans (key 1).symm)

/-- The challenge of an attempt on a draw. -/
def challenge (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) : Fin 256 → ℤ :=
  Online.cOf H mu (outcome H A s d mu δ).1.1.1
theorem psi_eq (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) :
    (outcome H A s d mu δ).1.1.2.1 = δ.1 + 8 • scale (challenge H A s d mu δ) (modq s.1) := by
  unfold challenge outcome
  simp only
  split_ifs <;> rfl
/-- Why the box discloses no tape after a message: ξ beside ψ shows 8 c s₁. -/
theorem disclosed_late (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu : Bytes) (δ : Draw) :
    (outcome H A s d mu δ).1.1.2.1 - (δ.ready A d).xi = 8 • scale (challenge H A s d mu δ) (modq s.1) := by
  rw [psi_eq]; exact add_sub_cancel_left _ _
/-- Why an attempt takes one message: two responses on one draw show 8 c s₁ - 8 c' s₁. -/
theorem two_messages (H : Bytes → Out) (A : Mat) (s : Pair) (d : Vec 6 Fq) (mu mu' : Bytes) (δ : Draw) :
    (outcome H A s d mu δ).1.1.2.1 - (outcome H A s d mu' δ).1.1.2.1 =
      8 • scale (challenge H A s d mu δ) (modq s.1) - 8 • scale (challenge H A s d mu' δ) (modq s.1) := by
  rw [psi_eq, psi_eq]; exact add_sub_add_left_eq_sub _ _ _
end Gyre.Circuit.Witness
