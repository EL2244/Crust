import Seed.Proof.BatchAlg
/-! Controls for the batch: the premise can be met, and the claim fails at f + 1 corruptions. -/
noncomputable section
namespace Seed.Batch.Witness
open Classical Finset Polynomial

/-- A run that corrupts a party before the squares and one after a form is in order and counts two parties at most. -/
theorem order_met {F P R K : Type} [Field F] [Fintype P] (p : Plan F P R K) (g h : P) (c : Index p → F) :
    Ordered (p := p) [.secret, .corrupt g, .form c, .squares 0, .corrupt h] ∧
      #(fallen (p := p) [.secret, .corrupt g, .form c, .squares 0, .corrupt h]) ≤ 2 :=
  ⟨by simp [Ordered, dealt], by simpa [fallen] using Finset.card_le_two⟩

/-- A solver exists. -/
theorem solver_exists {F P R K : Type} [Field F] [Fintype P] [Fintype R] [Fintype K] (p : Plan F P R K) :
    Nonempty (Solver p) := by
  have key : ∀ q q' : (Index p → F) → Prop, q = q' →
      (if h : Exists q then h.choose else 0) = if h : Exists q' then h.choose else 0 := by
    rintro q _ rfl; rfl
  refine ⟨fun as v => if h : ∃ a : Index p → F, ∀ c, .form c ∈ as → ∑ i, c i * a i = v c then h.choose else 0,
    fun as v v' h => key _ _ (funext fun a => propext
      ⟨fun H c hc => (H c hc).trans (h c hc), fun H c hc => (H c hc).trans (h c hc).symm⟩), fun as a c hc => ?_⟩
  have h : ∃ b : Index p → F, ∀ c, Act.form c ∈ as → ∑ i, c i * b i = ∑ i, c i * a i := ⟨a, fun _ _ => rfl⟩
  rw [dif_pos h]
  exact h.choose_spec c hc

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
/-- One party, f = 0. -/
def one : Plan (ZMod 3) Unit Unit Empty := ⟨fun _ => 1, fun _ _ _ => rfl, fun _ => one_ne_zero, 0, fun _ => True, .refl _⟩
def spot : Index one := .inl ((), ⟨0, by simp [one]⟩)
/-- Corrupt the party, open the squares and ask for the secret. -/
def env : Adaptive.Env (Act one) (Out one) := fun v => match v with
  | [] => .corrupt () | [_] => .squares 0 | _ => .secret
/-- The party's own constant is the secret. -/
def Guessed (v : List (Act one × Out one)) : Prop := ∃ a u own pts ear,
  v = [(.secret, .secret a), (.squares 0, u), (.corrupt (), .state own pts ear)] ∧ a spot = (own ()).1.eval 0

theorem chance_one {Act Out T : Type} {_ : Fintype T} [Nonempty T] (sys : Adaptive.System Act Out T)
    (e : Adaptive.Env Act Out) (n : ℕ) (W : List (Act × Out) → Prop) :
    Adaptive.chance sys e n W = 1 ↔ ∀ t, W (Adaptive.view sys e t n) := by
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Adaptive.chance, div_eq_one_iff_eq hT, Nat.cast_inj, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.card_univ, Finset.card_filter_eq_iff]
  simp

/-- With f + 1 corruptions the simulator fails. -/
theorem needs_bound (g : Solver one) : ¬ Simulates g (one.f + 1) := by
  intro h
  have h1 := h env 3 Guessed (by
    rintro v ⟨a, u, own, pts, ear, rfl, -⟩
    simp [Ordered, dealt, fallen, one])
  have h2 := (chance_one _ _ _ _).mp (h1.symm.trans ((chance_one _ _ _ _).mpr fun ω =>
    ⟨_, _, _, _, _, rfl, by
      simp [spot, alpha, shifts, Adaptive.view, env, dealt, pair, poly_zero, world]
      rfl⟩))
  obtain ⟨a, u, own, pts, ear, hv, ha⟩ := h2 (1, 0)
  simp only [Adaptive.view, env, ideal, answer, List.map, List.cons.injEq, Prod.mk.injEq, Out.secret.injEq,
    Out.state.injEq, true_and, and_true] at hv
  obtain ⟨rfl, -, rfl, -⟩ := hv
  simp [fake, clean, world, pair, poly_zero] at ha
end Seed.Batch.Witness
