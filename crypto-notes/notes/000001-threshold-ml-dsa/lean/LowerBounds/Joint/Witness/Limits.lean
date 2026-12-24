import LowerBounds.Joint.Main

/-! # Cases just outside the claims

* `dealt_zero`, `coinless_zero`: a nonce that the key fixes, and a party with no coins, hide nothing in the model.
* `not_slots`: the bound on one share for each party fails for weights that act slot by slot.
* `not_blame_silence`: blame fails at 3 of 4 once a vote is missing.
* `zero_sim`: the simulator that outputs nothing has error equal to the pass rate.
* `dominated_fixed`: a view that fixes the response meets domination only for a huge factor.
* `colours`: four parties show four colours with chance `3/32`. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Witness

theorem condVar_zero {Ω T : Type*} [Fintype Ω] (w : Ω → ℝ) (g : Ω → T) (f : Ω → ℝ) (w0 : ∀ ω, 0 ≤ w ω)
    (H : ∀ ω ω', g ω' = g ω → f ω' = f ω) : condVar w g f = 0 := by
  classical
  unfold condVar
  refine sum_eq_zero fun ω _ => ?_
  rcases (w0 ω).eq_or_lt with h | h
  · rw [← h]; simp
  · have hpos : 0 < ∑ ω' ∈ univ.filter (fun ω' => g ω' = g ω), w ω' :=
      sum_pos' (fun _ _ => w0 _) ⟨ω, by simp, h⟩
    have : condMean w g f ω = f ω := by
      unfold condMean
      rw [div_eq_iff (by convert hpos.ne'), mul_sum]
      refine sum_congr rfl fun ω' h' => ?_
      rw [H ω ω' (by simpa using h')]; ring
    rw [this]; simp

/-- A nonce that dealt or stored material fixes is hidden by nobody in the model, in any protocol. -/
theorem dealt_zero {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
    {M A B : Type} (π : Protocol ι X K M A B) (g : K → ℝ) (h : ι) : π.hiddenVar (fun z => g z.1) h = 0 :=
  condVar_zero _ _ _ (Protocol.wt_nonneg (π := π)) fun ω ω' e => by
    have : ω'.1 = ω.1 := (Prod.mk.inj e).1
    simp [this]

/-- A coordinator with no coins hides nothing, whatever the protocol and the nonce. -/
theorem coinless_zero {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
    {M A B : Type} (π : Protocol ι X K M A B) (Y) (h : ι) [Subsingleton (X h)] : π.hiddenVar Y h = 0 :=
  condVar_zero _ _ _ (Protocol.wt_nonneg (π := π)) fun ω ω' e => by
    have e1 : ω'.1 = ω.1 := (Prod.mk.inj e).1
    have e2 : ω'.2 = ω.2 := funext fun i => by
      by_cases hi : i = h
      · subst hi; exact Subsingleton.elim _ _
      · exact congrArg (fun t => (t.2 ⟨i, hi⟩).2.1) e
    rw [Prod.ext e1 e2]

/-- `ClaimOneShare` read over `k` slots: weights act slot by slot, variances add over the slots, and one pair `J`, `h` must
serve the whole share. -/
def OneShareSlots : Prop :=
  ∀ (k N T : ℕ) (s : Fin k → ℂ) (m : Fin k → Fin N → ℂ) (lam : Fin k → Finset (Fin N) → Fin N → ℝ), 1 ≤ T → T ≤ N →
    (∀ a S, #S = T → ∑ i ∈ S, lam a S i • m a i = s a) →
    ∃ (J : Finset (Fin N)) (h : Fin N), #J = T - 1 ∧ h ∉ J ∧ ∃ e : Fin k → ℂ,
      (∀ a, e a ∈ Submodule.span ℝ (m a '' J)) ∧
      T * ((N : ℝ) - T + 1) * ∑ a, ‖s a - e a‖ ^ 2 ≤ N * ∑ a, ‖lam a (insert h J) h • m a h‖ ^ 2

/-- Three shares in three slots. -/
noncomputable def mm (a i : Fin 3) : ℂ := if i = a then ⟨1, 0⟩ else if i = a + 1 then ⟨1, 3⟩ else ⟨-1, 3⟩
/-- Their weights. -/
noncomputable def ll (a : Fin 3) (S : Finset (Fin 3)) (i : Fin 3) : ℝ :=
  if a ∈ S then (if i = a then (if a + 1 ∈ S then -1/3 else 1/3) else 1/3) else 1/6

theorem pairs (S : Finset (Fin 3)) (h : #S = 2) : S = {0,1} ∨ S = {0,2} ∨ S = {1,2} := by
  revert S; decide

theorem not_slots : ¬ OneShareSlots := by
  intro H
  obtain ⟨J, h, hJ, hh, e, he, hle⟩ := H 3 3 2 (fun _ => ⟨0, 1⟩) mm ll (by norm_num) (by norm_num) (by
    intro a S hS
    rcases pairs S hS with rfl | rfl | rfl <;> fin_cases a <;>
      (rw [Finset.sum_pair (by decide)]; apply Complex.ext <;> simp +decide [mm, ll] <;> norm_num))
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hJ
  have hhj : h ≠ j := by simpa using hh
  have ht : ∀ a, ∃ t : ℝ, t • mm a j = e a := by
    intro a
    have := he a
    rw [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at this
    exact this
  choose t ht using ht
  have e0 := ht 0; have e1 := ht 1; have e2 := ht 2
  simp only [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply, ← e0, ← e1, ← e2] at hle
  fin_cases j <;> fin_cases h <;> first
    | exact absurd rfl hhj
    | (simp +decide [mm, ll] at hle; nlinarith [sq_nonneg (t 0), sq_nonneg (t 1), sq_nonneg (t 2), sq_nonneg (10 * t 0 - 3), sq_nonneg (10 * t 1 - 3), sq_nonneg (10 * t 2 - 3)])

/-- `ClaimBlame` in the model of `ClaimNoBlame`, where a party may send no vote. -/
def BlameWithSilence : Prop :=
  ∀ {F M ι : Type} [Field F] [AddCommGroup M] [Module F M] [Fintype M] [Fintype ι] [DecidableEq ι]
    (d f : ℕ) (x : ι → F), Function.Injective x → (∀ i, x i ≠ 0) → d + 2 * f ≤ Fintype.card ι →
    ∀ (z : M) (b b' : Fin d → M) (v : ι → Option M) (C C' : Finset ι), #C ≤ f → #C' ≤ f →
      (∀ i ∉ C, v i = none ∨ v i = some (share z b (x i))) → (∀ i ∉ C', v i = none ∨ v i = some (share z b' (x i))) → b = b'

local instance five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem not_blame_silence : ¬ BlameWithSilence := by
  intro H
  have := H (F := ZMod 5) (M := ZMod 5) (ι := Fin 4) 2 1 ![1, 2, 3, 4] (by decide) (by decide) (by decide)
    0 ![0, 0] ![1, 4] ![some 0, some 0, some 4, none] {2} {1} (by decide) (by decide)
    (by intro i hi; fin_cases i <;> simp_all [share, Fin.sum_univ_two] <;> decide)
    (by intro i hi; fin_cases i <;> simp_all [share, Fin.sum_univ_two] <;> decide)
  exact absurd (congrFun this 0) (by decide)

/-- The simulator that outputs nothing has error equal to the pass rate. -/
theorem zero_sim {G K R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [Fintype R] (L : LocalPair G K R)
    (see) : L.err see (fun _ _ _ => 0) = L.rate := by
  simp [LocalPair.err, LocalPair.rate, Real.sq_sqrt (L.pass_nonneg _ _)]

/-- A view that fixes the response meets `Dominated` only at `D ≥ p V`. -/
theorem dominated_fixed {Ω T : Type} [Fintype Ω] {n : ℕ} (w : Ω → ℝ) (g : Ω → T) (pass : Ω → Prop) (ζ : T → Fin n → ℤ)
    (D V : ℝ) (hw : ∑ ω, w ω = 1) (H : Dominated w g pass (fun ω => ζ (g ω)) D V) : pr w pass ≤ D / V := by
  simpa [hw] using H fun t => {ζ t}

/-- So the constant of `ClaimNearWrap` is at least `32/3` from four parties on. -/
theorem colours : allColours 3 4 = 3 / 32 := by
  simp [allColours, Finset.sum_range_succ, Nat.choose]; norm_num

end LowerBounds.Joint.Witness
