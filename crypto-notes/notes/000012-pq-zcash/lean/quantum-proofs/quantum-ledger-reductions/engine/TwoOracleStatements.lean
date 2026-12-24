import QuantumEngine.HistoryReading
/-! Two oracles: lookup_commutator_cell, true_log, history_lookups and sound_bound.
N = card Y.  Definitions used: Lens, nu, sw, Moves, Two, comp, pure, qm, Cs, Tr, lk, Call, Rep, Cons, real, Pr, True', Fl, Bud, bind, found, Reading, hist, Places, down, pfR, cap, pm, toy. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
variable {W X Y Pt Val Pl Lab : Type} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Lab]

/-- For one cell: K O K with any unitary O that keeps the label, if at most Γ values move the label. -/
theorem lookup_commutator_cell {B : Type} [Fintype B] {ℓ : Lens B (Option Y)} {lab : B → Lab} {Γ : ℝ} (h : Moves ℓ lab Γ) (Γ0 : 0 ≤ Γ)
    {O O' : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (u : Uni O) (c : ∀ l, Commute (pj fun b => lab b = l) O)
    (e : O' = ℓ.op sw * O * ℓ.op sw) (v : Reg B ℂ) :
    ∑ l, ‖pj (fun b => lab b = l) (O' v) - O' (pj (fun b => lab b = l) v)‖ ^ 2 ≤ 16 * (Γ / Fintype.card Y) * ‖v‖ ^ 2 := by
  have := (near_query h Γ0 u c).2 v
  rw [mul_pow, Real.sq_sqrt (by positivity), ← e] at this
  exact this.trans_eq (by norm_num)

variable (𝒯 : Two W X Y Pt Val) {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ)
/-- The steps of the compressed run. -/
theorem steps (t : ℕ) : 𝒯.comp.O t = 𝒯.O t ∧ 𝒯.comp.U 0 = 𝒯.V 0 ∧
    𝒯.comp.U (t + 1) = 𝒯.V (t + 1) * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) := ⟨𝒯.comp_O t, rfl, 𝒯.comp_U t⟩
/-- Queries that permute W according to the value at the address, as the standard oracle does, are allowed. -/
theorem standard_oracle {Z V : Type} (ad : W → Z) {σ : V → W → W} (h : ∀ v, Function.Injective (σ v))
    (k : ∀ v w, ad (σ v w) = ad w) (f : Z → V) : UniM (qm ad (fun v => pm (σ v)) f) := qm_uni ad h k f
/-- Exactness: ⊗K turns the compressed run into the purified run, and W with the coin cells has the law of the
real run with uniform functions. -/
theorem exactness : Call univ 𝒯.comp.φ = 𝒯.pure.φ ∧
    ∀ p : W → (Pt → Val) → Prop, ‖pj (fun b => p b.1.1 b.2) 𝒯.comp.φ‖ ^ 2 = 𝒯.Pr p := ⟨𝒯.exact, 𝒯.comp_pr⟩
theorem comm_err (z : Pt) (t : ℕ) {O' : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val}
    (e : O' = Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) (v : S2 W X Y Pt Val) :
    ∑ l, ‖pj (fun b => R.val z b = l) (O' v) - O' (pj (fun b => R.val z b = l) v)‖ ^ 2
      ≤ 16 * (Γ / Fintype.card Y) * ‖v‖ ^ 2 := by
  have := (R.near 𝒯 z t).2 v
  rw [mul_pow, Real.sq_sqrt (by positivity), ← e] at this
  exact this.trans_eq (by norm_num)
/-- A true log of at most k calls. -/
theorem true_log (pl : X → Pl) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 32 / 9 * 𝒯.q ^ 3) / Fintype.card Y :=
  𝒯.record' pl log hk tr
/-- Two name cells hold one value. -/
theorem name_repeat : ‖pj (fun b => Rep b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ 32 / 9 * 𝒯.q ^ 3 / Fintype.card Y := 𝒯.rep

/-- One query is a coin layer of width 1. -/
theorem one_query (ad : W → Pt) (o : Val → Matrix W W ℂ) (g : Pt → Val) (z : Pt) (y : Val) (w w' : W)
    (h : z ∉ ({ad w'} : Finset Pt)) : qm ad o (Function.update g z y) w w' = qm ad o g w w' := qm_loc ad o g z y w w' h
/-- A reading is a labelling with c = 4√(Γ/N) at each step, and flags and budgets of the real run carry over; so label_drift applies with (Σ c)² = 16Γ·𝒯.q²/N. -/
theorem reading_labels {d q qc Q : ℕ} (f : 𝒯.Fl d) (𝒵 : Finset Pt) :
    (∃ Λ : LayerBudget.Labels 𝒯.comp Lab fun _ => 4 * √(Γ / Fintype.card Y), Λ.lab = R.val) ∧
    (f.Bud 𝒵 q qc Q → f.flags.Bud 𝒵 q qc Q) := ⟨⟨R.labels 𝒯, rfl⟩, fun h => h.bud⟩
variable {𝒯} in
/-- Bad z Z is the set of values of C_z with the zero bits and bad coins, of density ≤ ϵ among all
values.  RB also asks that Cons makes Pf the logged transcript.  Π = [acc ∧ Cons ∧ good]. -/
theorem sound_bound {d q qc Q : ℕ} (f : 𝒯.Fl d) {rb ϵ k g p : ℝ} (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt}
    (B : f.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (shows : Pt → W → Prop)
    (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √(16 * Γ * 𝒯.q ^ 2 * (min 1 (2 * √p + p) * Q) / Fintype.card Y)) ^ 2
        + (2 * k + 32 / 9 * 𝒯.q ^ 3) / Fintype.card Y :=
  kappa R f hr hg hϵ B hq shows hshow ok0 ne p0 hp Bad sub hB log hk tr acc good RB

/-- Under the place hypothesis the reading below a call makes at most one lookup at a place, on every database (so pfR is a
1-reading); it finds calls strictly below only; under Cons it finds the logged calls and all below them. -/
theorem reading_proof (P : Places pl Y) (D : DB X Y) (n : ℕ) (x : X) :
    (∀ π, (P.down n x).count (lk pl D) π ≤ if P.sub (pl x) π ∧ pl x ≠ π then 1 else 0) ∧
    (∀ x' ∈ (P.down n x).eval (lk pl D), P.sub (pl x) (pl x') ∧ pl x ≠ pl x') ∧
    ∀ log x' y, Cons pl log D → (pl x', y) ∈ P.fld x → log x' = some y →
      insert x' ((P.down n x').eval (lk pl D)) ⊆ (P.down (n + 1) x).eval (lk pl D) :=
  ⟨fun π => P.down_count D π n x, P.down_sub D n x, fun _ _ _ c f e => down_log c f e n⟩
/-- Shared places: budgets that add up along the fields bound the lookups. -/
theorem reading_shared {fld : X → List (Pl × Y)} {bud : Pl → Pl → ℕ} (D : DB X Y) (n : ℕ) (x : X) :
    (∀ π, (∀ x, ((fld x).map fun κ => (if κ.1 = π then 1 else 0) + bud κ.1 π).sum ≤ bud (pl x) π) →
      (down fld n x).count (lk pl D) π ≤ bud (pl x) π) ∧
    ∀ log x' y, Cons pl log D → (pl x', y) ∈ fld x → log x' = some y →
      insert x' ((down fld n x').eval (lk pl D)) ⊆ (down fld (n + 1) x).eval (lk pl D) :=
  ⟨fun π h => down_bud π h D n x, fun _ _ _ c f e => down_log c f e n⟩
/-- Any tree, stopped at Γ lookups a place, is a Γ-reading and has the same value where it stays under Γ. -/
theorem reading_cap {L : Type} (t : Tr Pl X Y L) (l0 : L) (Γ : ℕ) (D : DB X Y) :
    (∀ π, (t.cap l0 fun _ => Γ).count (lk pl D) π ≤ Γ) ∧
    ((∀ π, t.count (lk pl D) π ≤ Γ) → (t.cap l0 fun _ => Γ).eval (lk pl D) = t.eval (lk pl D)) :=
  ⟨fun π => t.count_cap _ π l0 _, t.eval_cap _ l0 _⟩
/-- The history reading (t follows the links, Bd reads one proof): its lookups at a place. -/
theorem history_lookups {L L' S : Type} (t : Tr Pl X Y L) (links : L → List S) (n : ℕ) (Bd : S → Tr Pl X Y L') (D : DB X Y) :
    (∀ π a b, t.count (lk pl D) π ≤ a → (∀ s, (Bd s).count (lk pl D) π ≤ b) →
      (hist t links n Bd).count (lk pl D) π ≤ a + n * b) ∧
    ∀ log, Cons pl log D → t.found (lk pl log) → (links (t.eval (lk pl log))).length ≤ n →
      (hist t links n Bd).eval (lk pl D)
        = (t.eval (lk pl log), (links (t.eval (lk pl log))).map fun s => (Bd s).eval (lk pl D)) :=
  ⟨fun π _ _ => hist_count _ π t links n Bd, fun _ c f h => hist_log c t f links h Bd⟩
/-- Non-vacuity: flags exist for every program; a program asks a name, logs it truly, asks the coin at the digest
and is accepted with chance 1. -/
theorem two_oracle_instance (x : X) : (∀ (𝒯 : Two W X Y Pt Val) 𝒵 k, (∀ t w, (𝒯.asks t w).card ≤ k) →
      𝒯.plainFl.Bud 𝒵 (𝒯.q * k) 0 (𝒯.q * k)) ∧
    (toy (Val := Val) x).True' (fun w x' => if x' = x then w.1 else (none : Option Y)) ∧
    (toy (Y := Y) (Val := Val) x).Pr (fun w g => w.1 ≠ none ∧ w.2 = some (g w.1)) = 1 :=
  ⟨fun 𝒯 𝒵 _ => 𝒯.plain_bud 𝒵, toy_works x⟩

end EngineResults
