import QuantumEngine.NameLayerDepth
/-! Name queries in layers: lookup_commutator_width, lookup_commutator_lists, name_repeat_layers, label_drift_layers, sound_bound_layers and the whole statement.  N = card Y.
Definitions used: Tr.Lists, Tr.Wt, Wide, comp, pure, allM, real, Pr, True', Fl, Bud, tot, σ, Reading.Lists, Reading.Res,
resW, UseW, SealW, kapW, boundW, FullW, Tr.Dep, Two.wide, oneR. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
section
variable {W X Y Pt Val Pl Lab : Type} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val] [Fintype Lab]
variable (𝒯 : Wide W X Y Pt Val) {pl : X → Pl} {Γ : ℕ} (R : Reading pl Y Pt Val Lab Γ)
/-- The steps of the compressed run; on the address set s a name layer swaps the cells of s only; W with the coin
cells has the law of the real run. -/
theorem wide_exact (t : ℕ) (s : Finset X) (p : W → (Pt → Val) → Prop) : 𝒯.comp.O t = 𝒯.O t ∧ 𝒯.comp.U 0 = 𝒯.V 0 ∧
    𝒯.comp.U (t + 1) = 𝒯.V (t + 1) * (Call univ * 𝒯.N t * Call univ) ∧
    (Call univ * 𝒯.N t * Call univ * (pj fun b => 𝒯.nad t b.1.1 = s) = Call s * 𝒯.N t * Call s * pj fun b => 𝒯.nad t b.1.1 = s) ∧
    ‖pj (fun b => p b.1.1 b.2) 𝒯.comp.φ‖ ^ 2 = 𝒯.Pr p := ⟨rfl, rfl, 𝒯.comp_U t, 𝒯.block t s, 𝒯.comp_pr p⟩
section near
variable (z : Pt) (t : ℕ) {O' : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val} (e : O' = Call univ * 𝒯.N t * Call univ)
  (v : S2 W X Y Pt Val)
include e
/-- The bound 16 k² p. -/
theorem lookup_commutator_width : ∑ l, ‖pj (fun b => R.val z b = l) (O' v) - O' (pj (fun b => R.val z b = l) v)‖ ^ 2
    ≤ 16 * 𝒯.wd t ^ 2 * (Γ / Fintype.card Y) * ‖v‖ ^ 2 := by
  have := (R.near1 𝒯 z t).2 v
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← e] at this
  exact this.trans_eq (by ring)
/-- With weights: 40 Λ k / N. -/
theorem lookup_commutator_lists {lam : Pl → ℝ} {Λ : ℝ} (h : R.Lists lam Λ) :
    ∑ l, ‖pj (fun b => R.val z b = l) (O' v) - O' (pj (fun b => R.val z b = l) v)‖ ^ 2
      ≤ 40 * Λ * 𝒯.wd t / Fintype.card Y * ‖v‖ ^ 2 := by
  have := (h.near 𝒯 z t).2 v
  have Λ0 := (h.wt z (Classical.arbitrary _)).nonneg h.pos
  rw [mul_pow, Real.sq_sqrt (by positivity), ← e] at this
  exact this.trans_eq (by ring)
end near
/-- Two cases.  At most L lookups give Λ = LΓ.  If places outside sh are asked once, by at most L
lookups, and at most L₂ lookups ask places in sh, then Λ = L + L₂Γ, which is below (√L + √(L₂Γ))². -/
theorem lookup_commutator_cases (Γ0 : 0 < Γ) (ls : ∀ z g, (R.rd z g).Lists) (L L₂ : ℕ) (sh : Pl → Prop) :
    ((∀ z g, (R.rd z g).Dep (fun _ => True) 0 L) → R.Lists (fun _ => Γ) (L * Γ)) ∧
    ((∀ z g, (R.rd z g).Dep sh L L₂) → (∀ z g D π, ¬ sh π → (R.rd z g).count (lk pl D) π ≤ 1) →
      R.Lists (fun π => if sh π then Γ else 1) (L + L₂ * Γ)) :=
  ⟨fun h => ⟨fun _ => by positivity, ls, fun z g => by simpa using (h z g).wt (a := 0) le_rfl (Nat.cast_nonneg Γ),
      fun z g D π => by exact_mod_cast R.few z g D π⟩,
    fun h k => ⟨fun _ => by split_ifs <;> positivity, ls,
      fun z g => by simpa using (h z g).wt (a := 1) one_pos.le (Nat.cast_nonneg Γ), fun z g D π => by
        split_ifs with c
        exacts [by exact_mod_cast R.few z g D π, by exact_mod_cast k z g D π c]⟩⟩
/-- In the widths of the name layers.  Widths 2k_s give σ² = 2σ_s², tot = 2Q, k = 2Q: (4Q + 64σ_s²Q)/N. -/
theorem name_repeat_layers (pl : X → Pl) (log : W → DB X Y) {k : ℝ}
    (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log) :
    ‖pj (fun b => Rep b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q / Fintype.card Y ∧
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) 𝒯.comp.φ‖ ^ 2 ≤ (2 * k + 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q) / Fintype.card Y :=
  ⟨𝒯.rep, 𝒯.record' pl log hk tr⟩
variable {𝒯} {d q qc Q : ℕ} (f : 𝒯.Fl d)
/-- res = ρ m / N with ρ = 16 Γ tot² or 40 Λ σ², m = min(1, 2√p + p) Q. -/
theorem label_drift_layers {rb e g p ρ : ℝ} (hρ : R.Res 𝒯 ρ) (hr : 0 < qc + rb) (hg : 0 < g) (e0 : 0 ≤ e) {𝒵 : Finset Pt}
    (B : f.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → B2 W X Y Pt Val → Prop) (shows : Pt → W × DB X Y → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l)
    {τ w : Pt → Lab → ℝ} {cb : ℝ} (t0 : ∀ z l, 0 < τ z l) (w0 : ∀ z l, 0 ≤ w z l) (w1 : ∀ z l, w z l ≤ cb) (c0 : 0 ≤ cb)
    (he : ∀ z l, w z l * (τ z l * QuantumRewinding.dens (ok z) l) ≤ e) :
    ∑ z ∈ 𝒵, ∑ l, w z l * ev ((LayerBudget.fw f.flags hr hg z).filt (pj fun b => acc z l b ∧ shows z b.1) (cell z (avg (ok z l)))
      (τ z l)) (pj (fun b => R.val z b = l) 𝒯.comp.φ)
      ≤ e * (2 * d * g + √(qc + rb)) ^ 2 + cb * (ρ / Fintype.card Y * (min 1 (2 * √p + p) * Q)) := by
  obtain ⟨c, Λ, el, hc⟩ := hρ.labels
  rw [← el]
  refine (Λ.forks f.flags hr hg e0 B.bud hq ok hok ok0 h0 p0 hp acc shows hshow hz t0 w0 w1 c0 he).trans ?_
  gcongr
/-- sound_bound for programs with name layers. -/
theorem sound_bound_layers {rb ϵ k g p ρ : ℝ} (hρ : R.Res 𝒯 ρ) (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : f.Bud 𝒵 q qc Q)
    (hq : q ≤ d * g ^ 2) (shows : Pt → W → Prop) (hshow : ∀ w, ((𝒵.filter fun z => shows z w).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val)
    (log : W → DB X Y) (hk : ∀ w, ((univ.filter fun x => log w x ≠ none).card : ℝ) ≤ k) (tr : 𝒯.True' log)
    (acc : W → (Pt → Val) → Prop) (good : B2 W X Y Pt Val → Prop)
    (RB : ∀ b, acc b.1.1 b.2 → Cons pl (log b.1.1) b.1.2 →
      (∀ z ∈ 𝒵, shows z b.1.1 → b.2 z ∉ Bad z (R.val z b)) → good b) :
    𝒯.Pr acc - ‖pj (fun b => acc b.1.1 b.2 ∧ Cons pl (log b.1.1) b.1.2 ∧ good b) 𝒯.comp.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √(ρ * (min 1 (2 * √p + p) * Q) / Fintype.card Y)) ^ 2
        + (2 * k + 16 * 𝒯.σ ^ 2 * 𝒯.tot 𝒯.q) / Fintype.card Y :=
  kappaW R f hρ hr hg hϵ B hq shows hshow ok0 ne p0 hp Bad sub hB log hk tr acc good RB
/-- Non-vacuity: programs with single name queries are programs with layers, with the same real run; flags exist;
a reading that lists its answer exists. -/
theorem name_layer_instance (𝒯 : Two W X Y Pt Val) (π : Pl) (y : Y) : 𝒯.wide.real = 𝒯.real ∧ Nonempty (𝒯.wide.Fl 𝒯.q) ∧
    (oneR (Pt := Pt) (Val := Val) pl π y).Lists (fun _ => 1) 1 :=
  ⟨𝒯.wide_real, ⟨𝒯.wide.plainFl⟩, fun _ => one_pos, fun _ _ => ⟨fun _ => trivial, fun _ _ _ _ e => e⟩,
    fun _ _ _ => (sub_self (1 : ℝ)).ge, fun z g D π' => by exact_mod_cast (oneR pl π y).few z g D π'⟩
end

variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key]
variable {π : Key → ℝ} {𝒯 : Key → Wide W X Y Pt (Vl K k Rs)} {pl : X → Pl}
/-- win_bound_case for programs with coin layers and name layers. -/
theorem whole_layers (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1)
    {Γ : ℕ} {β : Bg} {ρ s' ϵ Sh : ℝ} (S : ∀ κ, SealW (𝒯 κ) pl Γ β) (hS : ∀ κ, (S κ).Ok ρ s' ϵ)
    {ι : Type} (s : Finset ι) (ν : ι → QueryEngine.Num) (ρ' : ι → ℝ) (U : ∀ i κ, UseW (𝒯 κ) pl (ν i).Γ (ν i).β)
    (Θ bad : ∀ i κ, (U i κ).M.U → Prop) (h : ∀ i ∈ s, FullW π (ν i) (ρ' i) (U i) (Θ i) (bad i))
    (win : Key → W → (Pt → Vl K k Rs) → Prop)
    (wa : ∀ κ w g, win κ w g → (S κ).acc w g) (short : Key → B2 W X Y Pt (Vl K k Rs) → Prop)
    (hs : ∑ κ, π κ * ‖pj (short κ) (𝒯 κ).comp.φ‖ ^ 2 ≤ Sh)
    (force : ∀ κ b, win κ b.1.1 b.2 → (S κ).Pi b → ¬ short κ b → ∃ i ∈ s, ∃ u, Θ i κ u ∧ (U i κ).M.occ u b) :
    ∑ κ, π κ * (𝒯 κ).Pr (win κ) ≤ Sh + kapW β ρ s' (Fintype.card Y) ϵ + ∑ i ∈ s, (ν i).boundW (ρ' i) (Fintype.card Y) :=
  topW π0 π1 S hS s ν ρ' U Θ bad h win wa short hs force

end EngineResults
