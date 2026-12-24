import Aggregate.Flat.Proof.Grind
import Aggregate.Outer.Proof.Opening.Complete
open Aggregate.Iop

/-! # Survival run by run: tools

`SurvBy R ks p` says that some prover ends on a claim in `R`, and passes run `i` of draws with chance at least `ks[i]`.
Under a nonce of grinding value `g` that chance gains the factor `pass g`.
-/

noncomputable section
namespace Aggregate.Hashed
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Flat
open scoped ENNReal

variable {S T : Type} {R : S → Prop}

theorem sv_ret {s : S} (h : R s) : SurvBy R [] (ret s) := ⟨rfl, h⟩
theorem sv_send {M : Type} {k : M → Prot S} {ks : List ℚ} (m : M) (h : SurvBy R ks (k m)) :
    SurvBy R ks (Prot.send M k) := ⟨m, h⟩
theorem sv_check {b : Prop} [Decidable b] {k : Prot S} {ks : List ℚ} (hb : b) (h : SurvBy R ks k) :
    SurvBy R ks (check b k) := by rw [check, if_pos hb]; exact h

theorem sv_bind {R' : T → Prop} {q : S → Prot T} {ks' : List ℚ} (hq : ∀ s, R s → SurvBy R' ks' (q s)) :
    ∀ {p : Prot S} {ks : List ℚ}, SurvBy R ks p → SurvBy R' (ks ++ ks') (p.bind q)
  | .done none, _, h => h.elim
  | .done (some s), ks, h => by obtain ⟨rfl, hs⟩ := h; exact hq s hs
  | .send _ k, ks, h => by obtain ⟨m, hm⟩ := h; exact ⟨m, sv_bind hq hm⟩
  | .chal _ μ k, [], h => h.elim
  | .chal _ μ k, x :: ks, h => le_trans h (MeasureTheory.measure_mono fun c hc => sv_bind hq hc)

theorem sv_map {f : S → T} {R' : T → Prop} (hf : ∀ s, R s → R' (f s)) {p : Prot S} {ks : List ℚ}
    (h : SurvBy R ks p) : SurvBy R' ks (p.map f) := by
  have := sv_bind (q := fun s => ret (f s)) (ks' := []) (fun s hs => sv_ret (hf s hs)) h
  rwa [List.append_nil] at this

/-- Smaller chances and a larger set of claims. -/
theorem sv_mono {R' : S → Prop} (hR : ∀ s, R s → R' s) :
    ∀ {p : Prot S} {ks ks' : List ℚ}, List.Forall₂ (· ≤ ·) ks ks' → SurvBy R ks' p → SurvBy R' ks p
  | .done none, _, _, _, h => h.elim
  | .done (some s), _, _, e, h => by obtain ⟨rfl, hs⟩ := h; cases e; exact ⟨rfl, hR s hs⟩
  | .send _ k, _, _, e, h => by obtain ⟨m, hm⟩ := h; exact ⟨m, sv_mono hR e hm⟩
  | .chal _ μ k, _, [], e, h => h.elim
  | .chal _ μ k, [], _ :: _, e, _ => by cases e
  | .chal _ μ k, x :: ks, x' :: ks', e, h => by
    obtain ⟨hx, e⟩ := List.forall₂_cons.1 e
    exact le_trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hx))
      (le_trans h (MeasureTheory.measure_mono fun c hc => sv_mono hR e hc))

theorem pr_univ {C : Type} (μ : PMF C) : Pr μ Set.univ = 1 := by
  rw [Pr, PMF.toOuterMeasure_apply_eq_one_iff]; exact Set.subset_univ _

/-- A run in which each draw lets the prover go on. -/
theorem sv_draw {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {ks : List ℚ} {x : ℚ} (hx : x ≤ 1)
    (h : ∀ c, SurvBy R ks (k c)) : SurvBy R (x :: ks) (draw C k) := by
  show ENNReal.ofReal x ≤ _
  rw [show {c | SurvBy R ks (k c)} = Set.univ from Set.eq_univ_of_forall h, pr_univ]
  exact ENNReal.ofReal_le_one.2 (by exact_mod_cast hx)

/-- A nonce before a run in which each draw lets the prover go on. -/
theorem sv_ground {C : Type} [Fintype C] [Nonempty C] {g : ℕ} (hg : g % 64 ≤ 56) {k : C → Prot S} {ks : List ℚ}
    (h : ∀ c, SurvBy R ks (k c)) : SurvBy R (Iop.pass g :: ks) (ground g C k) := by
  show ENNReal.ofReal (Iop.pass g) ≤ _
  refine le_trans ?_ (MeasureTheory.measure_mono (s := {c : Word × C | c.1 ∈ {w : Word | passes g w} ∧
    c.2 ∈ Set.univ}) fun c hc => sv_check hc.1 (h c.2))
  have e := pr_tested (PMF.uniformOfFintype C) {w : Word | passes g w} Set.univ
  rw [← unif_prod, pr_univ, mul_one, show Pr (PMF.uniformOfFintype Word) {w : Word | passes g w} = ENNReal.ofReal (Iop.pass g)
    by rw [pr_unif, chance_passes hg]] at e
  exact e.symm.le

/-- A nonce before each run multiplies the chance of each run by that of the nonce. -/
theorem sv_grind {g : ℕ} (hg : g % 64 ≤ 56) :
    ∀ {p : Prot S} {ks : List ℚ}, SurvBy R ks p → SurvBy R (ks.map (Iop.pass g * ·)) (grind g p)
  | .done none, _, h => h.elim
  | .done (some _), ks, h => by obtain ⟨rfl, hs⟩ := h; exact ⟨rfl, hs⟩
  | .send _ k, ks, h => by obtain ⟨m, hm⟩ := h; exact ⟨m, sv_grind hg hm⟩
  | .chal _ μ k, [], h => h.elim
  | .chal C μ k, x :: ks, h => by
    rw [List.map_cons, grind]
    show ENNReal.ofReal ((Iop.pass g * x : ℚ) : ℝ) ≤ Pr ((PMF.uniformOfFintype Word).bind fun w => μ.map (w, ·)) _
    refine le_trans ?_ (MeasureTheory.measure_mono (s := {c : Word × C | c.1 ∈ {w : Word | passes g w} ∧
      c.2 ∈ {c | SurvBy R ks (k c)}}) fun c hc => sv_check hc.1 (sv_grind hg hc.2))
    rw [← Pr, pr_tested, pr_unif, chance_passes hg]
    have hp : (0 : ℝ) ≤ (Iop.pass g : ℚ) := by exact_mod_cast (show 0 ≤ Iop.pass g by unfold Iop.pass; positivity)
    push_cast
    rw [ENNReal.ofReal_mul hp]
    exact mul_le_mul_of_nonneg_left h (zero_le')

/-- No doom at `δ` on a tree with `m` runs on each path gives the chance `δ` for each run. -/
theorem sv_of_nd {δ : ℚ} (h0 : 0 ≤ δ) : ∀ {p : Prot S} {m : ℕ}, ¬ Doomed (ENNReal.ofReal δ) R p → Rounds p m →
    SurvBy R (List.replicate m δ) p
  | .done none, _, h, _ => (h trivial).elim
  | .done (some s), m, h, hr => by
    obtain rfl : m = 0 := hr
    exact ⟨rfl, not_not.1 h⟩
  | .send _ k, m, h, hr => by
    obtain ⟨x, hx⟩ := not_forall.1 h
    exact ⟨x, sv_of_nd h0 hx (hr x)⟩
  | .chal _ μ k, m, h, hr => by
    obtain ⟨hm, hr⟩ := hr
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    show ENNReal.ofReal δ ≤ _
    exact le_trans (not_le.1 h).le (MeasureTheory.measure_mono fun c hc => sv_of_nd h0 hc (hr c))

/-- The chance that the honest prover of category 3, Half and Reg is given for a run: that of its nonce, or
`1 - 2^-64` for a run with no nonce. -/
def oddsQ (g : ℕ) : ℚ := if g = 0 then 1 - 1 / 2 ^ 64 else Iop.pass g

/-- A run whose draws let the prover go on outside a set of chance at most `1 - x`. -/
theorem sv_draw_bad {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {ks : List ℚ} {x : ℚ} (B : Set C)
    (hB : Compressed.chance B ≤ 1 - x) (h : ∀ c, c ∉ B → SurvBy R ks (k c)) : SurvBy R (x :: ks) (draw C k) := by
  show ENNReal.ofReal x ≤ _
  refine le_trans ?_ (MeasureTheory.measure_mono (s := Bᶜ) fun c hc => h c hc)
  rw [← Pr, pr_unif, Complete.chance_compl]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast (by linarith : x ≤ 1 - Compressed.chance B))

end Aggregate.Hashed
