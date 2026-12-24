import MaskShift.DelayedGuess
/-! The main bound for one session. -/
set_option linter.unusedSectionVars false
open Finset
noncomputable section
namespace MaskShift
open Law
variable (F : Type) [Field F] (G G' M Y Y' Mg S C St A Vw Tr O : Type) [AddCommGroup G] [Module F G] [AddCommGroup M] [Module F M] [AddCommGroup Y] [Module F Y]
  [Fintype G] [Fintype G'] [Fintype M] [Fintype Y] [DecidableEq Y] [Fintype Y'] [Fintype Mg] [Fintype S] [Fintype St] [Fintype A]
/-- Client: box (gen, dec on all strings C), family (rho, Lm, Lam), test acc on its view (root, class), the check's public transcript, (rbar, R), (r', R').
    Adversary and system: a1 runs before step3 (state: y, need, out), a2 the next two steps with the client's public coins, a3 the rest. Advice: has, tab, tab', pred. -/
structure Sess where
  gen : Law (Mg × S × G)
  dec : S → C → Y
  ρ : Law G'
  Lm : G' → M →ₗ[F] G
  Λ : M → Y' → Y
  acc : Vw → Tr → G × Y → G' × Y' → Bool
  a1 : Mg → Law St
  vw : St → Vw
  y : St → C
  need : St → Need F G
  out : St → Y → O
  a2 : St → G' × G → Law (Y × Y' × A)
  tr : A → Tr
  a3 : A → Option O → Law Bool
  has : St → Prop
  tab : St → G →ₗ[F] Y
  tab' : St → G' → Y'
  pred : St → G' × G → Y × Y' × A → Bool
variable {F G G' M Y Y' Mg S C St A Vw Tr O}
namespace Sess
variable (P : Sess F G G' M Y Y' Mg S C St A Vw Tr O)
abbrev Ω (G G' M Y Y' Mg S St A : Type) := (Mg × S × G) × St × ((G' × G) × M) × Y × Y' × A
/-- step 3; false: the client that knows only the class -/
def step3 (c : Bool) (σ : St) (r : G) : Law ((G' × G) × M) := if c then P.ρ.bind fun r' => (unif (P.need σ).G0).bind fun f => (unif M).map fun μ =>
  ((r', (P.need σ).f0 + f - r - P.Lm r' μ), μ) else (ideal P.ρ G).map (·, 0)
def run (c : Bool) : Law (Ω G G' M Y Y' Mg S St A) := P.gen.bind fun x => (P.a1 x.1).bind fun σ => (P.step3 c σ x.2.2).bind fun v => (P.a2 σ v.1).map fun z => (x, σ, v, z)
variable (ω : Ω G G' M Y Y' Mg S St A)
def R : Y := ω.2.2.2.1 + P.dec ω.1.2.1 (P.y ω.2.1)
def rb : G := ω.1.2.2 + ω.2.2.1.1.2
def pass : Bool := P.acc (P.vw ω.2.1) (P.tr ω.2.2.2.2.2) (rb ω, P.R ω) (ω.2.2.1.1.1, ω.2.2.2.2.1)
def got : O := P.out ω.2.1 (P.R ω + P.Λ ω.2.2.1.2 ω.2.2.2.2.1)
def want (σ : St) : O := P.out σ (P.tab σ (P.need σ).f0)
def good : Prop := P.R ω = P.tab ω.2.1 (rb ω) ∧ P.pred ω.2.1 ω.2.2.1.1 ω.2.2.2 = true
def view (c : Bool) : Law Bool := (P.run c).bind fun ω => P.a3 ω.2.2.2.2.2 (if P.pass ω then some (if c then P.got ω else P.want ω.2.1) else none)
def Adv : ℝ := |(P.view true).p - (P.view false).p|
def abort (c : Bool) : ℝ := (P.run c).Pr (P.pass · = false)
structure Exact (ν : ℝ) : Prop where
  err : ∀ c, (P.run c).Pr (fun ω => ¬ (P.pass ω = true ↔ P.good ω)) ≤ ν
  pred : ∀ σ v z, P.pred σ v z = true → P.has σ ∧ z.2.1 = P.tab' σ v.1
  fmt : ∀ σ, P.has σ → ∀ r' μ, P.tab σ (P.Lm r' μ) = P.Λ μ (P.tab' σ r')
  out : ∀ σ, P.has σ → ∀ f ∈ (P.need σ).G0, P.out σ (P.tab σ ((P.need σ).f0 + f)) = P.want σ
/-- the process of the proof: it reads a1, a2, a3, need and advice, no secret -/
def late : Late Mg S G St (G' × G) Y (St × (G' × G) × Y × Y' × A) where
  gen := P.gen
  st := P.a1
  name σ v := (P.a2 σ v).map fun z => (z.1 - P.tab σ v.2, σ, v, z)
  fin t b := P.a3 t.2.2.2.2 (if b && P.pred t.1 t.2.1 t.2.2 then some (P.want t.1) else none)
  L σ := real (P.need σ) P.ρ P.Lm
def g (x : Mg × S × G) (σ : St) : Y := P.tab σ x.2.2 - P.dec x.2.1 (P.y σ)
theorem L'_ideal (σ φ) : (P.late.L' σ).E φ = (ideal P.ρ G).E φ := by
  simp only [Late.L', late, E_bind, real, ideal, E_map]
  rw [E_comm]; congr 1; funext r'; rw [E_comm, ← E_const (unif (P.need σ).G0) ((unif G).E _)]; congr 1; funext f
  rw [E_comm, ← E_const (unif M) ((unif G).E _)]; congr 1; funext μ
  simpa only [Equiv.subLeft_apply, sub_right_comm] using unif_equiv (fun d => φ (r', d)) (Equiv.subLeft ((P.need σ).f0 + f - P.Lm r' μ))
theorem step_law (c σ r) (φ : G' × G → ℝ) : (P.step3 c σ r).E (fun v => φ v.1) = (P.late.law c σ r).E φ := by
  cases c
  · simp [step3, Late.law, L'_ideal]
  · simp [step3, Late.law, late, real]
theorem eq_iff : ω.2.2.2.1 - P.tab ω.2.1 ω.2.2.1.1.2 = P.g ω.1 ω.2.1 ↔ P.R ω = P.tab ω.2.1 (rb ω) := by
  rw [g, R, rb, map_add, sub_eq_sub_iff_add_eq_add]
variable {P} {ε l2 ν : ℝ} (X : P.Exact ν)
include X
/-- a bound that holds where good implies the true output holds in the mean -/
theorem Exact.mono (c) {a b : Ω G G' M Y Y' Mg S St A → ℝ} (h : ∀ ω, (c = true → P.good ω → P.has ω.2.1 ∧ P.got ω = P.want ω.2.1) → a ω ≤ b ω) : (P.run c).E a ≤ (P.run c).E b := by
  cases c
  · exact E_mono _ fun ω => h ω nofun
  simp only [run, step3, ite_true, E_bind, E_map]
  refine E_mono _ fun x => E_mono _ fun σ => E_mono _ fun r' => E_mono _ fun f => E_mono _ fun μ => E_mono _ fun z => h _ fun _ k => ?_
  obtain ⟨u, v⟩ := X.pred _ _ _ k.2
  refine ⟨u, ?_⟩
  rw [got, k.1, v, ← X.fmt _ u, ← map_add, ← X.out _ u f f.2]; simp only [rb]; congr 2; abel
theorem true_or_abort : (P.run true).Pr (fun ω => P.pass ω = true ∧ ¬ (P.has ω.2.1 ∧ P.got ω = P.want ω.2.1)) ≤ ν :=
  (X.mono true fun ω h => by
    by_cases q : P.pass ω = true ∧ ¬ (P.has ω.2.1 ∧ P.got ω = P.want ω.2.1)
    · rw [ind_pos q, ind_pos fun k => q.2 (h rfl (k.1 q.1))]
    · rw [ind_neg q]; exact ind_nn _).trans (X.err true)
theorem near (c) : |(P.view c).p - (P.late.bit P.g c).p| ≤ ν := by
  have e : (P.late.bit P.g c).p = (P.run c).E fun ω => (P.late.fin (ω.2.1, ω.2.2.1.1, ω.2.2.2) (ω.2.2.2.1 - P.tab ω.2.1 ω.2.2.1.1.2 = P.g ω.1 ω.2.1)).p := by
    simp only [Late.bit, Late.play, Late.guess, Law.p, run, E_bind, E_map, ← step_law]; simp only [late, E_map]
  have k : ∀ ω, (c = true → P.good ω → P.has ω.2.1 ∧ P.got ω = P.want ω.2.1) → |(P.a3 ω.2.2.2.2.2 (if P.pass ω then some (if c then P.got ω else P.want ω.2.1) else none)).p -
      (P.late.fin (ω.2.1, ω.2.2.1.1, ω.2.2.2) (ω.2.2.2.1 - P.tab ω.2.1 ω.2.2.1.1.2 = P.g ω.1 ω.2.1)).p| ≤ ind (¬ (P.pass ω = true ↔ P.good ω)) := fun ω h => by
    by_cases q : P.pass ω = true ↔ P.good ω
    · simp only [late, eq_iff, Bool.and_eq_true, decide_eq_true_eq, q]
      by_cases w : P.good ω
      · rw [ite_eq_left (q.2 w), ite_eq_left (show _ ∧ _ from w), show (if c then P.got ω else P.want ω.2.1) = P.want ω.2.1 by cases c; rfl; exact (h rfl w).2, sub_self, abs_zero]; exact ind_nn _
      · rw [ite_eq_right (mt q.1 w), ite_eq_right (show ¬ (_ ∧ _) from w), sub_self, abs_zero]; exact ind_nn _
    · rw [ind_pos q]; exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (le_add_of_le_of_nonneg (p_mem _).2 (p_mem _).1), sub_le_iff_le_add.2 (le_add_of_le_of_nonneg (p_mem _).2 (p_mem _).1)⟩
  rw [e, view, Law.p, E_bind, abs_sub_le_iff, ← E_sub, ← E_sub]
  exact ⟨(X.mono c fun ω h => (abs_sub_le_iff.1 (k ω h)).1).trans (X.err c), (X.mono c fun ω h => (abs_sub_le_iff.1 (k ω h)).2).trans (X.err c)⟩
/-- beta is at most the abort rate of the ideal run plus nu -/
theorem beta_le : P.late.beta P.g ≤ P.abort false + ν := by
  have e : P.late.beta P.g = (P.run false).Pr fun ω => ω.2.2.2.1 - P.tab ω.2.1 ω.2.2.1.1.2 ≠ P.g ω.1 ω.2.1 := by
    simp only [Late.beta, Late.guess, Pr, run, E_bind, E_map, ← step_law]; simp only [late, E_map]
  refine e ▸ le_trans ?_ (add_le_add le_rfl (X.err false))
  rw [abort, Pr, Pr, Pr, ← E_add]; refine E_mono _ fun ω => ?_
  simp only [Ne, eq_iff, good]; cases P.pass ω <;> by_cases q : P.R ω = P.tab ω.2.1 (rb ω) <;> simp [q, ind_pos, ind_neg, ind_nn, add_nonneg]
/-- honest server: gamma = t + tau delta and the predicate, always; the box is correct but for ec -/
theorem live {t : St → Y} {ec} (c) (h : ∀ σ v, (P.a2 σ v).Pr (fun z => ¬ (z.1 = t σ + P.tab σ v.2 ∧ P.pred σ v z = true)) = 0)
    (k : P.gen.E (fun x => (P.a1 x.1).Pr fun σ => t σ + P.dec x.2.1 (P.y σ) ≠ P.tab σ x.2.2) ≤ ec) : P.abort c ≤ ec + ν := by
  have : P.abort c ≤ (P.run c).E fun ω => (ind (t ω.2.1 + P.dec ω.1.2.1 (P.y ω.2.1) ≠ P.tab ω.2.1 ω.1.2.2) +
      ind (¬ (ω.2.2.2.1 = t ω.2.1 + P.tab ω.2.1 ω.2.2.1.1.2 ∧ P.pred ω.2.1 ω.2.2.1.1 ω.2.2.2 = true))) + ind (¬ (P.pass ω = true ↔ P.good ω)) := E_mono _ fun ω => by
    by_contra n
    have z : ∀ {p : Prop}, ind (¬ p) < 1 → p := fun h => by_contra fun q => by rw [ind_pos q] at h; exact lt_irrefl _ h
    have m := ind_le (P.pass ω = false)
    generalize ea : ind (t ω.2.1 + _ ≠ _) = a at n; generalize eb : ind (¬ (_ ∧ _)) = b at n; generalize ed : ind (¬ (_ ↔ _)) = d at n
    have : 0 ≤ a := ea ▸ ind_nn _; have : 0 ≤ b := eb ▸ ind_nn _; have : 0 ≤ d := ed ▸ ind_nn _
    have a1 := z (ea.trans_lt (by linarith)); have b1 := z (eb.trans_lt (by linarith)); have d1 := z (ed.trans_lt (by linarith))
    rw [ind_neg (by simp [d1.2 ⟨by rw [R, rb, map_add, b1.1, ← a1]; abel, b1.2⟩])] at n; linarith
  rw [E_add] at this; refine this.trans (add_le_add ?_ (X.err c))
  simp only [Pr] at h k; simp only [run, E_bind, E_map, E_add, h, E_const, add_zero]; exact k
omit X in
theorem sq (m : ∀ σ, Masks (P.need σ) P.ρ P.Lm l2) : P.late.Sq l2 := fun σ φ => by
  simp only [L'_ideal]; exact m σ φ
variable (l0 : 0 ≤ l2) (m : ∀ σ, Masks (P.need σ) P.ρ P.Lm l2) (H2 : Hides P.gen ε P.late.dTwo)
include l0 m H2
/-- The main bound, one session, given the conclusion Masks -/
theorem adv1 (H1 : ∀ c, Hides P.gen ε (P.late.dOne c)) : P.Adv ≤ 2 * ε + √(l2 + 8 * ε) + 2 * ν := by
  have a := Late.late1 P.g l0 (sq m) H1 H2; have b := near X true; have c := near X false
  rw [Adv]; rw [abs_le] at a b c ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
theorem adv2 (H3 : ∀ c, Hides P.gen ε (P.late.dStar c)) : P.Adv ≤ 2 * ε + √(2 * (P.abort false + ν) * (l2 + 8 * ε)) + 2 * ν := by
  have a := Late.late2 P.g l0 (sq m) H2 H3; have b := near X true; have c := near X false
  have e : 0 ≤ ε := (abs_nonneg _).trans H2
  have d := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (beta_le X) zero_le_two) (show 0 ≤ l2 + 8 * ε by linarith))
  rw [Adv]; rw [abs_le] at a b c ⊢; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
end Sess
end MaskShift
#print axioms MaskShift.Sess.adv1
#print axioms MaskShift.Sess.adv2
#print axioms MaskShift.Sess.live
#print axioms MaskShift.Sess.true_or_abort
