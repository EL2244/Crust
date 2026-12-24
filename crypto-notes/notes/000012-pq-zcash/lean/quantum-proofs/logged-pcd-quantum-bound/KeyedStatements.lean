import MainStatements
import QuantumRewinding.KeyMean
import QuantumRewinding.ThreeRoundErrors
/-! The extraction bound averaged over keys, and the round-by-round bound for one slot. -/
open Finset QuantumRewinding Polynomial
noncomputable section
namespace LoggedPcdResults
set_option synthInstance.maxSize 1024

/-- The extraction bound with a key x of distribution π: model, adversary and programs depend on x, while r, d, ℓ̄, J and α do not.
Advantages are absolute values of means. -/
theorem main_extraction_keyed {κ : Type} [Fintype κ] (π : κ → ℝ) (π0 : ∀ x, 0 ≤ π x) (M : κ → Data) [∀ x, Fintype (M x).Msg]
    (h : ∀ x, (M x).Hyp) (𝒜 : ∀ x, Adv (M x).A (M x).Pt (M x).Val) (hr : ∀ x, 0 < (M x).rb) (P : ∀ x, Par (M x))
    (hP : ∀ x, ((P x).on (𝒜 x) (hr x)).Hyp) (s : ∀ x, ((P x).on (𝒜 x) (hr x)).Sites) (Φ : ∀ x, FP (M x))
    (hΦ : ∀ x, (Φ x).Hyp (P x).ν) (t : ∀ x, Tree (M x)) (ht : ∀ x, (t x).Hyp) {r d J lb : ℕ} {α : ℝ} (α0 : 0 ≤ α)
    (same : ∀ x, (M x).r = r ∧ (M x).d = d ∧ (Φ x).Jmax = J ∧ (t x).lb = lb ∧ 1 + (P x).εh / (P x).τ0 = α)
    {Cdg Ctr Cnm Xdg Xtr : ℝ} (tr0 : 0 ≤ Ctr)
    (dg : ∀ i < r, ∀ j < J, |∑ x, π x * (Par.fillG (hP x) (h x) (Φ x) (t x) i j 0).diff (𝒜 x).φ| ≤ Cdg)
    (tr : ∀ j < J, ∀ l < lb, |∑ x, π x * (Par.fillG (hP x) (h x) (Φ x) (t x) 0 j (l + 1)).diff (𝒜 x).φ| ≤ Ctr)
    (n0 : |∑ x, π x * ((P x).on (𝒜 x) (hr x)).nameG.diff (𝒜 x).φ| ≤ Cnm)
    (n1 : |∑ x, π x * ((P x).on (𝒜 x) (hr x)).nameG1.diff (𝒜 x).φ| ≤ Cnm)
    (n2 : |∑ x, π x * ((P x).on (𝒜 x) (hr x)).nameG2.diff (𝒜 x).φ| ≤ Cnm)
    (c1 : ∑ x, π x * (Par.finder (hP x) (h x) (Φ x)).pr (Par.coll (t x) (M x).hdg 0) (𝒜 x).φ ≤ Xdg)
    (c2 : ∑ x, π x * (Par.finder (hP x) (h x) (Φ x)).pr
      (fun o => ∃ l < (t x).lb, Par.coll (t x) (t x).htr (l + 1) o) (𝒜 x).φ ≤ Xtr) :
    ∑ x, π x * failure (hP x) (h x) (Φ x) (𝒜 x).φ
      ≤ ∑ x, π x * (1.03 * (2 * (𝒜 x).q + √(M x).rb) ^ 2 * ((P x).εh + 2 * (P x).τ0) + (Φ x).ζ
          + (M x).d * ((3 / 4) ^ (P x).C + 2 / (Fintype.card (M x).K - 2) + (Φ x).ζ'))
        + (d + 1) * Hash J r lb (3 + r * α) Cdg Ctr Cnm Xdg Xtr :=
  mean_bound π π0 α0 tr0 (g := fun x i j l => (Par.fillG (hP x) (h x) (Φ x) (t x) i j l).diff (𝒜 x).φ) (fun x => by
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same x
    exact Par.main_extraction_signed (hP x) (h x) (hΦ x) (ht x) (𝒜 x).φ_norm (Par.forks_on (h x) (𝒜 x) (hr x) (hP x).τ0 (s x)))
    dg tr n0 n1 n2 c1 c2

open Classical in
/-- The round errors for one slot.  D is the data (R, ports) that fix the constants.
B₁ has at most (k₁ − 1)ℓ ≤ k₁ℓ elements of K, B₂ has density at most 1/|K| and B₃ at most (5/8)^k₂.  In a good pair the
wires W*, a function of f, ρ₁ and m₂, meet all constraints and y = ⟨a, Ω*⟩.  Honest provers pass. -/
theorem slotRoundBound {K Pos Lin Trp Dat : Type} [Field K] [Fintype K] [Fintype Pos] [Fintype Lin] [Fintype Trp] {k0 k1 k : ℕ}
    (L : Lig K Pos Lin Trp Dat k0 k1 k) (k2 : ℕ) :
    (∀ f, (L.B1 f).card ≤ (k1 - 1) * (8 * k0)) ∧
    (∀ D f ρ m, (L.B2 D f ρ m).card * Fintype.card K ≤ Fintype.card (Lin ⊕ Trp × Fin k0 → K)) ∧
    (∀ f ρ m a a' g g', ((L.B3 k2 f ρ m a a' g g').card : ℝ) ≤ (5 / 8) ^ k2 * Fintype.card (Fin k2 → Pos)) ∧
    (∀ D f ρ (m : K[X]) a a' (g g' : K[X]) y (q : Fin k2 → Pos), ρ ∉ L.B1 f → a' ∉ L.B2 D f ρ m →
      q ∉ L.B3 k2 f ρ m a a' g g' → m.degree < k0 → g.degree < (3 * k0 : ℕ) → g'.degree < (3 * k0 : ℕ) →
      ∑ s, g.eval (L.σ s) = L.nv D a' → ∑ s, g'.eval (L.σ s) = y → (∀ j, L.fit f ρ m a a' g g' (q j)) →
      L.res D (L.W f ρ m) = 0 ∧ y = a ⬝ᵥ fun n => L.W f ρ m (L.loc n).1 (L.loc n).2) ∧
    ∀ D w, L.res D w = 0 → ∀ ρ, ∃ m : K[X], m.degree < k0 ∧ ∀ a a', ∃ g g' : K[X], g.degree < (3 * k0 : ℕ) ∧
      g'.degree < (3 * k0 : ℕ) ∧ ∑ s, g.eval (L.σ s) = L.nv D a' ∧
      ∑ s, g'.eval (L.σ s) = a ⬝ᵥ (fun n => w (L.loc n).1 (L.loc n).2) ∧
      ∀ p, L.fit (fun p i => (L.ip (w i)).eval (L.θ p)) ρ m a a' g g' p :=
  ⟨L.B1_card, L.B2_card, L.B3_card k2, fun _ _ _ _ _ _ _ _ _ _ => L.good, fun _ _ => L.complete⟩

open Classical in
/-- Correlated agreement over curves within half the distance (ePrint 2020/654, Theorem 6.1).  Position x holds a polynomial
u x of degree at most l.  If more than l·n of the words u(ρ) are within e of a polynomial P ρ of degree below k, and
k + 2e ≤ n, then all coefficients of u are codewords outside one set of at most e positions. -/
theorem curve_agreement {K Pos : Type} [Field K] [Fintype Pos] {θ : Pos → K} (hθ : Function.Injective θ) {u : Pos → K[X]}
    {k l e : ℕ} (hu : ∀ x, (u x).natDegree ≤ l) (k0 : 0 < k) (n : k + 2 * e ≤ Fintype.card Pos) {S : Finset K}
    (hS : l * Fintype.card Pos < S.card) {P : K → K[X]}
    (h : ∀ ρ ∈ S, (P ρ).degree < k ∧ (univ.filter fun x => (P ρ).eval (θ x) ≠ (u x).eval ρ).card ≤ e) :
    ∃ W : Finset Pos, W.card ≤ e ∧ ∃ v : ℕ → K[X], (∀ i, (v i).degree < k) ∧
      ∀ x ∉ W, ∀ i, (v i).eval (θ x) = (u x).coeff i := CurveAgreement.curve hθ hu k0 n hS h

end LoggedPcdResults
