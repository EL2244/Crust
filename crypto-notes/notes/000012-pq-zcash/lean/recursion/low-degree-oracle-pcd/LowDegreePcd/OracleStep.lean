import LowDegreePcd.Transcripts
import LowDegreePcd.GateInstances
/-! The part of an IOP that reads the oracle, as a structure. -/
namespace LowDegreeOracle
open Finset Classical Module
noncomputable section

/-- the f-reading part of an IOP. α messages, C kept coins -/
structure Step (F Φ Y α C Wit Cl : Type*) [Field F] [AddCommGroup Φ] [Module F Φ]
    [AddCommGroup Y] [Module F Y] [Fintype Y] where
  tru : (Φ →ₗ[F] Y) → Cl → Prop
  Tr : (Φ →ₗ[F] Y) → Wit → Prop
  gates : Wit → List (Φ × (Y → Prop))
  δ : ℝ
  gate_den : ∀ c, ∀ g ∈ gates c, P g.2 ≤ δ
  gate_tr : ∀ f c, Tr f c → ∀ g ∈ gates c, g.2 (f g.1)
  name : Pre α C → Pre α C
  name_le : ∀ p, (name p).Le p
  L : ℕ
  Lam : Pre α C → List Wit
  Lam_len : ∀ p, (Lam p).length ≤ L
  Fit : Cl → Pre α C → Wit → Prop
  u : ℕ
  J : Pre α C → Submodule F Φ
  J_dim : ∀ p, finrank F (J p) ≤ u
  Bad : (Φ →ₗ[F] Y) → Pre α C → C → Prop
  Bad_meas : ∀ p f g, Agree (J p) f g → ∀ ρ, Bad f p ρ → Bad g p ρ
  sound : ∀ f z p, tru f z → (∀ q ρ m, (Pre.next q ρ m).Le p → ¬ Bad f q ρ) →
    ∀ c ∈ Lam (name p), Fit z p c → Tr f c

theorem Clean1.prefix {α C : Type*} {B : Pre α C → C → Prop} {p q ρ m} (hl : (Pre.next q ρ m).Le p)
    (h : Clean1 B p) : ¬ B q ρ := by
  induction h with
  | start => cases hl
  | next ρ' m' _ h2 ih => cases hl with
    | refl => exact h2
    | step _ _ l => exact ih l
theorem Clean1.imp {α C : Type*} {B B' : Pre α C → C → Prop} (i : ∀ p ρ, B' p ρ → B p ρ) {p}
    (h : Clean1 B p) : Clean1 B' p := by
  induction h with
  | start => exact .start _
  | next ρ m _ h2 ih => exact .next ρ m ih fun b => h2 (i _ _ b)

section tools
variable {K σ J : Type*} [Field K] [Fintype K] [Fintype J]
theorem P_le_iff {Ω : Type*} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (x : ℝ) :
    P E ≤ x ↔ cnt E ≤ x * Fintype.card Ω :=
  div_le_iff₀ (by exact_mod_cast Fintype.card_pos)

/-- fixing at least s coordinates has density ≤ |K|^-s -/
theorem fix_den (u : J → Prop) (s : ℕ) (hs : s ≤ (univ.filter u).card) (a b : J → K) :
    P (fun y : J → K => ∀ j, u j → a j + y j = b j) ≤ 1 / (Fintype.card K : ℝ) ^ s := by
  have hK : (1:ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  rw [P_le_iff]
  have e : cnt (fun y : J → K => ∀ j, u j → a j + y j = b j)
      = ((Fintype.piFinset fun j => if u j then ({b j - a j} : Finset K) else univ).card : ℝ) := by
    unfold cnt; congr 2; ext y
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun j => ?_
    by_cases h : u j <;> simp [h, eq_sub_iff_add_eq']
  rw [e, Fintype.card_piFinset, Fintype.card_fun, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  simp only [apply_ite Finset.card, card_singleton, card_univ, prod_ite, prod_const, one_pow, one_mul]
  push_cast
  rw [← pow_add]
  refine pow_le_pow_right₀ hK ?_
  have := card_filter_add_card_filter_not (s := univ) u
  rw [card_univ] at this; omega

variable (V : Submodule K (MvPolynomial σ K)) [FiniteDimensional K V] (f0 : J → MvPolynomial σ K)
/-- the polynomial map f0 + f of an abstract oracle -/
def pol (f : Dual K V →ₗ[K] (J → K)) : J → MvPolynomial σ K := pm V f0 ((orc K V J).symm f)
omit [Fintype K] [Fintype J] in
theorem pol_val (f : Dual K V →ₗ[K] (J → K)) (z : σ → K) (j : J) :
    val (pol V f0 f j) z = val (f0 j) z + f (pev V z) j := by
  obtain ⟨v, rfl⟩ := (orc K V J).surjective f
  simp [pol, pm, val, MvPolynomial.aeval_eq_eval]
omit [Fintype K] [Fintype J] in
theorem agr_of {U} {f g : Dual K V →ₗ[K] (J → K)} (h : Agree U f g) :
    Agr V U ((orc K V J).symm f) ((orc K V J).symm g) := fun φ hφ => by simpa using h φ hφ
omit [Fintype K] [Fintype J] in
theorem pol_deg {D : ℕ} (hV : ∀ p ∈ V, p.totalDegree ≤ D) (h0 : ∀ j, (f0 j).totalDegree ≤ D) (f j) :
    (pol V f0 f j).totalDegree ≤ D :=
  (MvPolynomial.totalDegree_add _ _).trans (max_le (h0 j) (hV _ (Subtype.prop _)))
theorem cnt_list {Ω ι κ : Type*} [Fintype Ω] (l : List ι) (s : Finset κ) (B : ι → κ → Ω → Prop) (x : ℝ)
    (hx : 0 ≤ x) (L L' : ℕ) (hl : l.length ≤ L) (hs : s.card ≤ L') (h : ∀ i k, cnt (B i k) ≤ x) :
    cnt (fun ω => ∃ i ∈ l, ∃ k ∈ s, B i k ω) ≤ L * L' * x := by
  refine (cnt_mono (E' := fun ω => ∃ q ∈ l.toFinset ×ˢ s, B q.1 q.2 ω) ?_).trans
    ((cnt_exists _ _ x fun q _ => h q.1 q.2).trans (mul_le_mul_of_nonneg_right ?_ hx))
  · rintro ω ⟨i, hi, k, hk, b⟩; exact ⟨(i, k), by simp [hi, hk], b⟩
  · rw [card_product]; exact_mod_cast Nat.mul_le_mul ((List.toFinset_card_le _).trans hl) hs
theorem cnt_list1 {Ω ι : Type*} [Fintype Ω] (l : List ι) (B : ι → Ω → Prop) (x : ℝ)
    (hx : 0 ≤ x) (L : ℕ) (hl : l.length ≤ L) (h : ∀ i, cnt (B i) ≤ x) :
    cnt (fun ω => ∃ i ∈ l, B i ω) ≤ L * x := by
  simpa using cnt_list l ({()} : Finset Unit) (fun i _ => B i) x hx L 1 hl (by simp) fun i _ => h i
end tools
end
end LowDegreeOracle
