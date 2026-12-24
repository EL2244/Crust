import Quantum.Proof.WalkChainRuleCut
import Rime.Counted.Proof.Chain.Close
import Rime.Counted.Proof.Chain.Up
import Rime.Counted.Proof.Forgery.LawInj
open Cost Rime.Counted.Library.Programs Rime.Counted.Witness
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Cost.Circuit (keyBits)
variable {x : Caps} {y : Prices} {I' Q' α' I'' Q'' α'' : Type} {R' : Q' → Type} {R'' : Q'' → Type} {E : Library} {δ : ℝ≥0∞}
  {M M' : Reduction} {F β start out next out' next' : ℕ}

abbrev markL (x : Caps) := limited (Shake.marker x.C x.S) Sum.isLeft x.N (noTop x)
abbrev liftL (x : Caps) := (markL x).comp (relabel x.C x.S)
def marking (x : Caps) (κ : Dues) (n : Uses) (q : ℕ) (φ : Fees) : ℕ := n.at x κ φ + q * (φ.β / 8) ^ 2
theorem mark_cert {s q : ℕ} {p e : Price} {n : Uses} (A : MarkerCert x s p e n q) (hN : x.N < 2 ^ 256) :
    ∃ M : Reduction, M.size ≤ s + 400 ∧ ∀ E δ φ κ u, Lends E x φ → Scheme E x κ → x.B + 2 ^ 14 ≤ φ.β → ∃ S, ∀ θ : Ghost x,
      Cert E δ M Sum.isLeft (markL x) (topPort x (p.at φ + marking x κ n q φ + 331)) (onM θ E (midPort x φ) noM) S exact (sized (φ.β - 2 ^ 14))
        exact (sized φ.β) (16 + 300) (fun _ => e.at φ + marking x κ n q φ + u + 6) fun _ => u := by
  obtain ⟨M, z, A⟩ := A
  have h : x.N < 2 ^ 290 := by omega
  refine ⟨M.limited x.N (.num 0), size_limited h z (by decide), fun E δ φ κ u l k b => ?_⟩
  obtain ⟨S, A⟩ := @A E φ l δ nofun _ u h κ k b
  exact ⟨_, fun θ => ((A.capped h (above_top (by unfold marking; omega)) (declines_zero no_top)).at (atop_eq θ _)).more (fun _ => le_rfl) le_rfl
    fun _ => by unfold marking; omega⟩
theorem top_comp {L : Whole x I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {U : Port Q' R'} {e n J' S S' r r' r'' r₁ r₂ r₃ r₄ s s' o} {a : Code}
    (C : Cert E δ M Sum.isLeft L (topPort x F) (onto E U 64 e n) S r₁ r r₂ r' s (fun _ => out) fun _ => next)
    (C' : Cert E δ M' o L' U J' S' r₃ r' r₄ r'' s' (fun _ => out') fun _ => next') (tag : Tagged U o) (ho : out' ≤ next) :
    Cert E δ (M.comp M' Library.Programs.marker a) Sum.isLeft (L.comp L') (topPort x (F + 21)) ((onto E U 64 e n).join J') (twice S S') never r never r'' 0
      (fun _ => out + 12) fun _ => next' :=
  (Cert.comp C.later (C'.later.more (fee := U.fee) (out' := fun _ => next) (fun _ => le_rfl) le_rfl fun _ => ho) (fits_marker tag)
    fun z v s t k hz hc _ => by cases z; exacts [absurd hc.2.1 Bool.false_ne_true, absurd hz Bool.false_ne_true]).later
theorem only_right {Q Z Z₀ γ : Type} {R : Q → Type} {V : Z → Type} {V₀ : Z₀ → Type} {P : Q → Prop} :
    ∀ {p : Prog (Q ⊕ Z) (Two R V) γ}, Only (Sum.elim P fun _ => True) p → Only (Sum.elim P fun _ => True) (right (V₀ := V₀) p)
  | .ret _, _ => trivial | .draw _ _, u => fun b => only_right (u b)
  | .ask (.inl _) _, u | .ask (.inr _) _, u => ⟨u.1, fun r => only_right (u.2 r)⟩
structure Lifted (E : Library) (δ : ℝ≥0∞) (M : Reduction) (ψ : Fees) (S : Ghost x → ℕ → Cost.Rep (liftL x).σ) (F start out next : ℕ) : Prop where
  rest : ∀ θ, Cert E δ M Sum.isLeft (liftL x) (topPort x F) (onM θ E (fullPort θ ψ) (two noM noM)) (S θ) never (sized (ψ.β - 2 ^ 14)) never
    (sized ψ.β) 0 (fun _ => out) fun _ => next
  turn : ∀ θ k s t, S θ k s t → s.2.2.getD 1 = θ.τ
  first : ∀ vk w, seeds x vk w → Sim δ (onM ⟨1, vk⟩ E ((fullPort ⟨1, vk⟩ ψ).only (·.isLeft)) (two noM noM)) (fun u (z : Val × ℕ) g => ∃ k,
    (exact u.1 z.1.fst ∧ S ⟨u.2.2.2.getD 1, vk⟩ k u.2 z.1.snd) ∧ z.2 + g + k ≤ start) ((liftL x).first vk) (run E M.first w)
theorem lift_cert {s s' q : ℕ} {p e e' : Price} {p' : Rates} {n n' n₀ : Uses} (A : MarkerCert x s p e n q) (B : RelabelCert x s' p' e' n' n₀)
    (hN : x.N < 2 ^ 256) : ∃ M : Reduction, M.size ≤ s + 3 * s' + 500 ∧ ∀ E δ φ ψ κ u, Lends E x φ → Lends E x ψ → Scheme E x κ →
      x.B + 2 ^ 14 ≤ ψ.β → Raised 0 (signing (p'.at ψ) (n'.at x κ ψ)) φ → ∃ S, Lifted (x := x) E δ M ψ S (p.at φ + marking x κ n q φ + 331 + 21)
        (e'.at ψ + n₀.at x κ ψ + 328) (e.at φ + marking x κ n q φ + 34 + u) u := by
  obtain ⟨M₁, z₁, A⟩ := mark_cert A hN
  obtain ⟨M₂, z₂, B⟩ := B
  refine ⟨Library.Programs.below M₁ M₂, (size_below ..).trans (by omega), fun E δ φ ψ κ u l l' k b r => ?_⟩
  have hβ : φ.β = ψ.β := r.β
  obtain ⟨S₂, B, B₁, B₂⟩ := @B E ψ l' δ nofun 0 u (by norm_num) κ k
  obtain ⟨S₁, A⟩ := A E δ φ κ (u + 16) l k (hβ ▸ b)
  rw [hβ] at A
  refine ⟨fun θ => twice S₁ (S₂ θ), fun θ => ((top_comp (A θ) (((B θ).above r.onMid).at (atop_eq θ _)) port_tagged le_rfl).at
    (join_onM ..)).more (fun _ => le_rfl) le_rfl fun _ => by omega, fun θ k s t ⟨_, _, _, _, h⟩ => B₁ _ _ _ _ h, fun vk w hw => ?_⟩
  have := Sim.at (join_onM ⟨1, vk⟩ (midPort x φ) (fullPort ⟨1, vk⟩ ψ) noM noM) (first_comp (M := M₁) (mark := Library.Programs.marker) (a := .num 0) (s := 316)
    (s' := e'.at ψ + n₀.at x κ ψ) (L := markL x) (L' := relabel x.C x.S)
    (P' := fun u a k => exact u.1 a.fst ∧ S₂ ⟨u.2.2.getD 1, vk⟩ k u.2 a.snd)
    (P := fun u a k => exact u.1 a.fst ∧ twice S₁ (S₂ ⟨u.2.2.2.getD 1, vk⟩) k u.2 a.snd)
    (Sim.at (atop_eq _ _) ((B₂ vk w hw).mono fun _ _ _ ⟨a, b, c⟩ => ⟨0, ⟨a, b⟩, c⟩)) fun u a k h =>
    ⟨(onM ⟨1, vk⟩ E (midPort x φ) noM).only fun _ => False, fun k' s t => k' = k ∧ s = u.2 ∧ t = a.snd, Hosts.none, ⟨rfl, rfl, rfl⟩,
      (((A _).first u.1 _ h.1).only trivial).mono (by
        rintro b z g ⟨c, k₁, d, f⟩
        refine ⟨k₁, f, ?_⟩
        rintro _ _ _ ⟨rfl, rfl, rfl⟩
        exact ⟨c, k₁, _, rfl, d, h.2⟩)⟩)
  have only : Only (Sum.elim (·.isLeft) fun _ => True) ((liftL x).first vk) := by
    refine Only.bind (fun _ => ?_) (only_right (Only.bind (fun _ => ?_) (Only.via (fun _ => ?_) _)))
    exacts [trivial, trivial, ⟨rfl, fun _ => trivial⟩]
  refine ((this.only only).port le_rfl ?_).mono
    fun _ _ _ ⟨k, a, b⟩ => ⟨k, a, by omega⟩
  rintro (z | z) u h
  exacts [⟨⟨h.1, h.2⟩, rfl, fun _ _ => id⟩, ⟨h.1, rfl, fun _ _ => id⟩]
theorem keys_size (row : x.ρ ∈ Rime.rows) (vk : Keys x.ρ x.W) : (code vk).size ≤ 2 ^ 24 := by
  have := parties_le row
  refine (Cost.Met.fun_size (n := x.ρ.n) (b := 20741) vk fun j => option_size _ fun a _ => (b_size (n := 2592) a).le).trans ?_
  omega

variable [Cost.Data I'] [Cost.Data Q'] [∀ z, Cost.Data (R' z)] [Cost.Data α'] [Nonempty α'] {i : ℕ} {c c' : ℕ → ℕ}
def More (c' c : ℕ → ℕ) : Prop := c' 3 ≤ c 3 ∧ ∀ j < 2, c' (46 + 4 * j) + 12 ≤ c (46 + 4 * j) ∧ (∀ i < 3, c' (47 + 4 * j + i) ≤ c (47 + 4 * j + i)) ∧
  1 ≤ c' (47 + 4 * j) ∧ c (64 + 80 * j) = 0 ∧ c' (66 + 80 * j) + 12 ≤ c (66 + 80 * j) ∧ ∀ i < 76, i ≠ 6 → c' (60 + 80 * j + i) = c (60 + 80 * j + i)
instance : Decidable (More c' c) := by unfold More; infer_instance
theorem More.steps (h : More c' c) {j : ℕ} (hj : j < 2) (ℓ : ℕ) : Counted.steps y c' j ℓ + 12 ≤ Counted.steps y c j ℓ := by
  obtain ⟨a, b, -⟩ := h.2 j hj
  have b₀ := Nat.mul_le_mul_right ℓ (b 0 (by omega)); have b₁ := b 1 (by omega); have b₂ := Nat.mul_le_mul_right (ℓ / 1088) (b 2 (by omega))
  have := Nat.mul_le_mul_left y.g (Nat.add_le_add b₁ b₂)
  rw [show 47 + 4 * j + 1 = 48 + 4 * j by omega, show 47 + 4 * j + 2 = 49 + 4 * j by omega] at this
  simp only [Counted.steps, Nat.add_zero] at *; omega
theorem More.units (h : More c' c) {j : ℕ} (hj : j < 2) (a g w p : ℕ) : Counted.units c' a g j w p + 12 ≤ Counted.units c a g j w p := by
  obtain ⟨-, -, -, z, s, e⟩ := h.2 j hj
  have z' : c (60 + 80 * j + 4) = 0 := by rw [← z]; congr 1; omega
  have s' : c' (60 + 80 * j + 6) + 12 ≤ c (60 + 80 * j + 6) := by rw [show 60 + 80 * j + 6 = 66 + 80 * j by omega]; exact s
  simp (disch := omega) only [Counted.units, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.reduceAdd, e, z', Nat.not_lt_zero, if_false]
  omega
end Rime.Counted
