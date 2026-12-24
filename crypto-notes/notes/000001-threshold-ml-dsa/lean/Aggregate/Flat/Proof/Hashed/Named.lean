import Aggregate.Circuit.Proof.Chi.RingInst
import Aggregate.Circuit.Proof.Chi.Row
import Aggregate.Circuit.Statement.Bits
import Aggregate.Flat.Statement.Prover
import Aggregate.Outer.Proof.Named
open Aggregate.Iop.Compile

/-! # An honest prover for a named list -/

noncomputable section
namespace Aggregate.Hashed
open Classical Common Function Aggregate.Outer
open scoped ENNReal

theorem serve_copy {C C' V α : Type} [Fintype V] [Nonempty V] {φ : C → C'} (hφ : Injective φ) {c₀ : C'} (h0 : ∀ c, φ c ≠ c₀)
    (p : Prog C (fun _ => V) α) (D : C' → Option V) (F : α × (C' → Option V) → ℝ≥0∞) (G : α × (C → Option V) → ℝ≥0∞)
    (h : ∀ a D', D' c₀ = D c₀ → F (a, D') = G (a, D' ∘ φ)) :
    wp ((p.via fun c => call (R := fun _ => V) (φ c)).serve (fun c log => keeps (fun _ => unif V) (.inr c) log) D) F =
      wp (p.serve (fun c log => keeps (fun _ => unif V) (.inr c) log) (D ∘ φ)) G := by
  induction p generalizing D with
  | ret a => exact h a D rfl
  | draw μ k ih => exact tsum_congr fun b => congrArg _ (ih b D h)
  | ask c k ih =>
    rw [show (Prog.ask c k).via (fun c => call (R := fun _ => V) (φ c)) =
      .ask (φ c) fun v => (k v).via fun c => call (R := fun _ => V) (φ c) from rfl]
    simp only [serve_ask, keeps, comp]
    cases hc : D (φ c) with
    | some v => exact ih v D h
    | none =>
      refine tsum_congr fun v => congrArg _ ?_
      have e : update D (φ c) (some v) ∘ φ = update (D ∘ φ) c (some v) := update_comp_eq_of_injective _ hφ _ _
      exact (ih v _ fun a D' e' => h a D' (e'.trans (update_of_ne (h0 c).symm _ _))).trans (by rw [e]; rfl)

theorem completes_named {T : Sorts} {I Stmt : Type} [Fintype T.Val] [Nonempty T.Val]
    (X : Check T Stmt)
    (names : Stmt → T.Keys) (key : T.Val → I) {x n ε} (h : Completes (X.keyed key).system x n ε) :
    Completes (X.named names key).system x (n + 1) ε := by
  obtain ⟨P, h1, h2⟩ := h
  refine ⟨.ask (none, .keys (none, names x)) fun v => P.via fun c => call (copyCell (key v) c),
    ⟨Nat.le_add_left _ _, fun _ => calls_via _ h1⟩, h2.trans_eq ?_⟩
  let o {C : Type} (c : C) (log : C → Option T.Val) : Closed _ := keeps (fun _ => unif T.Val) (.inr c) log
  let c₀ : Option I × Cell (Named T I) := (none, .keys (none, names x))
  have one (v L) (l1 : L c₀ = some v) (l2 : ∀ c, L (copyCell (key v) c) = none) :
      wp ((P.via fun c => call (copyCell (key v) c)).serve o L)
      (fun r => wp (((X.named names key).verify x r.1).serve o r.2) fun a => ind a.1) =
      wp (P.serve o fun _ => none) fun r => wp (((X.keyed key).verify x r.1).serve o r.2) fun a => ind a.1 := by
    refine (serve_copy (copy_injective (key v)) (copy_ne _ (names x)) P _ _ _ fun π D e => ?_).trans
      (congrArg (fun D => wp (P.serve o D) _) (funext l2))
    replace e := e.trans l1
    refine Eq.trans ?_ (serve_copy (copy_injective (key v)) (copy_ne _ (names x)) _ D (fun a => ind a.1) _ fun _ _ _ => rfl)
    rw [← under_verify, serve_ask]
    simp only [o, keeps, e]
    rfl
  simp only [chance_eq, bind_eq, wp_bind, pure_eq, wp_ret]
  refine congrArg _ (Eq.symm (Eq.trans (b := ∑' v, unif T.Val v * _) (tsum_congr fun v => congrArg _
    (one v _ (by simp [c₀]) fun c => by simp [copy_ne])) (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl)))

end Aggregate.Hashed
