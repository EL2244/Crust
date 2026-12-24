import Ml87.Glaze.Centred.Proof.Service.Tools
-- A copy of `Glaze.Centred.Proof.Service.Late` at the constants of ML-DSA-87.
/-! # The real service may draw each encapsulation when it is asked for -/
noncomputable section
namespace Glaze.Game.Generated.Serves
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open Gyre.Links (dist dist_pure dist_bind dist_map dist_sample dist_each closed_self via_closed closed_serve pr_closed)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {R₀ : ℕ} {α : Type} (C : Finset (Party Γ.ρ))
  (id : Party Γ.ρ → π.sig.PK × π.sig.SK) (kem : Party Γ.ρ → π.kem.EK × π.kem.DK)

/-- Marks the calls for the encapsulation `x`. -/
def isLink (x : Link Γ R₀) : Service Γ π R₀ → Bool | .link y => y = x | _ => false
/-- The client asks for each encapsulation at most once. -/
def Once (B : Client Γ π R₀) : Prop := ∀ keys x, Law.Calls (isLink x) (B keys) 1
/-- The real service on given keys, where `link` gives the encapsulations. -/
def plain (link : Link Γ R₀ → Prog Empty Nil (Capsule π)) : (x : Service Γ π R₀) → Prog Empty Nil x.Reply
  | .sign i m => if i ∈ C then pure none else π.sig.sign (id i).2 m
  | .verify i m s => pure (i ∉ C ∧ π.checks (id i).1 m s)
  | .link x => link x
  | .decaps l c => pure (if l ∈ C then 0 else π.opens (kem l).2 c)
/-- The real service that encapsulates at each call. -/
def late : (x : Service Γ π R₀) → Prog Empty Nil x.Reply := plain C id kem fun x => π.kem.encaps (kem x.2.2).1

theorem serving_plain (z : Stock Γ π R₀) (p : Prog (Service Γ π R₀) Service.Reply α) (b) :
    Prod.fst <$> p.serve (z.serve C False) b =
      p.via (plain C z.id z.kem fun x => pure (z.link x)) := by
  have none' (l c) : z.listed C False l c = none := by simp [Stock.listed]
  induction p using Prog.induction_do generalizing b with
  | hp a => rfl
  | hs β l k ih => simp only [serve_seq, serve_sample, bind_map_left, map_bind, via_bind, via_sample, ih]
  | hc x k ih =>
    simp only [serve_seq, serve_call, map_bind, via_bind, via_call, ih]
    cases x with
    | sign i m => simp only [Stock.serve, serving, plain, closed_self]; split <;> simp
    | verify i m s => simp [Stock.serve, serving, plain]
    | link x => simp [Stock.serve, serving, plain, none']
    | decaps l c => simp only [Stock.serve, serving, plain, none']; split <;> simp
theorem calls_mono {Q : Type} {R : Q → Type} {o : Q → Bool} {p : Prog Q R α} {a b : ℕ} (h : Law.Calls o p a) (l : a ≤ b) : Law.Calls o p b := by
  induction p generalizing a b with
  | ret x => trivial
  | draw q k ih => exact fun x hx => ih x (h x hx) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (Nat.sub_le_sub_right l _)⟩
/-- An encapsulation that is not asked for is not read. -/
theorem unread (L : Link Γ R₀ → Capsule π) (x : Link Γ R₀) (v) {p : Prog (Service Γ π R₀) Service.Reply α} (h : Law.Calls (isLink x) p 0) :
    dist (p.via (plain C id kem fun y => pure (update L x v y))) = dist (p.via (plain C id kem fun y => pure (L y))) := by
  induction p using Prog.induction_do with
  | hp a => rfl
  | hs β l k ih =>
    simp only [via_bind, via_sample, dist_bind, dist_sample]
    exact bind_congr_support _ fun b hb => ih b (h b hb)
  | hc y k ih =>
    simp only [via_bind, via_call, dist_bind, fun r => ih r (calls_mono (h.2 r) (Nat.sub_le ..))]
    cases y with
    | link y =>
      have : y ≠ x := fun e => by simpa [isLink, e] using h.1
      simp only [plain, update_of_ne this]
    | _ => rfl
theorem early_eq_late {p : Prog (Service Γ π R₀) Service.Reply α} (h : ∀ x, Law.Calls (isLink x) p 1) (φ : α → ℝ≥0∞) :
    (mean (dist (across fun x : Link Γ R₀ => π.kem.encaps (kem x.2.2).1)) fun L => mean (dist (p.via (plain C id kem fun y => pure (L y)))) φ) =
      mean (dist (p.via (late C id kem))) φ := by
  induction p using Prog.induction_do with
  | hp a => simp
  | hs β l k ih =>
    simp only [via_bind, via_sample, dist_bind, dist_sample, mean_bind]
    rw [mean_comm]
    exact mean_congr _ fun b hb => ih b fun x => h x b hb
  | hc y k ih =>
    have ih (r) := ih r fun x => calls_mono ((h x).2 r) (Nat.sub_le ..)
    simp only [via_bind, via_call, dist_bind, mean_bind, ← ih]
    cases y with
    | link y =>
      have no (r) : Law.Calls (isLink y) (k r) 0 := by
        have := (h y).2 r
        simp only [isLink, decide_true, Bool.toNat_true, Nat.sub_self] at this; exact this
      rw [mean_across_update _ y]
      simp only [late, plain, dist_pure, mean_pure, update_self, fun L v r => unread C id kem L y v (no r)]
    | _ => simp only [late, plain]; exact mean_comm _ _ _
/-- The chance with the real service, where keys come first and encapsulations late. -/
theorem served_late {B : Client Γ π R₀} (h : Once B) : served C False B = Env.closed.Pr (do
    let id ← each _ fun _ => π.sig.keygen; let kem ← each _ fun _ => π.kem.keygen
    (B fun i => ((id i).1, (kem i).1)).via (late C id kem)) := by
  have pub (id kem L K) : Stock.public (⟨id, kem, L, K⟩ : Stock Γ π R₀) = fun i => ((id i).1, (kem i).1) := rfl
  simp only [pub, served, pr_closed, serving_plain, stock, bind_assoc, pure_bind, dist_bind, mean_bind, dist_sample, mean_const]
  congr 1
  refine congrArg _ (funext fun id => congrArg _ (funext fun kem => ?_))
  exact early_eq_late C id kem (h _) ind

end Glaze.Game.Generated.Serves
