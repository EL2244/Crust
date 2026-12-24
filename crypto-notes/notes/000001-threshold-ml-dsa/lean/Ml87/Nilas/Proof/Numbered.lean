import Ml87.Nilas.Proof.Plan
import Ml87.Common.Hops.Proof.Basic
import Ml87.Common.Tools.Law
import Ml87.Common.Tools.Mean
-- A copy of `Nilas.Proof.Numbered` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Runs are numbered by the Offers that made them -/
noncomputable section
namespace Nilas.Plan
open Common ShortLived Classical Finset Function
open scoped ENNReal
variable {P : Params} {I : SigScheme Bytes fun _ => Out}

/-- Every run has a number below the next number. -/
def Numbered (g : State P I) : Prop := ∀ ℓ, (g.runs ℓ).isSome → ℓ < g.next

theorem via_leaves {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {Φ : α → Prop} (h : (x : Q) → Prog Q' R' (R x))
    (p : Prog Q R α) (hp : Leaves Φ p) : Leaves Φ (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true (h x)) fun r _ => ih r (hp r)

theorem lmono {Q α : Type} {R : Q → Type} {Φ Ψ : α → Prop} {p : Prog Q R α} (hp : Leaves Φ p) (h : ∀ a, Φ a → Ψ a) :
    Leaves Ψ p := by
  induction p with
  | ret a => exact h a hp
  | draw d k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)

theorem onRun_leaves {α : Type} (ℓ : ℕ) (g : State P I) (f : Run I.PK P.b → Code I.PK P.b (Result I.PK P.b α))
    (hg : Numbered g) : Leaves (fun r => Numbered r.2 ∧ r.2.next = g.next) (onRun P I ℓ g f) := by
  unfold onRun
  split
  · rename_i r hr
    split_ifs
    · exact ⟨hg, rfl⟩
    · refine Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun x _ => ⟨fun ℓ' h' => ?_, rfl⟩
      by_cases e : ℓ' = ℓ
      · subst e; exact hg _ (by simp [hr])
      · exact hg ℓ' (by simpa [Function.update_of_ne e] using h')
  · exact ⟨hg, rfl⟩

theorem host_leaves (a : Rho × Mat) (x : Move P I) (g : State P I) (hg : Numbered g) :
    Leaves (fun r => Numbered r.2 ∧ r.2.next ≤ g.next + (Move.isOffer x).toNat) (host P I a x g) := by
  cases x with
  | point x => exact Hop.leaves_map _ fun _ => ⟨hg, by simp⟩
  | offer p L i =>
    simp only [host]
    split
    · split_ifs
      · refine Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun s _ =>
          Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun op _ =>
          Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun y _ => ⟨fun ℓ' h' => ?_, by simp [Move.isOffer]⟩
        by_cases e : ℓ' = g.next
        · simp [e]
        · have := hg ℓ' (by simpa [Function.update_of_ne e] using h'); simp only; omega
      · exact ⟨hg, by simp⟩
    · exact ⟨hg, by simp⟩
  | «open» ℓ S ds salt sum terms =>
    exact lmono (onRun_leaves ℓ g _ hg) fun r h => ⟨h.1, by simp [h.2, Move.isOffer]⟩
  | commit ℓ =>
    exact Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun y _ =>
      Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun op _ =>
      lmono (onRun_leaves ℓ g _ hg) fun r h => ⟨h.1, by simp [h.2, Move.isOffer]⟩
  | finish ℓ ops =>
    refine Hop.leaves_bind (onRun_leaves ℓ g _ hg) fun x hx => ?_
    split
    · exact Hop.leaves_bind (P := fun _ => True) (Hop.leaves_true _) fun _ _ => ⟨hx.1, by simp [hx.2, Move.isOffer]⟩
    · exact ⟨hx.1, by simp [hx.2, Move.isOffer]⟩
  | reveal ℓ n salt ds sum ctx M =>
    refine Hop.leaves_bind (onRun_leaves ℓ g _ hg) fun x hx => ?_
    show Numbered _ ∧ _
    split <;> exact ⟨hx.1, by simp [hx.2, Move.isOffer]⟩
  | answer ℓ n ops => exact lmono (onRun_leaves ℓ g _ hg) fun r h => ⟨h.1, by simp [h.2, Move.isOffer]⟩
  | other p ctx M =>
    simp only [host]
    split
    · split_ifs
      · exact Hop.leaves_map _ fun _ => ⟨hg, by simp⟩
      · exact ⟨hg, by simp⟩
    · exact ⟨hg, by simp⟩
  | corrupt p =>
    simp only [host]
    split
    · exact ⟨hg, by simp [Move.isOffer]⟩
    · exact ⟨hg, by simp⟩

theorem serve_leaves (a : Rho × Mat) {α : Type} (p : Prog (Move P I) Move.Reply α) (m : ℕ) (g : State P I)
    (hp : p.Calls Move.isOffer m) (hg : Numbered g) :
    Leaves (fun r => Numbered r.2 ∧ r.2.next ≤ g.next + m) (p.serve (host P I a) g) := by
  induction p generalizing m g with
  | ret x => exact ⟨hg, by simp⟩
  | draw d k ih => exact fun b => ih b m g (hp b) hg
  | ask x k ih =>
    exact Hop.leaves_bind (host_leaves a x g hg) fun r hr =>
      lmono (ih r.1 (m - (Move.isOffer x).toNat) r.2 (hp.2 r.1) hr.1) fun s hs => ⟨hs.1, by have := hp.1; omega⟩

end Nilas.Plan
