import Common.Hops.Proof.On
import MoulinUnaided.Proof.Whole.Kem.MeanBase
open Common Common.Hop Shared.Gauss
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.KemCode
open Classical Finset
open scoped ENNReal
open Common (NoDraw avg laws)
open Common (Layer Game odds)
open Common.Hop (val)
open Common.Hop (eval via_bind via_map)
variable {I Q Q₀ Q' Q'' α β ι : Type} {R : Q → Type} {R₀ : Q₀ → Type} {R' : Q' → Type} {R'' : Q'' → Type}

def body {I' β : Type} (L : Layer I R α I' R' β) (A : I → Prog Q R α) (i : I') : Prog (Q' ⊕ L.Z) (Two R' L.V) β :=
  L.first i >>= fun y => (A y.1).serve L.host y.2 >>= fun r => L.last r.1 r.2
theorem body_via {I' β σ Z Q₁ : Type} {V : Z → Type} {R₁ : Q₁ → Type} {ν f h l f' h' l'} (g : (x : Q) → Prog Q₁ R₁ (R x))
    (r : (y : Q' ⊕ Z) → Prog (Q'' ⊕ Z) (Two R'' V) (Two R' V y)) {A : I → Prog Q R α} {i : I'}
    (ef : (f i).via r = f' i) (eh : ∀ x s, (h x s).via r = (g x).serve h' s) (el : ∀ a s, (l a s).via r = l' a s) :
    (body (β := β) ⟨σ, Z, V, ν, f, h, l⟩ A i).via r = body ⟨σ, Z, V, ν, f', h', l'⟩ (fun i => (A i).via g) i := by
  simp only [body, Hop.via_bind, Hop.via_serve, serve_via, ef, eh, el]
theorem play_via {σ Z Q₁ : Type} {V : Z → Type} {R₁ : Q₁ → Type} {f h l f' h' l'} (g : (x : Q) → Prog Q₁ R₁ (R x))
    (r : (z : Z) → Prog Q' R' (V z)) {A : I → Prog Q R α} (ef : f.via r = f')
    (eh : ∀ x s, (h x s).via r = (g x).serve h' s) (el : ∀ a s, (l a s).via r = l' a s) :
    (play (σ := σ) (β := β) f h l A).via r = play f' h' l' fun i => (A i).via g := by
  simp only [play, Hop.via_bind, Hop.via_serve, serve_via, ef, eh, el]

variable (K : Kem) (Λ : Layer I R₀ α Unit Ans Bool) (t : Table)
variable {K Λ t}

section
variable {Z Y : Type} {V : Z → Type} {W : Y → Type} (fr : Frozen) (ν : (z : Z) → PMF (V z)) (μ : (y : Y) → PMF (W y))
include fr
theorem odds_across (p : Mid Nothing V W Bool) : odds (aside (laws (laws law ν) μ) p) =
    across fun t => odds (aside (laws (laws law ν) μ) (p.via (fixMid t.part))) := by
  simp only [Tool.Hyb.odds_val]
  exact across_of (fr ..) fun t => Tool.Hyb.val_le_one _ _ (fun _ _ => Tool.Hyb.ind_le _) ..
theorem chance_across (Γ : Game ι R' β) (p : ι → Mid R' V W β) : Γ.chance (fun i => aside (laws (laws law ν) μ) (p i)) =
    across fun t => Γ.chance fun i => aside (laws (laws law ν) μ) ((p i).via (fixMid t.part)) := by
  have e (D) := (ENNReal.toReal_ofReal (chance_nonneg Γ D)).symm
  refine (e _).trans ((across_of ?_ fun t => ENNReal.ofReal_le_one.2 (chance_le_one ..)).trans
    (congrArg across (funext fun t => (e _).symm)))
  simp only [valued _ _ _ _ Γ]
  exact (congrArg _ (funext fun y => fr ..)).trans (Tool.Hyb.avg_comm ..)
end
end MoulinUnaided.Whole.Pairwise.KemCode
