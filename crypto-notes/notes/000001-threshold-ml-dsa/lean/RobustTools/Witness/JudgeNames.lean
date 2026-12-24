import RobustTools.Statement.Certificates
import Common.KeyOnly.Proof.Fixed

/-! # The judge of certificates names a party whose lie shows

`Certificates` says whom the judge does not name, and a judge that names nobody meets it. Here is the other way, for the written judge and each setting. -/
noncomputable section
namespace RobustTools.Witness
open Finset Function Classical Common Common.KeyOnly Judging
open Adaptive.Records (Scheme)
open scoped Polynomial
variable {N f : ℕ} {J : Judging N f} {Γ : Scheme} {G : Type} {RG : G → Type} (hash : J.Item → Prog G RG J.Dg)
  (a : (x : G ⊕ Γ.Call N) → Two RG (Scheme.Call.Reply Γ N) x)

theorem fixed_all {Z α : Type} {Y : Z → Type} (g : (z : Z) → Y z) {n : ℕ} {x : Fin n → Prog Z Y α} {v : Fin n → α} (h : ∀ i, fixed g (x i) = .pure (v i)) :
    fixed g (each n x) = .pure v := by
  induction n with
  | zero => exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, fixed_bind, h, PMF.pure_bind, fixed_bind, ih (v := fun i => v i.succ) fun i => h i.succ, PMF.pure_bind]
    exact congrArg PMF.pure (Fin.cons_self_tail v)
/-- The service accepts the signature `σ` of `l` on the text. -/
def Passes (l : Fin N) (x : J.Said) (σ : Γ.Sig) : Prop := a (.inr (.check l (J.code x) σ))

/-- **A false account is named.** Let `2f + 1` holders be honest, let the world meet its premise, and let the signatures of the prover on its summary and of the honest
holders on their values pass. Then some polynomial of degree `f` meets these values, and on each such polynomial that is not zero at the prover the judge names it. -/
theorem judge_names_account (κ : J.Kid) (ω : J.World) (ok : ω.Ok) (many : 2 * f + 1 ≤ #J.corruptᶜ) (s : J.Summary) (sm : J.Dg) (σ : Γ.Sig) (σs : Fin N → Γ.Sig) (c : J.Rg)
    (own : Passes a (J.prover s) (.summary κ (J.prover s) sm) σ) (all : ∀ l ∉ J.corrupt, Passes a l (.value κ l sm (ω.value s sm l)) (σs l)) :
    let Meets (g : (J.K c)[X]) := g.natDegree ≤ f ∧ ∀ l ∉ J.corrupt, g.eval ((J.pts c).x l) = ω.value s sm l c
    (∃ g, Meets g) ∧ ∀ g, Meets g → g.eval ((J.pts c).x (J.prover s)) ≠ 0 →
      fixed a (judge hash (.account κ (J.prover s) sm σ (ω.value s sm) σs c J.corruptᶜ g (J.prover s))) = .pure (some (J.prover s), []) := by
  refine ⟨(ok.1 s sm c).imp fun g h => ⟨h.1, fun l hl => h.2 l (by simpa using hl)⟩, fun g m ne => ?_⟩
  rw [judge, fixed_bind, show fixed a (checks _ _ σ) = .pure (Passes a (J.prover s) (.summary κ (J.prover s) sm) σ) from rfl, PMF.pure_bind, fixed_bind,
    fixed_all a (v := fun l => Passes a l (.value κ l sm (ω.value s sm l)) (σs l)) fun _ => rfl, PMF.pure_bind,
    if_pos ⟨many, m.1, fun l hl => ⟨.inl (all l (by simpa using hl)), m.2 l (by simpa using hl)⟩, .inl ⟨rfl, own, ne⟩⟩]
  rfl
/-- **A false claim on a key is named.** Let the hash give the digest `D`, and let the signatures of a member on its claim and of `2f + 1` honest holders on their
points pass. On each polynomial of degree `f` through these points that refutes the claim, the judge names the member. `KeyDispute` gives such a claim among two that differ. -/
theorem judge_names_claim (κ : J.Kid) (ω : J.World) (many : 2 * f + 1 ≤ #J.corruptᶜ) (d : J.Parts) (D : J.Dg) (hD : fixed a (digest hash (.inr d)) = .pure D)
    (x : J.Claimed Γ) (σs : Fin N → Γ.Sig) (own : Passes a x.m (.claim κ x.m D x.v) x.σ) (all : ∀ l ∉ J.corrupt, Passes a l (.point κ l D (ω.point d l)) (σs l))
    (g : (J.K J.keys)[X]) (deg : g.natDegree ≤ f) (m : ∀ l ∉ J.corrupt, g.eval ((J.pts _).x l) = ω.point d l) (ne : J.read d (g.eval J.slot) ≠ x.v) :
    fixed a (judge hash (.key κ d x (ω.point d) σs J.corruptᶜ g x.m)) = .pure (some x.m, [(κ, .inr d, D)]) := by
  rw [judge, fixed_bind, hD, PMF.pure_bind, fixed_bind, show fixed a (checks _ _ x.σ) = .pure (Passes a x.m (.claim κ x.m D x.v) x.σ) from rfl, PMF.pure_bind,
    fixed_bind, fixed_all a (v := fun l => Passes a l (.point κ l D (ω.point d l)) (σs l)) fun _ => rfl, PMF.pure_bind,
    if_pos ⟨many, deg, fun l hl => ⟨all l (by simpa using hl), m l (by simpa using hl)⟩, .inl ⟨rfl, own, ne⟩⟩]
  rfl

end RobustTools.Witness
