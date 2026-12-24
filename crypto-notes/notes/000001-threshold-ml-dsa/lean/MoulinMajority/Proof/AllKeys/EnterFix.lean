import Moulin.Proof.Chain.OnePlant
import MoulinMajority.Proof.AllKeys.EnterBase
import MoulinMajority.Proof.AllKeys.Plan
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Finset Function Shared.Games Common Moulin.Proof MoulinMajority.IdealSigner
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover Good)
open Common (Game Layer Nothing)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open Moulin.Proof.OneKey (fixed_sample')
open Moulin.Proof.OneKey (spot spotted Cells)
open scoped ENNReal
variable (C : Caps)

theorem fixed_one {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (z : Z) : fixed g (call z : Prog Z V (V z)) = PMF.pure (g z) := rfl

def seen (g : (z : Ora ⊕ Bytes) → Cells z) : (z : Ora) → z.Ans := fun z => spotted z (g (spot z))
def boxHost : (x : Call) → List KeyState → X (x.Reply × List KeyState)
  | .under κ (.use u), l => if Room C (l.map KeyState.tries) u then
      IdealSigner.answer C (step C) (.under κ (.use u)) l else pure (none, l)
  | x, l => IdealSigner.answer C (step C) x l
theorem pooledBy_eq (last : Box.Output → List KeyState → X Bool) :
    pooledBy C last = Game.on Ora.law (pure ((), [])) (boxHost C) last := rfl
def hostR : (x : Call) → (toKeys C).σ × Store → Prog (Ora ⊕ Bytes) Cells (x.Reply × (toKeys C).σ × Store) :=
  Law.nest (toKeys C).host (Hop.under Ora.Ans (reply C fun _ => .real))

theorem fixed_side (g : (z : Ora ⊕ Bytes) → Cells z) {α : Type} (p : X α) (t : Store) :
    fixed g ((side p).serve (Hop.under Ora.Ans (reply C fun _ => .real)) t) = (fixed (fun z => g (.inl z)) p).map (·, t) := by
  induction p with
  | ret a => exact (PMF.pure_map (fun x => (x, t)) a).symm
  | draw q k ih =>
    show q.bind _ = (q.bind _).map _
    rw [PMF.map_bind]; exact congrArg _ (funext ih)
  | ask z k ih => exact ih _
theorem fixed_step_table (g g' : (z : Ora) → z.Ans) (ea : ∀ rho, g (.a rho) = g' (.a rho))
    (et : ∀ rid ω, g (.tie rid ω) = g' (.tie rid ω)) {y : IdealSigner.Step} (hy : ∀ u, y ≠ .use u) (k : KeyState) :
    fixed g (step C y k) = fixed g' (step C y k) := by
  obtain ⟨cls, s, runs, shown, live, tries⟩ := k
  cases y with
  | use u => exact (hy u rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j => simp only [step]; rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rfl
  | sums j =>
    simp only [step]
    rcases List.lookup j runs with _ | ⟨rid, D, _ | ω, _ | Xi⟩
    all_goals simp only [fixed_bind, fixed_one, fixed_sample', fixed_pure, et]
  | publish =>
    simp only [step]
    rcases List.lookup 0 runs with _ | ⟨rid, D, _ | ω, Xi⟩ <;> rcases shown with _ | sh
    all_goals simp only [fixed_bind, fixed_one, fixed_sample', fixed_pure, ea]
theorem fixed_answer_table (g g' : (z : Ora) → z.Ans) (ea : ∀ rho, g (.a rho) = g' (.a rho))
    (et : ∀ rid ω, g (.tie rid ω) = g' (.tie rid ω)) (x : Call) (hx : ∀ z, x ≠ .ora z) (hx' : ∀ κ u, x ≠ .under κ (.use u))
    (l : List KeyState) :
    fixed g (IdealSigner.answer C (step C) x l) = fixed g' (IdealSigner.answer C (step C) x l) := by
  rcases x with z | cls | ⟨κ, y⟩
  · exact (hx z rfl).elim
  · simp only [IdealSigner.answer]; split_ifs <;> rfl
  · simp only [IdealSigner.answer]
    rcases l[κ]? with _ | k
    · rfl
    · have hy : ∀ u, y ≠ .use u := fun u e => hx' κ u (by rw [e])
      simp only [fixed_map, fixed_step_table C g g' ea et hy k]
theorem fixed_host_side (g : (z : Ora ⊕ Bytes) → Cells z) (x : Call) (hx : ∀ z, x ≠ .ora z)
    (hx' : ∀ κ u, x ≠ .under κ (.use u)) (hx'' : ∀ κ, x ≠ .under κ .publish) (l : List KeyState) (js : List ℕ) (σ : Store) :
    fixed g (hostR C x ((l.map untried, js, false), σ)) = (fixed (seen g) (IdealSigner.answer C (step C) x l)).map
      fun r => (r.1, (r.2.map untried, js, false), σ) := by
  have e : (toKeys C).host x (l.map untried, js, false) = ((fun r => (r.1, r.2, (js, false))) <$>
      side (IdealSigner.answer C (step C) x (l.map untried)) :
        Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (x.Reply × (toKeys C).σ)) := by
    rcases x with z | cls | ⟨κ, y⟩
    · exact (hx z rfl).elim
    · rfl
    · cases y with
      | use u => exact (hx' κ u rfl).elim
      | publish => exact (hx'' κ rfl).elim
      | _ => rfl
  rw [show hostR C x ((l.map untried, js, false), σ) = (fun r => (r.1.1, r.1.2, r.2)) <$>
      ((toKeys C).host x (l.map untried, js, false)).serve (Hop.under Ora.Ans (reply C fun _ => .real)) σ from rfl,
    e, serve_map, fixed_map, fixed_map, fixed_side, PMF.map_comp, PMF.map_comp,
    answer_untried C x hx', fixed_map, PMF.map_comp,
    fixed_answer_table C (fun z => g (.inl z)) (seen g) (fun _ => rfl) (fun _ _ => rfl) x hx hx']
  rfl
end MoulinMajority.AllKeys
