import Moulin.Proof.Chain.EndAll
import MoulinMajority.Proof.AllKeys.Plan
import MoulinMajority.Proof.Reduction.OnePlant
open Common.Hop Moulin.Proof.OneKey MoulinMajority.IdealSigner MoulinMajority.OnBytes
noncomputable section
namespace MoulinMajority.AllKeys.End
open Classical Finset Function Common Moulin.Proof MoulinMajority.IdealSigner
open Shared.Games
open Moulin.Proof.Box hiding Use Use.Value Use.block use Step Step.Value Step.use step Call Call.Reply Call.isOra Call.ora Call.key Call.under answer signs Caller
open Moulin.Proof.Chain (Cover)
open Shared.Gauss (Key)
open Common (Game Layer Nothing)
open scoped ENNReal
variable {α : Type} (C : Box.Caps)

abbrev Up := List KeyState × List ℕ × Bool
abbrev LeftS := Up × Store
abbrev RightS := (List Seen × Cover) × List KeyState
def hostL : (x : Call) → LeftS → Prog (Ora ⊕ Bytes) OnBytes.Cells (x.Reply × LeftS) :=
  Law.nest (toKeys C).host (Hop.under Ora.Ans (reply C fun _ => .first))
def boxB : (x : Call) → List KeyState → X (x.Reply × List KeyState) := IdealSigner.answer (bare C) (step (bare C))
def hostR : (x : Call) → RightS → Prog (Empty ⊕ Ora) (Two Nothing Ora.Ans) (x.Reply × RightS) :=
  Law.nest (toBare C).host (Hop.under Nothing (boxB C))
variable (G : (z : Ora ⊕ Bytes) → OnBytes.Cells z)
def boxOf : (z : Ora) → z.Ans := fun z => OnBytes.spotted z (G (spot z))
def rightOf : (z : Empty ⊕ Ora) → Two Nothing Ora.Ans z | .inl e => e.elim | .inr z => boxOf G z

theorem fixed_side {τ : Type} (hb : (x : Ask) → τ → Prog Bytes (fun _ => Out) (x.Reply × τ)) (p : X α) (m : τ) :
    fixed G ((side p).serve (Hop.under Ora.Ans hb) m) = (fixed (fun z => G (.inl z)) p).map (·, m) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, m) a).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask z k ih => exact ih _
theorem fixed_below (p : P α) (l : List KeyState) :
    fixed (rightOf G) ((below p).serve (Hop.under Nothing (boxB C)) l) = (fixed (fun y => G (.inr y)) p).map (·, l) := by
  induction p with
  | ret a => exact (PMF.pure_map (·, l) a).symm
  | draw p k ih => exact (congrArg _ (funext ih)).trans (PMF.map_bind ..).symm
  | ask y k ih => exact ih _

theorem hostL_h (y : Bytes) (s : LeftS) : fixed G (hostL C (.ora (.h y)) s) =
    (fixed (fun y => G (.inr y)) (Chain.read s.2.2 y)).map fun o => (o, s) := by
  simp only [hostL, Law.nest, fixed_map]
  change ((fixed G ((Prog.ask (.inl (Ask.f y)) fun o => .ret (o, s.1) : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) _).serve
    (Hop.under Ora.Ans (reply C fun _ => .first)) s.2)).map _) = _
  rw [fixed_below_ask, PMF.map_comp]
  simp only [reply, fixed_map, PMF.map_comp]; rfl
theorem hostL_a (rho : Key) (s : LeftS) : fixed G (hostL C (.ora (.a rho)) s) = .pure (G (.inl (.a rho)), s) := rfl
theorem hostL_tie (rid : Dig) (ω : Omega) (s : LeftS) :
    fixed G (hostL C (.ora (.tie rid ω)) s) = .pure (G (.inl (.tie rid ω)), s) := rfl
theorem hostL_side (x : Call) (s : LeftS) (hx : ((toKeys C).host x s.1 : Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (x.Reply × Up)) =
      (fun r => (r.1, r.2, s.1.2)) <$> side (IdealSigner.answer C (step C) x s.1.1)) :
    fixed G (hostL C x s) = (fixed (fun z => G (.inl z)) (IdealSigner.answer C (step C) x s.1.1)).map
      fun r => (r.1, (r.2, s.1.2), s.2) := by
  simp only [hostL, Law.nest, fixed_map]
  change PMF.map (fun r : (x.Reply × Up) × Store => (r.1.1, r.1.2, r.2)) (fixed G (((toKeys C).host x s.1 :
    Prog (Ask ⊕ Ora) (Two Ask.Reply Ora.Ans) (x.Reply × Up)).serve (Hop.under Ora.Ans (reply C fun _ => .first)) s.2)) = _
  rw [hx, serve_map, fixed_map, fixed_side, PMF.map_comp, PMF.map_comp]; rfl

theorem hostR_h (y : Bytes) (t : RightS) : fixed (rightOf G) (hostR C (.ora (.h y)) t) =
    (fixed (fun y => G (.inr y)) (Chain.read t.1.2 y)).map fun o => (o, t) := by
  simp only [hostR, Law.nest, fixed_map]
  change (fixed (rightOf G) (((·, t.1) <$> below (Chain.read t.1.2 y) : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) _).serve
    (Hop.under Nothing (boxB C)) t.2)).map _ = _
  rw [serve_map, fixed_map, fixed_below, PMF.map_comp, PMF.map_comp]; rfl
theorem hostR_a (rho : Key) (t : RightS) : fixed (rightOf G) (hostR C (.ora (.a rho)) t) = .pure (G (.inl (.a rho)), t) := rfl
theorem hostR_tie (rid : Dig) (ω : Omega) (t : RightS) :
    fixed (rightOf G) (hostR C (.ora (.tie rid ω)) t) = .pure (G (.inl (.tie rid ω)), t) := rfl
theorem hostR_pass (x : Call) (t : RightS) (f : x.Reply → List Seen × Cover)
    (hx : ((toBare C).host x t.1 : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (x.Reply × (List Seen × Cover))) = .ask (.inl x) fun v => .ret (v, f v)) :
    fixed (rightOf G) (hostR C x t) = (fixed (boxOf G) (boxB C x t.2)).map fun r => (r.1, f r.1, r.2) := by
  simp only [hostR, Law.nest, fixed_map]
  change PMF.map (fun r : (x.Reply × (List Seen × Cover)) × List KeyState => (r.1.1, r.1.2, r.2)) (fixed (rightOf G)
    (((toBare C).host x t.1 : Prog (Call ⊕ Empty) (Two Call.Reply Nothing) (x.Reply × (List Seen × Cover))).serve
    (Hop.under Nothing (boxB C)) t.2)) = _
  rw [hx]
  refine (congrArg (PMF.map _) (fixed_below_ask (rightOf G) (boxB C) x (fun v => (v, f v)) t.2)).trans ?_
  rw [PMF.map_comp]; rfl

theorem boxB_eq (x : Call) (hx : ∀ κ u, x ≠ .under κ (.use u)) (l : List KeyState) :
    boxB C x l = IdealSigner.answer C (step C) x l := by
  rcases x with z | cls | ⟨κ, y⟩
  · rfl
  · rfl
  · cases y with
    | use u => exact (hx κ u rfl).elim
    | _ => rfl
theorem fixed_step (y : IdealSigner.Step) (hy : ∀ u, y ≠ .use u) (k : KeyState) :
    fixed (boxOf G) (step C y k) = fixed (fun z => G (.inl z)) (step C y k) := by
  cases y with
  | use u => exact (hy u rfl).elim
  | mask j rid => simp only [step]; split_ifs <;> rfl
  | seed j => simp only [step]; split <;> rfl
  | sums j => simp only [step]; split <;> rfl
  | publish => simp only [step]; split <;> rfl
theorem fixed_answer (x : Call) (hx : ∀ κ u, x ≠ .under κ (.use u)) (hz : ∀ z, x ≠ .ora z) (l : List KeyState) :
    fixed (boxOf G) (IdealSigner.answer C (step C) x l) =
      fixed (fun z => G (.inl z)) (IdealSigner.answer C (step C) x l) := by
  rcases x with z | cls | ⟨κ, y⟩
  · exact (hz z rfl).elim
  · simp only [IdealSigner.answer]; split_ifs <;> rfl
  · simp only [IdealSigner.answer]
    split
    · rw [fixed_map, fixed_map, fixed_step C G y fun u e => hx κ u (by rw [e])]
    · rfl
end MoulinMajority.AllKeys.End
