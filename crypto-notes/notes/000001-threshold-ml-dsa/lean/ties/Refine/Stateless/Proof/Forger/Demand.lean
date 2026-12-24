import Refine.Stateless.Statement.Demand
import Refine.Stateless.Proof.Forger.Top
import Stateless.Held.Proof.Tables
/-! # A table drawn whole and a table drawn on demand give one law -/
noncomputable section
namespace Refine.Stateless.Code.Demand
open Aeneas Aeneas.Std Common Rust _root_.Stateless _root_.Stateless.Sessions Classical Function Finset
open _root_.Nunatak (NoncePiece)
open Refine.Nunatak (H)
open Refine.Nunatak.Code (LinkAsk closed macWins macGame prfAdvantage teller)
open _root_.Stateless.Held (fixedAt aside_same)

theorem respond_congr {A pk t J} {V V' : Bytes → Values} {held held'} (y : Ask) (b : Book)
    (e : V (muOf H pk (askedOn y)) = V' (muOf H pk (askedOn y)))
    (e' : held (muOf H pk (askedOn y)) = held' (muOf H pk (askedOn y))) :
    respond H A pk t J V held y b = respond H A pk t J V' held' y b := by
  cases y <;> simp only [askedOn] at e e' <;> simp only [respond, e, e']

variable (J : Party) (M : Names) (a : Rho × Mat) (s : Pair) (n : Named) (key : Party → KeyPiece) (κ₀ : Lasting) (G : Dig → Cell)
/-- The pieces and tag keys of a whole table. -/
abbrev piecesOf : Pieces := fun l ν =>
  (update (n.pieces l ν).1 J ((G l).1 ν).1, fun i => update ((n.pieces l ν).2 i) J (((G l).1 ν).2 i))
abbrev keysOf : Party → Party → TagKey := update n.tagKey J fun W => ((κ₀ W).1, (κ₀ W).2, fun l => (G l).2 W)
/-- The model's parties on a whole table. -/
abbrev whole (y : Ask) (b : Book) : y.Reply × Book :=
  respond H a.2 (.of a (image a.2 s)) (image a.2 s) J (trueValues H a.2 s key (piecesOf J n G) (keysOf J n κ₀ G))
    (fun mu W i => itemTags (keysOf J n κ₀ G J W) (label mu) i
      (itemPart a.2 ((piecesOf J n G (label mu) i.1).1 W) ((piecesOf J n G (label mu) i.1).2 i.2 W))) y b
theorem parties_via (y : Ask) (b : Book) : (parties J a s n key κ₀ y b).via (fixedAt G) = pure (whole J a s n key κ₀ G y b) := by
  simp only [parties, via_bind, via_call, via_pure, fixedAt, pure_bind]
  refine congrArg pure (respond_congr y b ?_ ?_)
  · have tag (P W i c ps v) : expectedTag (update n.tagKey J (fun W => ((κ₀ W).1, (κ₀ W).2,
        fun _ => (G (label (muOf H (.of a (image a.2 s)) (askedOn y)))).2 W)) P W) (label (muOf H (.of a (image a.2 s)) (askedOn y)))
        i c ps v = expectedTag (keysOf J n κ₀ G P W) (label (muOf H (.of a (image a.2 s)) (askedOn y))) i c ps v := by
      by_cases h : P = J
      · subst h; simp only [update_self]; rfl
      · simp only [update_of_ne h]
    simp only [trueValues, tag]
    rfl
  · funext W i
    simp only [update_self]
    rfl
theorem holder_via {α : Type} (p : Asking α) : (toHolder p).via (fixedAt G) = p := by
  simp only [toHolder, via_via, via_call, fixedAt, via_self]
theorem askingOn_via (pair m u) : (askingOn J M a s n key κ₀ pair m u).via (fixedAt G) =
    asking J M a (image a.2 s) n pair (fun y b => pure (whole J a s n key κ₀ G y b)) m u := by
  simp only [askingOn, asking, via_bind, via_pure, holder_via, via_serve, parties_via, closed]

/-- A whole draw of pieces and tag keys, by label. -/
def regroup : Lasting × (Dig → Cell) ≃ (Dig → Index → NoncePiece × (Index → AttemptPiece)) × (Party → TagKey) where
  toFun x := (fun l => (x.2 l).1, fun W => ((x.1 W).1, (x.1 W).2, fun l => (x.2 l).2 W))
  invFun y := (fun W => ((y.2 W).1, (y.2 W).2.1), fun l => (y.1 l, fun W => (y.2 W).2.2 l))
  left_inv _ := rfl
  right_inv _ := rfl
theorem two_draws {Q α β α' β' γ : Type} {R : Q → Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype α'] [Nonempty α']
    [Fintype β'] [Nonempty β'] (e : α × β ≃ α' × β') (f : α' → β' → Prog Q R γ) :
    (sample (unif α) >>= fun x => sample (unif β) >>= fun y => f (e (x, y)).1 (e (x, y)).2).Same
      (sample (unif α') >>= fun x => sample (unif β') >>= f x) := by
  refine (Prog.Same.sample_pair _ _ fun x y => f (e (x, y)).1 (e (x, y)).2).trans (.trans ?_ (Prog.Same.sample_pair _ _ f).symm)
  rw [← unif_prod, ← unif_prod]
  exact .sample_unif_equiv e fun c => f c.1 c.2

set_option synthInstance.maxSize 2048 in
theorem same {β : Type} (A : Adversary β) : (onDemand J M A).Same (macForger J M A) := by
  unfold onDemand macForger
  refine .right _ fun rho => .right _ fun s => .right _ fun ⟨n, pair, x⟩ => .right _ fun _ => ?_
  refine .trans (.right _ fun κ₀ => aside_same _) (.trans ?_ (two_draws regroup _))
  refine .right _ fun κ₀ => .right _ fun G => .of_eq ?_
  simp only [via_bind, via_pure, via_serve, askingOn_via, update_self, regroup, Equiv.coe_fn_mk, whole, keysOf]
  rfl

theorem secureOnDemand_of (hf : Forged) (h : SecurePrf) : SecureOnDemand := fun W C M J A N m n L hM hn hm hL => by
  have e := same J M A
  have e₁ : macWins M.mac (onDemand J M A) = macWins M.mac (macForger J M A) := (((e.serve _ _).map _).map _).pr _
  have e₂ : prfAdvantage M.mac (teller m (onDemand J M A)) = prfAdvantage M.mac (teller m (macForger J M A)) := by
    have t : (teller m (onDemand J M A)).Same (teller m (macForger J M A)) := (e.serve _ _).left _
    unfold prfAdvantage
    exact congrArg₂ (· - ·) (((t.serve _ _).map _).pr _) (((t.serve _ _).map _).pr _)
  rw [e₁, e₂]
  exact ⟨(hf M J _ A).1, h W C M J A N m n L hM hn hm hL⟩

end Refine.Stateless.Code.Demand
