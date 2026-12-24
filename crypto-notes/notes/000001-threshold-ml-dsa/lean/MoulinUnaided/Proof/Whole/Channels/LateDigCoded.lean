import MoulinUnaided.Proof.Whole.Channels.DigRename
import MoulinUnaided.Whole.Digest.Chain
import MoulinUnaided.Whole.Pairwise.Layer
open Common.Hop
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer
open Classical Finset MoulinUnaided.Whole.Pairwise Common Moulin.Proof.Link
open Common (Game)
variable {It Pad Share Long ι α : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long]
  [Nonempty Long]

abbrev W (c : ι × Label) : Type := c.2.Val (hashed Pad Share Long)
theorem unif_cast {a b : Type} [Fintype a] [Nonempty a] [Fintype b] [Nonempty b] (h : a = b) :
    (unif a).map (cast h) = unif b := by
  subst h
  exact (PMF.map_id _).trans (by congr <;> exact Subsingleton.elim _ _)
abbrev ν (c : ι × Label) : PMF (W (Pad := Pad) (Share := Share) (Long := Long) c) := unif _
theorem via_via {Q Q' Q'' β : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type} (g : (x : Q) → Prog Q' R' (R x))
    (h : (x : Q') → Prog Q'' R'' (R' x)) (p : Prog Q R β) : (p.via g).via h = p.via fun x => (g x).via h := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact (Hop.via_bind h (g x) _).trans (congrArg (_ >>= ·) (funext ih))
theorem table_eq {X : Type} {V : X → Type} [∀ x, Fintype (V x)] [∀ x, Nonempty (V x)] (f : Block → (x : X) → V x)
    (D : Caller fun y : ι × X => V y.2) : (keying ι f false).chance D =
      (lazy (V := fun y : ι × X => V y.2) (fun _ => unif _) (D ()) (fun _ => none) true).toReal := by
  rw [keying, Hop.box, chance_on]
  refine congrArg (fun p => (lazy _ p _ true).toReal) ?_
  show ((D ()).serve _ () >>= _) = _
  generalize D () = p
  induction p with
  | ret a => exact congrArg Prog.ret (by simp)
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem lazy_bytes (p : Prog (ι × Label × Bytes) (Reads (Pad := Pad) (Share := Share) (Long := Long) ι) α) :
    onTable ν (p.via fun y : ι × Label × Bytes => call (R := fun c : (ι × Label) × Bytes => W c.1) ((y.1, y.2.1), y.2.2)) =
      lazy (fun _ => unif _) p fun _ => none :=
  tools.tables.1 _ _ _ _ (fun c : (ι × Label) × Bytes => W c.1) _ (fun c => ν c.1) (fun y : ι × Label × Bytes => ((y.1, y.2.1), y.2.2)) (fun _ v => v) p
    (fun a b e => Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).2 (Prod.mk.inj e).2))
    fun _ => PMF.map_id _
end MoulinUnaided.Whole.DigestLayer
