import Frm.PubDef
import Frm.PubMapDef
import Frm.PreDef
namespace Frm.Pub
open Skel Comp Classical Frm.Std Frm.Pre
variable {Pt Pb Pb' Pp X X' O' In Out HX HY : Type}

/-- The standard source of (gen, pub, D, mk₀) with the openings Z, read through f and pr, has the distribution of the source with
presignatures of F and mk'. The public part of slot g with value x under the key k is π g k x, and the opened value is back of it. -/
structure Shows (Z : Par X' O') (f : Pb' × Option O' → Pb) (pr : X' → X) (gen : Dist X') (pub : X' → Pb') (D : X' → Dist X')
    (mk₀ : List Pt → Pb') (F : Two X Pb Pp In Out HX HY) (mk' : List Pt → Pp → Pb) (π : Nat → X' → X' → Pp) (back : Pp → O')
    (key : Pb → Pb') : Prop where
  zero : Z.ψ 0 = none
  mem : ∀ g, g + 1 ∈ Z.D (g + 1)
  val : ∀ g, ∃ φ, Z.ψ (g + 1) = some φ ∧ ∀ k v, (0 ∈ Z.D (g + 1) → v 0 = k) → φ v = back (π g k (v (g + 1)))
  keys : F.gen.Eqv (gen.map pr)
  slots : ∀ g k, gen.Supp k → (F.pre (F.leaf g (pr k))).Eqv ((D k).map fun x => (π g k x, pr x))
  pk : ∀ k, f (pub k, none) = F.pub (pr k) ∧ key (F.pub (pr k)) = pub k
  pp : ∀ W p, f (mk₀ W, some (back p)) = mk' W p

structure QSt (Pt Pp : Type) where
  given : List Pt := []
  ws : Nat → Option (List Pt × Pp) := fun _ => none
  handed : List (Nat × Pt) := []
  seen : List Nat := []
  taken : List (Pt × Nat) := []
def QSt.has (t : QSt Pt Pp) (i : Pt) : Nat → Prop
  | 0 => i ∈ t.given
  | g + 1 => (g, i) ∈ t.handed
/-- It keeps the public part of a new slot until a look, and hands a record over once it is handed and taken. -/
noncomputable def simShown (G : Nat → List Nat) (back : Pp → O') (key : Pb → Pb') :
    Simu (PN Pt ⊕ SA Pt) (Option O' ⊕ (Pb' ⊕ Bool)) (SA Pt) (SC Pb Pp) where
  τ := QSt Pt Pp
  t0 := {}
  step t q := match q with
    | .inl (.look i (g + 1)) => .ret (if ∀ d ∈ G (g + 1), t.has i d then
        (.inl ((t.ws g).map fun w => back w.2), { t with seen := (g + 1) :: t.seen }) else (.inl none, t))
    | .inl (.take i (g + 1)) => if g + 1 ∈ t.seen then
        (if (g, i) ∈ t.handed then (call (.hand g i)).map fun _ => () else .ret ()).map fun _ =>
          (.inl none, { t with taken := (i, g + 1) :: t.taken }) else .ret (.inl none, t)
    | .inl _ => .ret (.inl none, t)
    | .inr .pub => .ask .pub fun a => match a with | .pub p => .ret (.inr (.inl (key p)), t) | _ => Prog.fail
    | .inr (.give i) => .ask (.give i) fun _ => .ret (.inr (.inr true), { t with given := i :: t.given })
    | .inr (.new g W) => .ask (.new g W) fun a => match a with
        | .part (some p) => .ret (.inr (.inr true), { t with ws := put t.ws g (some (W, p)) })
        | _ => .ret (.inr (.inr false), t)
    | .inr (.hand g i) => if ∃ w, t.ws g = some w ∧ i ∈ w.1 then
        (if (i, g + 1) ∈ t.taken then (call (.hand g i)).map fun _ => () else .ret ()).map fun _ =>
          (.inr (.inr true), { t with handed := (g, i) :: t.handed }) else .ret (.inr (.inr false), t)

end Frm.Pub
