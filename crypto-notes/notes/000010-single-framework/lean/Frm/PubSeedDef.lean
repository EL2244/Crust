import Frm.PubDef
import Frm.PubMapDef
import Frm.SigKo
import Frm.SigLate
namespace Frm.Pub
open Skel Comp Classical Lean.Grind Frm.Sig
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- The image φ k of each value with an even number opens before the input. -/
def nonces : Par X (Y × X) where
  D g := [g]
  ψ g := match g with
    | 0 => none
    | g + 1 => if even g then some fun v => (S.φ (v (g + 1)), 0) else none
/-- The opened image joins the public data of its record. -/
def seedView (Pt X Y : Type) : View (Sig.Pub Pt Y × Option (Y × X)) X (Y × X) (Sig.Pub Pt Y) X (Y × X) where
  f p := match p with | (.slot W _, some r) => .slot W (some r.1) | (p, _) => p
  pr x := x
  enc o := o
  dec o := o
  dec_enc _ := rfl

structure SeedSt (Pt Y : Type) where
  sets : Nat → Option (List Pt) := fun _ => none
  img : Nat → Option Y := fun _ => none
  hand : List (Nat × Pt) := []
  seen : List Nat := []
  taken : List (Pt × Nat) := []
/-- It keeps the image that it sees at new, and hands a nonce on once it is handed and taken. -/
noncomputable def simSeed (Pt X Y : Type) [Zero X] (n : Nat) :
    Simu (PN Pt ⊕ SA Pt) (Option (Y × X) ⊕ Option Y) (SA Pt) (Option Y) where
  τ := SeedSt Pt Y
  t0 := {}
  step t q := match q with
    | .inl (.look i (g + 1)) => if even g = true ∧ (g, i) ∈ t.hand then
        .ret (.inl ((t.img g).map (·, 0)), { t with seen := (g + 1) :: t.seen }) else .ret (.inl none, t)
    | .inl (.look _ 0) => .ret (.inl none, t)
    | .inl (.take i g) => if g ∈ t.seen then (if (g - 1, i) ∈ t.hand then (call (.hand (g - 1) i)).map fun _ => () else .ret ()).map
        fun _ => (.inl none, { t with taken := (i, g) :: t.taken }) else .ret (.inl none, t)
    | .inr (.new g W) => if g < n ∧ t.sets g = none then (call (.new g W)).map fun a =>
        (.inr none, { t with sets := put t.sets g (some W), img := put t.img g a }) else .ret (.inr none, t)
    | .inr (.hand g i) => if ∃ W, t.sets g = some W ∧ i ∈ W then
        (if even g = true → (i, g + 1) ∈ t.taken then (call (.hand g i)).map fun _ => () else .ret ()).map
          fun _ => (.inr none, { t with hand := (g, i) :: t.hand }) else .ret (.inr none, t)
    | .inr a => (call a).map fun c => (.inr c, t)

/-- The interface of the standard source over the source that draws all values at the start. -/
noncomputable def simDrawn (Pt Y : Type) (n : Nat) : Simu (Std.SA Pt) (Sig.Pub Pt Y ⊕ Bool) (SA Pt) (Option Y) where
  τ := Nat → Option (List Pt)
  t0 := fun _ => none
  step t q := match q with
    | .pub => .ask .pub fun a => match a with | some y => .ret (.inl (.key y), t) | none => Prog.fail
    | .give i => (call (.give i)).map fun _ => (.inr true, t)
    | .new g W => if g < n ∧ t g = none then (call (.new g W)).map fun _ => (.inr true, put t g (some W)) else .ret (.inr false, t)
    | .hand g i => if ∃ W, t g = some W ∧ i ∈ W then (call (.hand g i)).map fun _ => (.inr true, t) else .ret (.inr false, t)
/-- The standard source of the key and n uniform values, with no image public. -/
noncomputable abbrev hidden (n : Nat) := Std.stdSrc S.gen (S.alg (Pt := Pt)).pub (fun _ => Dist.unif S.uX) mkSlot n

end Frm.Pub
