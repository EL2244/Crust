import Frm.ConDef
import Frm.SigDef
namespace Frm.Con
open Skel Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- **One nonce and no commitments.** The image of the nonce is public. The first reply B lists the images of all members
of W, and after an echo on B the party answers k + c λ_i x_i. -/
noncomputable def oneNonce (lam : List Pt → Pt → K) : LPrg Pt In X Y (Pt → Y) X X Y HX HY where
  law := Dist.unif S.uX
  img := S.φ
  echo _ := true
  step y i W m k x rs := match rs with
    | [B, _] => if B i = S.φ k then .ask (S.enc y (msum K W B) m) fun h => .ret (some (k + smul (S.chal h * lam W i) x))
        else .ret none
    | _ => .ret none

abbrev RoQ (Pt In Y HX : Type) := SH Pt In HX ⊕ ((Pt × LAct Pt In (Pt → Y)) ⊕ (DA Pt ⊕ (Unit ⊕ HX)))
abbrev RoA (Pt In X Y HY : Type) := SB Y HY ⊕ (LA Y X ⊕ (Option (Y ⊕ X) ⊕ (List (Pt × Ctx Pt In (Pt → Y)) ⊕ HY)))
abbrev RoP (Pt In X Y HX HY α : Type) := Prog (RoQ Pt In Y HX) (RoA Pt In X Y HY) α
/-- The honest party h and the corrupt party c, the approved input m and the input m' of the forgery, two values t of the
sum of images, and slots l with weights w and digits that write each challenge as a sum of weights. -/
structure Ros (Pt In K Y : Type) where
  h : Pt
  c : Pt
  m : In
  m' : In
  t : Bool → Y
  l : List Nat
  w : Nat → K
  dig : K → Nat → Bool
  inv : K → K
namespace Ros
variable (A : Ros Pt In K Y)
def hash (x : HX) : RoP Pt In X Y HX HY K := .ask (.inl (.hash x)) fun a => match a with | .inl (.y h) => .ret (S.chal h) | _ => Prog.fail
noncomputable def draws : List Nat → RoP Pt In X Y HX HY (Nat → Y)
  | [] => .ret fun _ => 0
  | a :: l => .ask (.inr (.inl (A.h, .draw a))) fun o => match o with
    | .inr (.inl (.img r)) => (draws l).map fun R => put R a r
    | _ => Prog.fail
/-- The image of c is chosen after R so that the sum is t. -/
noncomputable def images (r t : Y) : Pt → Y := fun j => if j = A.h then r else t + smul (-1 : K) r
noncomputable def answers (B : Nat → Pt → Y) (ρ : Nat → K) : List Nat → RoP Pt In X Y HX HY X
  | [] => .ret 0
  | a :: l => .ask (.inr (.inl (A.h, .begin a [A.h, A.c] A.m (B a)))) fun _ => .ask (.inr (.inl (A.h, .reply a (B a)))) fun o =>
    match o with
    | .inr (.inl (.msg (some z))) => (answers B ρ l).map fun u => smul (ρ a) z + u
    | _ => Prog.fail
/-- With the challenges c at the two values of t: combine the images, hash, and pick t in each session by the digits. -/
noncomputable def combine (lam : List Pt → Pt → K) (y : Y) (x : X) (c : Bool → K) : RoP Pt In X Y HX HY (Pt × In × Y × X) :=
  let ρ a := A.w a * A.inv (c true - c false)
  (A.draws A.l).bind fun R => (hash S (S.enc y (msum K A.l fun a => smul (ρ a) (R a)) A.m')).bind fun e =>
    (A.answers (fun a => A.images (R a) (A.t (A.dig (e - ksum A.l fun a => ρ a * c false) a))) ρ A.l).map fun z =>
      (A.h, A.m', msum K A.l fun a => smul (ρ a) (R a), z + smul (e * lam [A.h, A.c] A.c) x)
/-- **The ROS adversary** of Benhamouda, Lepoint, Loss, Orrù and Raykova. Only m is approved. -/
noncomputable def adv (lam : List Pt → Pt → K) : RoP Pt In X Y HX HY (Pt × In × Y × X) :=
  .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl (.give A.h)))) fun _ =>
  .ask (.inl (.approve (A.h, A.m, none))) fun _ =>
  .ask (.inr (.inr (.inl .pub))) fun p => .ask (.inr (.inr (.inl (.show A.c)))) fun s => match p, s with
    | .inr (.inr (.inl (some (.inl y)))), .inr (.inr (.inl (some (.inr x)))) =>
      (hash S (S.enc y (A.t false) A.m)).bind fun c₀ => (hash S (S.enc y (A.t true) A.m)).bind fun c₁ =>
        A.combine S lam y x fun b => if b then c₁ else c₀
    | _, _ => Prog.fail
end Ros

end Frm.Con
