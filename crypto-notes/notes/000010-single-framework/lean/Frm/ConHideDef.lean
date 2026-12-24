import Frm.ConNetDef
import Frm.ConRushDef
namespace Frm.Con
open Skel Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

inductive Flaw | noHide | noBind
inductive WkA (Lab Y : Type) | commit (l : Lab) (y : Y) | read (h : Nat) | change (h : Nat) (y : Y)
/-- **Commitments with a flaw.** Without hiding the adversary reads the value of a commitment. Without binding it changes the
value of a commitment in the name of a corrupt party. -/
noncomputable def weak (w : Flaw) (cor : Pt → Bool) : Res (CH (CLab Pt In) Y) (Nat ⊕ Bool) (WkA (CLab Pt In) Y) (Nat ⊕ Option Y) :=
  { coms (CLab Pt In) (id : Y → Y) with adv := fun (s : List (Com (CLab Pt In) Y)) q => match q, w with
    | .commit l y, _ => .pure (.inl s.length, s ++ [⟨l, y, true⟩])
    | .read h, .noHide => .pure (.inr (s[h]?.map (·.val)), s)
    | .change h y, .noBind => .pure (.inr none, s.modify h fun c => if cor c.lab.1 then { c with val := y } else c)
    | _, _ => .pure (.inr none, s) }
/-- The signers of rounds on a dealer, such commitments, ideal tags and H. -/
noncomputable def weakRounds (w : Flaw) (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (D : Dist (Y × (Pt → X))) (uY : List HY) :=
  (signers S early lam P).on ((dealer (withImages S D) P.cor).par ((weak w P.cor).par ((tags P.cor (Echo Pt In)).par (oracle uY))))

namespace Weak
abbrev Q (Pt In Y HX : Type) := SH Pt In HX ⊕ ((Pt × NA Pt In Y) ⊕ (DA Pt ⊕ (WkA (CLab Pt In) Y ⊕ (Unit ⊕ HX))))
abbrev B (Pt In X Y HY : Type) :=
  SB (Pub Pt Y) HY ⊕ (NC X Y ⊕ (Option (PK Pt Y ⊕ X) ⊕ ((Nat ⊕ Option Y) ⊕ (List (Pt × Echo Pt In) ⊕ HY))))
abbrev WP (Pt In X Y HX HY α : Type) := Prog (Q Pt In Y HX) (B Pt In X Y HY) α
variable (A : Ros Pt In K Y) (w : Flaw)
def ses (a : Nat) : Sess Pt In := (a, [A.h, A.c], A.m)
def step (x : NA Pt In Y) : WP Pt In X Y HX HY (NC X Y) :=
  .ask (.inr (.inl (A.h, x))) fun o => match o with | .inr (.inl o) => .ret o | _ => Prog.fail
def com (q : WkA (CLab Pt In) Y) : WP Pt In X Y HX HY (Nat ⊕ Option Y) :=
  .ask (.inr (.inr (.inr (.inl q)))) fun o => match o with | .inr (.inr (.inr (.inl o))) => .ret o | _ => Prog.fail
def hash (x : HX) : WP Pt In X Y HX HY K := .ask (.inl (.hash x)) fun a => match a with | .inl (.y h) => .ret (S.chal h) | _ => Prog.fail
/-- Commit to d in the name of c, deliver the list with the commitment n of h, and let h open. -/
noncomputable def deliver (a n : Nat) (d : Y) : WP Pt In X Y HX HY (NC X Y × (Pt → Nat)) :=
  (com (.commit (A.c, ses A a) d)).bind fun o =>
    let L := fun j => if j = A.h then n else match o with | .inl n' => n' | _ => 0
    (step A (.list (ses A a) L)).bind fun _ => (step A (.opn (ses A a))).map (·, L)
/-- Learn the image of h in session a while the image of c is still free. -/
noncomputable def first (a : Nat) : WP Pt In X Y HX HY (Y × (Pt → Nat)) := (step A (.begin (ses A a))).bind fun o => match o, w with
  | .handle n, .noHide => (com (.read n)).map fun r => (match r with | .inr (some y) => y | _ => 0, fun _ => n)
  | .handle n, .noBind => (deliver A a n 0).map fun r => (match r.1 with | .img y => y | _ => 0, r.2)
  | _, _ => Prog.fail
/-- Fix the image of c, and get the response on the images B. -/
noncomputable def second (a : Nat) (L : Pt → Nat) (B : Pt → Y) : WP Pt In X Y HX HY X :=
  (match w with
    | .noHide => (deliver A a (L A.h) (B A.c)).map fun _ => ()
    | .noBind => (com (.change (L A.c) (B A.c))).map fun _ => ()).bind fun _ =>
  (step A (.resp (ses A a) B)).map fun (o : NC X Y) => match o with | .val z => z | _ => 0
noncomputable def firsts : List Nat → WP Pt In X Y HX HY (Nat → Y × (Pt → Nat))
  | [] => .ret fun _ => (0, fun _ => 0)
  | a :: l => (first A w a).bind fun r => (firsts l).map fun R => put R a r
noncomputable def seconds (L : Nat → Pt → Nat) (B : Nat → Pt → Y) (ρ : Nat → K) : List Nat → WP Pt In X Y HX HY X
  | [] => .ret 0
  | a :: l => (second A w a (L a) (B a)).bind fun z => (seconds L B ρ l).map fun u => smul (ρ a) z + u
noncomputable def combine (lam : List Pt → Pt → K) (y : Y) (x : X) (c : Bool → K) : WP Pt In X Y HX HY (Pt × In × Y × X) :=
  let ρ a := A.w a * A.inv (c true - c false)
  (firsts A w A.l).bind fun R => (hash S (S.enc y (msum K A.l fun a => smul (ρ a) (R a).1) A.m')).bind fun e =>
    (seconds A w (fun a => (R a).2) (fun a => A.images (R a).1 (A.t (A.dig (e - ksum A.l fun a => ρ a * c false) a))) ρ A.l).map fun z =>
      (A.h, A.m', msum K A.l fun a => smul (ρ a) (R a).1, z + smul (e * lam [A.h, A.c] A.c) x)
/-- **The ROS adversary** on commitments with the flaw w. Only m is approved. -/
noncomputable def adv (lam : List Pt → Pt → K) : WP Pt In X Y HX HY (Pt × In × Y × X) :=
  .ask (.inr (.inr (.inl .start))) fun _ => .ask (.inr (.inr (.inl (.give A.h)))) fun _ =>
  .ask (.inl (.approve (A.h, A.m, none))) fun _ =>
  .ask (.inr (.inr (.inl .pub))) fun p => .ask (.inr (.inr (.inl (.show A.c)))) fun s => match p, s with
    | .inr (.inr (.inl (some (.inl y)))), .inr (.inr (.inl (some (.inr x)))) =>
      (hash S (S.enc y.1 (A.t false) A.m)).bind fun c₀ => (hash S (S.enc y.1 (A.t true) A.m)).bind fun c₁ =>
        combine S A w lam y.1 x fun b => if b then c₁ else c₀
    | _, _ => Prog.fail
end Weak

end Frm.Con
