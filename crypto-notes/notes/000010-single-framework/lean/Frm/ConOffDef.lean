import Frm.ConCr
namespace Frm.Con
open Skel Comp Classical Lean.Grind Frm.Sig
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

abbrev OQ (Pt In Y HX : Type) := SH Pt In HX ⊕ OA Pt In Y HX
abbrev OB (Pt In X Y HY : Type) := SB (Pub Pt Y) HY ⊕ OC Pt In X Y HY
/-- What the forger keeps: its table of H, the approvals and the parties that hold the key. -/
abbrev OSt (Pt In HX HY : Type) := Table HX HY × List (Appr Pt In) × List Pt
noncomputable def hashO (τ : Table HX HY) (x : HX) : Prog HX HY (HY × Table HX HY) :=
  match look τ x with
  | some h => .ret (h, τ)
  | none => .ask x fun h => .ret (h, (x, h) :: τ)
/-- One call of T. The forger draws h and z, puts R = φ z − c y, sets H at (y, R + d, m), and gives up if this point has a value. -/
noncomputable def implO (uY : List HY) (y : Y) (s : OSt Pt In HX HY) : OQ Pt In Y HX → Prog HX HY (OB Pt In X Y HY × OSt Pt In HX HY)
  | .inl (.hash x) => (hashO s.1 x).map fun r => (.inl (.y r.1), (r.2, s.2))
  | .inl (.approve a) => .ret (.inl .unit, (s.1, a :: s.2.1, s.2.2))
  | .inl (.key i) => .ret (.inl (.key (if i ∈ s.2.2 then some (.key y) else none)), s)
  | .inr (.hash x) => (hashO s.1 x).map fun r => (.inr (.y r.1), (r.2, s.2))
  | .inr .appr => .ret (.inr (.appr s.2.1), s)
  | .inr .pub => .ret (.inr (.pub y), s)
  | .inr (.give i) => .ret (.inr .unit, (s.1, s.2.1, i :: s.2.2))
  | .inr (.sign m d) => .coin (Dist.unif uY) fun h => .coin (Dist.unif S.uX) fun z =>
      if look s.1 (S.enc y (com S y (h, z) + d) m) = none then
        .ret (.inr (.sig (com S y (h, z)) z), ((S.enc y (com S y (h, z) + d) m, h) :: s.1, s.2))
      else Prog.fail
/-- **The key-only forger.** It runs T once and outputs its message and signature. -/
noncomputable def toKoO (uY : List HY) (T : Prog (OQ Pt In Y HX) (OB Pt In X Y HY) (Pt × In × Y × X)) (y : Y) :
    Prog HX HY (In × Y × X) := (T.via (implO S uY y) ([], [], [])).map fun r => r.1.2
/-- Calls of H at either interface, and calls of sign. -/
def oH : OQ Pt In Y HX → Nat | .inl (.hash _) => 1 | .inr (.hash _) => 1 | _ => 0
def oS : OQ Pt In Y HX → Nat | .inr (.sign _ _) => 1 | _ => 0

/-- The signer with the offset φ e, for a preimage e that the adversary names. -/
noncomputable def offsP (P : Pol Pt) (uY : List HY) : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (OA Pt In X HX) (OC Pt In X Y HY) where
  σ := (offs S P uY).σ
  init := (offs S P uY).init
  hon := (offs S P uY).hon
  adv s q := (offs S P uY).adv s (match q with
    | .hash x => .hash x | .appr => .appr | .pub => .pub | .give i => .give i | .sign m e => .sign m (S.φ e))
/-- It asks the single-party signer, and takes the offset off both parts of the signature. -/
def simP : Simu (OA Pt In X HX) (OC Pt In X Y HY) (FA Pt In HX) (FC Pt (Pub Pt Y) In (Y × X) HY) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .hash x => (call (.hash x)).map fun c => (match c with | .y h => .y h | _ => .unit, ())
    | .appr => (call .appr).map fun c => (match c with | .appr l => .appr l | _ => .unit, ())
    | .pub => (call .pub).map fun c => (match c with | .pub (.key y) => .pub y | _ => .unit, ())
    | .give i => (call (.give i)).map fun _ => (.unit, ())
    | .sign m e => (call (.eval m)).map fun c =>
        (match c with | .out o => .sig (o.1 + smul (-1 : K) (S.φ e)) (o.2 + smul (-1 : K) e) | _ => .unit, ())

end Frm.Con
