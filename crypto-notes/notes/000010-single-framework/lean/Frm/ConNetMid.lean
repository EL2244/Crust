import Frm.ConNetDef
namespace Frm.Con
open Skel Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

structure LR (Pt In X Y HX HY : Type) where
  F : Front Pt In Y := {}
  kk : Sess Pt In → Pt → X
  key : Option ((Pt → X) × X) := none
  given : List Pt := []
  appr : List (Appr Pt In) := []
  τ : Table HX HY := []
noncomputable def lateAct (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) (u : LR Pt In X Y HX HY) (a : Pt → X) (x : X)
    (i : Pt) : NA Pt In Y → Dist (NC X Y × LR Pt In X Y HX HY)
  | .begin s => if u.F.st s i = .idle ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved u.appr i s.2.1 s.2.2 then
      .pure (.handle u.F.cs.length, { u with F := u.F.begin i s }) else .pure (.no, u)
  | .list s L => match u.F.st s i with
    | .com _ h => if u.F.Labels s L ∧ L i = h then .pure (.tag, { u with F := u.F.list i s L }) else .pure (.no, u)
    | _ => .pure (.no, u)
  | .opn s => match u.F.st s i with
    | .listed _ L => if early = false → u.F.Echoed P s L then (unif S.uX).map fun k =>
        (.img (S.φ k), { u with F := u.F.show i s L (S.φ k), kk := put u.kk s (put (u.kk s) i k) }) else .pure (.no, u)
    | _ => .pure (.no, u)
  | .resp s B => match u.F.st s i with
    | .shown _ L => if (early = true → u.F.Echoed P s L) ∧ u.F.Values s L B then
        (lazy uY u.τ (S.enc (S.φ x) (msum K s.2.1 B) s.2.2)).map fun r =>
          (.val (u.kk s i + smul (S.chal r.1 * Z.lam s.2.1 i) (a i + smul (Z.μ i) x)), { u with F := u.F.to i s (.done L), τ := r.2 })
      else .pure (.no, u)
    | _ => .pure (.no, u)
/-- The rounds in one machine, with each nonce drawn at its opening. -/
noncomputable def lateR (early : Bool) (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY) :
    Res (SH Pt In HX) (SB (Pub Pt Y) HY) (WA Pt In X V Y HX) (WC Pt In X Y HY) where
  σ := LR Pt In X Y HX HY
  init := .pure { kk := fun _ _ => 0 }
  hon u q := match q with
    | .hash x => (lazy uY u.τ x).map fun r => (.y r.1, { u with τ := r.2 })
    | .approve a => .pure (.unit, { u with appr := a :: u.appr })
    | .key i => .pure (.key (if i ∈ u.given then u.key.map fun k => .key (S.φ k.2) else none), u)
  adv u q := match q with
    | .inl (i, x) => (match u.key with
      | some k => if P.cor i = false ∧ i ∈ u.given then (lateAct S early P Z uY u k.1 k.2 i x).map fun r => (.inl r.1, r.2)
          else .pure (.inl .no, u)
      | none => .pure (.inl .no, u))
    | .inr (.inl d) => (match d, u.key with
      | .name a, none => S.gen.map fun x => (.inr (.inl none), { u with key := some (a, x) })
      | .pub, some k => .pure (.inr (.inl (some ((imgSplit S Z.μ).pub k.1 k.2))), u)
      | .give i, some _ => .pure (.inr (.inl none), { u with given := i :: u.given })
      | _, _ => .pure (.inr (.inl none), u))
    | .inr (.inr (.inl c)) => .pure (.inr (.inr (.inl u.F.cs.length)), { u with F := { u.F with cs := u.F.cs ++ [(c.1, some (f c.2))] } })
    | .inr (.inr (.inr (.inl _))) => .pure (.inr (.inr (.inr (.inl u.F.log))), u)
    | .inr (.inr (.inr (.inr x))) => (lazy uY u.τ x).map fun r => (.inr (.inr (.inr (.inr r.1))), { u with τ := r.2 })

structure LC (Pt In X Y HX HY : Type) where
  x : Option X := none
  a : Pt → X
  given : List Pt := []
  appr : List (Appr Pt In) := []
  st : Sess Pt In → Pt → Stage Pt Y := fun _ _ => .idle
  kk : Sess Pt In → Pt → X
  τ : Table HX HY := []
noncomputable def LC.to (u : LC Pt In X Y HX HY) (s : Sess Pt In) (i : Pt) (g : Stage Pt Y) : LC Pt In X Y HX HY :=
  { u with st := put u.st s (put (u.st s) i g) }
noncomputable def lateNet (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) (u : LC Pt In X Y HX HY) (q : RA Pt In X Y) :
    Dist (RC Pt In X Y × LC Pt In X Y HX HY) :=
  match q, u.x with
  | .appr, _ => .pure (.appr u.appr, u)
  | .name a, none => S.gen.map fun x => (.bit true, { u with x := some x, a := a })
  | .pub, some x => .pure (.img (S.φ x), u)
  | .give i, some _ => .pure (.bit true, { u with given := i :: u.given })
  | .begin i s, some _ =>
    if P.cor i = false ∧ i ∈ u.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved u.appr i s.2.1 s.2.2 ∧ u.st s i = .idle then
      .pure (.bit true, u.to s i .com) else .pure (.bit false, u)
  | .list i s d, some _ => if u.st s i = .com then .pure (.bit true, u.to s i (.listed d)) else .pure (.bit false, u)
  | .reveal i s, some _ => (match u.st s i with
    | .listed d => if ∀ j ∈ hon P s.2.1, (u.st s j).list = some d then (unif S.uX).map fun k =>
        (.img (S.φ k), { u with kk := put u.kk s (put (u.kk s) i k) }.to s i (.shown d)) else .pure (.bit false, u)
    | _ => .pure (.bit false, u))
  | .resp i s, some x => (match u.st s i with
    | .shown d => if ∀ j ∈ hon P s.2.1, (u.st s j).open then
        (lazy uY u.τ (S.enc (S.φ x) (total S P s.2.1 (u.kk s) d) s.2.2)).map fun r =>
          (.val (u.kk s i + smul (S.chal r.1 * Z.lam s.2.1 i) (u.a i + smul (Z.μ i) x)), { u with τ := r.2 }.to s i (.done d))
        else .pure (.bit false, u)
    | _ => .pure (.bit false, u))
  | _, _ => .pure (.bit false, u)
/-- The machine cr with the key drawn when the known part is named and each nonce drawn when its image is revealed. -/
noncomputable def lateC (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY) :
    Res (SH Pt In HX) (SB (Pub Pt Y) HY) (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) where
  σ := LC Pt In X Y HX HY
  init := .pure { a := fun _ => 0, kk := fun _ _ => 0 }
  hon u q := match q with
    | .hash x => (lazy uY u.τ x).map fun r => (.y r.1, { u with τ := r.2 })
    | .approve a => .pure (.unit, { u with appr := a :: u.appr })
    | .key i => .pure (.key (if i ∈ u.given then u.x.map fun x => .key (S.φ x) else none), u)
  adv u q := match q with
    | .inl q => (lateNet S P Z uY u (q.under f)).map fun r => (.inl r.1, r.2)
    | .inr (.inl z) => z.elim
    | .inr (.inr x) => (lazy uY u.τ x).map fun r => (.inr (.inr r.1), { u with τ := r.2 })

end Frm.Con
