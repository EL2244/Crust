import Frm.ConCr
import Frm.ConRevGen
namespace Frm.Con
open Skel Skel.Prog Skel.Dist Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- Values with sum zero over the list: uniform for all members but the first. -/
noncomputable def zs : List Pt → Dist (Pt → X)
  | [] => .pure fun _ => 0
  | i :: l => (coins S l).map fun u => setAt u i (smul (-1 : K) (msum K l u))
structure QSt (Pt In X Y : Type) where
  named : Bool := false
  a : Pt → X
  given : List Pt := []
  st : Sess Pt In → Pt → Stage Pt Y := fun _ _ => .idle
  /-- the answer (R, z) of the signer and the values u -/
  w : Sess Pt In → Option (Y × X × (Pt → X)) := fun _ => none
noncomputable def QSt.to (t : QSt Pt In X Y) (s : Sess Pt In) (i : Pt) (g : Stage Pt Y) : QSt Pt In X Y :=
  { t with st := put t.st s (put (t.st s) i g) }
def Shr.ν (Z : Shr Pt K) (W : List Pt) (j : Pt) : K := Z.lam W j * Z.μ j
abbrev QP (Pt In X Y HX HY α : Type) := Prog (OA Pt In Y HX) (OC Pt In X Y HY) α

noncomputable def simNet (P : Pol Pt) (Z : Shr Pt K) (t : QSt Pt In X Y) : RA Pt In X Y → QP Pt In X Y HX HY (RC Pt In X Y × QSt Pt In X Y)
  | .appr => .ask .appr fun c => match c with | .appr l => .ret (.appr l, t) | _ => Prog.fail
  | .name a => if t.named then .ret (.bit false, t) else .ret (.bit true, { t with named := true, a := a })
  | .pub => if t.named then .ask .pub fun c => match c with | .pub y => .ret (.img y, t) | _ => Prog.fail else .ret (.bit false, t)
  | .give i => if t.named then .ask (.give i) fun _ => .ret (.bit true, { t with given := i :: t.given }) else .ret (.bit false, t)
  | .begin i s => if t.named then .ask .appr fun c => match c with
      | .appr l => if P.cor i = false ∧ i ∈ t.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved l i s.2.1 s.2.2 ∧ t.st s i = .idle then
          .ret (.bit true, t.to s i .com) else .ret (.bit false, t)
      | _ => Prog.fail
      else .ret (.bit false, t)
  | .list i s d => if t.named = true ∧ t.st s i = .com then .ret (.bit true, t.to s i (.listed d)) else .ret (.bit false, t)
  | .reveal i s => match t.st s i with
    | .listed d => if t.named = true ∧ ∀ j ∈ hon P s.2.1, (t.st s j).list = some d then (match t.w s with
        | some w => .ret (.img (S.φ (w.2.2 i) + smul (Z.ν s.2.1 i) w.1), t.to s i (.shown d))
        | none => .ask (.sign s.2.2 (msum K (bad P s.2.1) d)) fun c => match c with
          | .sig r z => .coin (zs S (hon P s.2.1)) fun u =>
              .ret (.img (S.φ (u i) + smul (Z.ν s.2.1 i) r), { t with w := put t.w s (some (r, z, u)) }.to s i (.shown d))
          | _ => Prog.fail)
        else .ret (.bit false, t)
    | _ => .ret (.bit false, t)
  | .resp i s => match t.st s i, t.w s with
    | .shown d, some w => if t.named = true ∧ ∀ j ∈ hon P s.2.1, (t.st s j).open then .ask .pub fun c => match c with
        | .pub y => .ask (.hash (S.enc y (w.1 + msum K (bad P s.2.1) d) s.2.2)) fun c => match c with
          | .y h => .ret (.val (w.2.2 i + smul (S.chal h * Z.lam s.2.1 i) (t.a i) + smul (Z.ν s.2.1 i) w.2.1), t.to s i (.done d))
          | _ => Prog.fail
        | _ => Prog.fail
        else .ret (.bit false, t)
    | _, _ => .ret (.bit false, t)
/-- **The simulator.** -/
noncomputable def simCr (P : Pol Pt) (Z : Shr Pt K) :
    Simu (RA Pt In X Y ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) (OA Pt In Y HX) (OC Pt In X Y HY) where
  τ := QSt Pt In X Y
  t0 := { a := fun _ => 0 }
  step t q := match q with
    | .inl q => (simNet S P Z t q).map fun r => (.inl r.1, r.2)
    | .inr (.inl e) => e.elim
    | .inr (.inr x) => .ask (.hash x) fun c => match c with | .y h => .ret (.inr (.inr h), t) | _ => Prog.fail

abbrev CrSt (Pt In X Y HX HY : Type) := RSt Pt In X Y × X × Table HX HY
noncomputable def stp (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) (e : Bool) (u : CrSt Pt In X Y HX HY) (q : RA Pt In X Y) :
    Dist (RC Pt In X Y × CrSt Pt In X Y HX HY) :=
  match q, u.1.x with
  | .appr, _ => .pure (.appr u.1.appr, u)
  | .name a, none => .pure (.bit true, ({ u.1 with x := some u.2.1, a := a }, u.2))
  | .pub, some x => .pure (.img (S.φ x), u)
  | .give i, some _ => .pure (.bit true, ({ u.1 with given := i :: u.1.given }, u.2))
  | .begin i s, some _ =>
    if P.cor i = false ∧ i ∈ u.1.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved u.1.appr i s.2.1 s.2.2 ∧ u.1.st s i = .idle then
      (if e = true ∧ u.1.k s = none then
        (coins S (hon P s.2.1)).map fun k => (.bit true, ({ u.1 with k := put u.1.k s (some k) }.to s i .com, u.2))
      else .pure (.bit true, (u.1.to s i .com, u.2)))
    else .pure (.bit false, u)
  | .list i s d, some _ => if u.1.st s i = .com then .pure (.bit true, (u.1.to s i (.listed d), u.2)) else .pure (.bit false, u)
  | .reveal i s, some x => (match u.1.st s i, u.1.k s with
    | .listed d, some k => if ∀ j ∈ hon P s.2.1, (u.1.st s j).list = some d then
        .pure (.img (S.φ (k i)), (u.1.to s i (.shown d), u.2)) else .pure (.bit false, u)
    | .listed d, none => if e = false ∧ ∀ j ∈ hon P s.2.1, (u.1.st s j).list = some d then
        (coins S (hon P s.2.1)).bind fun k => (lazy uY u.2.2 (S.enc (S.φ x) (total S P s.2.1 k d) s.2.2)).map fun r =>
          (.img (S.φ (k i)), ({ u.1 with k := put u.1.k s (some k) }.to s i (.shown d), u.2.1, r.2))
        else .pure (.bit false, u)
    | _, _ => .pure (.bit false, u))
  | .resp i s, some x => (match u.1.st s i, u.1.k s with
    | .shown d, some k => if ∀ j ∈ hon P s.2.1, (u.1.st s j).open then
        (lazy uY u.2.2 (S.enc (S.φ x) (total S P s.2.1 k d) s.2.2)).map fun r =>
          (.val (k i + smul (S.chal r.1 * Z.lam s.2.1 i) (u.1.a i + smul (Z.μ i) x)), (u.1.to s i (.done d), u.2.1, r.2))
        else .pure (.bit false, u)
    | _, _ => .pure (.bit false, u))
  | _, _ => .pure (.bit false, u)
noncomputable def crD (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) (e : Bool) :
    Res (SH Pt In HX) (SB (Pub Pt Y) HY) (RA Pt In X Y ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) where
  σ := CrSt Pt In X Y HX HY
  init := S.gen.map fun x => ({ a := fun _ => 0 }, x, [])
  hon u q := match q with
    | .hash x => (lazy uY u.2.2 x).map fun r => (.y r.1, (u.1, u.2.1, r.2))
    | .approve a => .pure (.unit, ({ u.1 with appr := a :: u.1.appr }, u.2))
    | .key i => .pure (.key (if i ∈ u.1.given then u.1.x.map fun x => .key (S.φ x) else none), u)
  adv u q := match q with
    | .inl q => (stp S P Z uY e u q).map fun r => (.inl r.1, r.2)
    | .inr (.inl z) => z.elim
    | .inr (.inr x) => (lazy uY u.2.2 x).map fun r => (.inr (.inr r.1), (u.1, u.2.1, r.2))

variable (P : Pol Pt) (Z : Shr Pt K) (uY : List HY)
theorem key_call {α : Type} (f : X → α) (x0 : X) (τ : Table HX HY) (G) :
    (((inL (call ())).map f).run ((keyR S).par (oracle uY)).hon (x0, τ)).E G = G (f x0, (x0, τ)) := by
  refine (E_run_map _ _ _ _ _).trans ?_
  refine (E_inL (st := ((keyR S).par (oracle uY)).hon) (s1 := (keyR S).hon) (fun s => (s, τ)) (fun _ _ _ => E_map _ _ _) _ x0 _).trans ?_
  refine (E_call _ _ _ _).trans ?_
  exact E_pure _ _
theorem hash_call {α : Type} (f : HY → α) (z : HX) (x0 : X) (τ : Table HX HY) (G) :
    (((inR (call z)).map f).run ((keyR S).par (oracle uY)).hon (x0, τ)).E G = (lazy uY τ z).E fun r => G (f r.1, (x0, r.2)) := by
  refine (E_run_map _ _ _ _ _).trans ?_
  refine (E_inR (st := ((keyR S).par (oracle uY)).hon) (s1 := (oracle uY).hon) (fun s => (x0, s)) (fun _ _ _ => E_map _ _ _) _ τ _).trans ?_
  exact E_call _ _ _ _
theorem net_eq (u : CrSt Pt In X Y HX HY) (q : RA Pt In X Y) (G) :
    (((crP S P Z).net u.1 q).run ((keyR S).par (oracle uY)).hon u.2).E (fun r => G (r.1.1, (r.1.2, r.2))) =
      (stp S P Z uY true u q).E G := by
  obtain ⟨t, x0, τ⟩ := u
  have R : ∀ y : RC Pt In X Y × RSt Pt In X Y, ((Prog.ret y).run ((keyR S).par (oracle uY)).hon (x0, τ)).E
      (fun r => G (r.1.1, (r.1.2, r.2))) = (Dist.pure (y.1, (y.2, x0, τ))).E G := fun y => (E_ret _ _ _ _).trans (E_pure _ G).symm
  cases hx : t.x with
  | none =>
    cases q <;> simp only [crP, stp, hx]
    case name a => exact (key_call S uY _ _ _ _).trans (E_pure _ G).symm
    all_goals exact R _
  | some x =>
    cases q <;> simp only [crP, stp, hx]
    case begin i s =>
      by_cases c : P.cor i = false ∧ i ∈ t.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved t.appr i s.2.1 s.2.2 ∧ t.st s i = .idle
      · rw [if_pos c, if_pos c]
        cases hk : t.k s with
        | none => rw [if_pos ⟨trivial, rfl⟩]; exact (E_coin _ _ _ _ _).trans ((E_congr _ fun _ => E_ret _ _ _ _).trans (E_map _ _ _).symm)
        | some k => rw [if_neg (by simp)]; exact R _
      · rw [if_neg c, if_neg c]; exact R _
    case list i s d =>
      by_cases c : t.st s i = .com
      · rw [if_pos c, if_pos c]; exact R _
      · rw [if_neg c, if_neg c]; exact R _
    case reveal i s =>
      cases t.st s i <;> cases t.k s <;> simp only []
      case listed.none d => rw [if_neg (by simp)]; exact R _
      case listed.some d k =>
        by_cases c : ∀ j ∈ hon P s.2.1, (t.st s j).list = some d
        · rw [if_pos c, if_pos c]; exact R _
        · rw [if_neg c, if_neg c]; exact R _
      all_goals exact R _
    case resp i s =>
      cases t.st s i <;> cases t.k s <;> simp only []
      case shown.some d k =>
        by_cases c : ∀ j ∈ hon P s.2.1, (t.st s j).open = true
        · rw [if_pos c, if_pos c]; exact (hash_call S uY _ _ _ _ _).trans (E_map _ _ _).symm
        · rw [if_neg c, if_neg c]; exact R _
      all_goals exact R _
    all_goals exact R _
theorem sys_eq (u : CrSt Pt In X Y HX HY) (q) (G : _ × CrSt Pt In X Y HX HY → Rat) :
    ((cr S P Z uY).sys.step u q).E G = ((crD S P Z uY true).sys.step u q).E G := by
  obtain ⟨t, x0, τ⟩ := u
  unfold cr
  refine (?_ : _ = _)
  rcases q with (x | a | i) | q | z | x
  · refine (E_map _ _ _).trans ?_
    refine (E_wrap _ _ _ _ _ _).trans ?_
    refine (hash_call S uY _ _ _ _ _).trans (Eq.symm ?_)
    refine (E_map _ _ _).trans ?_
    dsimp only [crD]; exact E_map _ _ _
  · refine (E_map _ _ _).trans ?_
    refine (E_wrap _ _ _ _ _ _).trans ?_
    refine (E_ret _ _ _ _).trans (Eq.symm ?_)
    refine (E_map _ _ _).trans ?_
    exact E_pure _ _
  · refine (E_map _ _ _).trans ?_
    refine (E_wrap _ _ _ _ _ _).trans ?_
    refine (E_ret _ _ _ _).trans (Eq.symm ?_)
    refine (E_map _ _ _).trans ?_
    exact E_pure _ _
  · refine (E_map _ _ _).trans ?_
    dsimp only [Proto.on]
    refine (E_map _ _ _).trans ?_
    refine (E_wrap _ _ _ _ _ _).trans ?_
    refine (net_eq S P Z uY (t, x0, τ) q fun r => G (.inr (.inl r.1), r.2)).trans (Eq.symm ?_)
    refine (E_map _ _ _).trans ?_
    dsimp only [crD]; exact E_map _ _ _
  · exact z.elim
  · refine (E_map _ _ _).trans ?_
    dsimp only [Proto.on, Res.par, oracle]
    refine (E_map _ _ _).trans ?_
    refine (E_map _ _ _).trans (Eq.symm ?_)
    refine (E_map _ _ _).trans ?_
    dsimp only [crD]; exact E_map _ _ _

end Frm.Con
