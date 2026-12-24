import Frm.SigKo
import Frm.LssAlg
namespace Frm.Con
open Skel Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

abbrev Sess (Pt In : Type) := Nat × List Pt × In
inductive Stage (Pt Y : Type) | idle | com | listed (d : Pt → Y) | shown (d : Pt → Y) | done (d : Pt → Y)
def Stage.list {Pt Y : Type} : Stage Pt Y → Option (Pt → Y) | .listed d => some d | .shown d => some d | .done d => some d | _ => none
def Stage.open {Pt Y : Type} : Stage Pt Y → Bool | .shown _ => true | .done _ => true | _ => false
inductive RA (Pt In X Y : Type)
  | appr | pub | name (a : Pt → X) | give (i : Pt)
  | begin (i : Pt) (s : Sess Pt In) | list (i : Pt) (s : Sess Pt In) (d : Pt → Y) | reveal (i : Pt) (s : Sess Pt In) | resp (i : Pt) (s : Sess Pt In)
inductive RC (Pt In X Y : Type) | appr (l : List (Appr Pt In)) | bit (b : Bool) | img (r : Y) | val (z : X)
structure RSt (Pt In X Y : Type) where
  x : Option X := none
  a : Pt → X
  given : List Pt := []
  appr : List (Appr Pt In) := []
  k : Sess Pt In → Option (Pt → X) := fun _ => none
  st : Sess Pt In → Pt → Stage Pt Y := fun _ _ => .idle
/-- Shares are a i + μ i x, and lam W gives the weights of the set W. -/
structure Shr (Pt K : Type) where
  μ : Pt → K
  lam : List Pt → Pt → K
def hon (P : Pol Pt) (W : List Pt) : List Pt := W.filter fun j => !P.cor j
def bad (P : Pol Pt) (W : List Pt) : List Pt := W.filter P.cor
/-- Allowed sets have no repeats, and their honest members carry the whole key: the sum of their coefficients acts on X as 1. -/
def Shr.Ok (Z : Shr Pt K) (X : Type) [Mod K X] (P : Pol Pt) : Prop :=
  ∀ W, P.ok W → W.Nodup ∧ (hon P W ≠ [] → ∀ x : X, smul (ksum (hon P W) fun j => Z.lam W j * Z.μ j) x = x)
noncomputable def coins (W : List Pt) : Dist (Pt → X) := prodF (fun _ => Dist.unif S.uX) (fun _ => 0) W
/-- The sum of all committed images. -/
def total (P : Pol Pt) (W : List Pt) (k : Pt → X) (d : Pt → Y) : Y := msum K (hon P W) (fun j => S.φ (k j)) + msum K (bad P W) d
noncomputable def RSt.to (t : RSt Pt In X Y) (s : Sess Pt In) (i : Pt) (g : Stage Pt Y) : RSt Pt In X Y := { t with st := put t.st s (put (t.st s) i g) }

noncomputable def crP (P : Pol Pt) (Z : Shr Pt K) : Proto (SH Pt In HX) (SB (Pub Pt Y) HY) (RA Pt In X Y) (RC Pt In X Y) (Unit ⊕ HX) (X ⊕ HY) where
  τ := RSt Pt In X Y
  t0 := { a := fun _ => 0 }
  hon t q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, t)
    | .approve a => .ret (.unit, { t with appr := a :: t.appr })
    | .key i => .ret (.key (if i ∈ t.given then t.x.map fun x => .key (S.φ x) else none), t)
  net t q := match q, t.x with
    | .appr, _ => .ret (.appr t.appr, t)
    | .name a, none => (inL (call ())).map fun x => (.bit true, { t with x := some x, a := a })
    | .pub, some x => .ret (.img (S.φ x), t)
    | .give i, some _ => .ret (.bit true, { t with given := i :: t.given })
    | .begin i s, some _ =>
      if P.cor i = false ∧ i ∈ t.given ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved t.appr i s.2.1 s.2.2 ∧ t.st s i = .idle then
        (match t.k s with
        | none => .coin (coins S (hon P s.2.1)) fun k => .ret (.bit true, { t with k := put t.k s (some k) }.to s i .com)
        | some _ => .ret (.bit true, t.to s i .com))
      else .ret (.bit false, t)
    | .list i s d, some _ => if t.st s i = .com then .ret (.bit true, t.to s i (.listed d)) else .ret (.bit false, t)
    | .reveal i s, some _ => (match t.st s i, t.k s with
      | .listed d, some k => if ∀ j ∈ hon P s.2.1, (t.st s j).list = some d then .ret (.img (S.φ (k i)), t.to s i (.shown d))
          else .ret (.bit false, t)
      | _, _ => .ret (.bit false, t))
    | .resp i s, some x => (match t.st s i, t.k s with
      | .shown d, some k => if ∀ j ∈ hon P s.2.1, (t.st s j).open then
          (inR (call (S.enc (S.φ x) (total S P s.2.1 k d) s.2.2))).map fun h =>
            (.val (k i + smul (S.chal h * Z.lam s.2.1 i) (t.a i + smul (Z.μ i) x)), t.to s i (.done d))
          else .ret (.bit false, t)
      | _, _ => .ret (.bit false, t))
    | _, _ => .ret (.bit false, t)
/-- The key. -/
def keyR : Res Unit X Empty Empty := ⟨X, S.gen, fun x _ => .pure (x, x), fun _ q => q.elim⟩
/-- **Commit, echo, reveal, respond.** -/
noncomputable def cr (P : Pol Pt) (Z : Shr Pt K) (uY : List HY) := (crP S P Z).on ((keyR S).par (oracle uY))

inductive OA (Pt In Y HX : Type) | hash (x : HX) | appr | pub | give (i : Pt) | sign (m : In) (d : Y)
inductive OC (Pt In X Y HY : Type) | y (h : HY) | appr (l : List (Appr Pt In)) | pub (y : Y) | unit | sig (r : Y) (z : X)
/-- **The signer with an offset.** -/
noncomputable def offs (P : Pol Pt) (uY : List HY) : Res (SH Pt In HX) (SB (Pub Pt Y) HY) (OA Pt In Y HX) (OC Pt In X Y HY) where
  σ := X × Table HX HY × List (Appr Pt In) × List Pt
  init := S.gen.map fun x => (x, [], [], [])
  hon s q := match q with
    | .hash x => (lazy uY s.2.1 x).map fun r => (.y r.1, (s.1, r.2, s.2.2))
    | .approve a => .pure (.unit, (s.1, s.2.1, a :: s.2.2.1, s.2.2.2))
    | .key i => .pure (.key (if i ∈ s.2.2.2 then some (.key (S.φ s.1)) else none), s)
  adv s q := match q with
    | .hash x => (lazy uY s.2.1 x).map fun r => (.y r.1, (s.1, r.2, s.2.2))
    | .appr => .pure (.appr s.2.2.1, s)
    | .pub => .pure (.pub (S.φ s.1), s)
    | .give i => .pure (.unit, (s.1, s.2.1, s.2.2.1, i :: s.2.2.2))
    | .sign m d => if P.Signed true s.2.2.1 m then (Dist.unif S.uX).bind fun k =>
        (lazy uY s.2.1 (S.enc (S.φ s.1) (S.φ k + d) m)).map fun r => (.sig (S.φ k) (k + smul (S.chal r.1) s.1), (s.1, r.2, s.2.2))
      else .zero

end Frm.Con
