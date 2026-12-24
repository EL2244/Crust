import Frm.SigDef
namespace Frm.Sig
open Skel Classical Lean.Grind
open Frm.Mod (smul)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- The images of the values with an even number are public. -/
def even (g : Nat) : Bool := g % 2 == 0
/-- What the forger keeps: its table of H, the public state, and a hash value and a response for each presignature. -/
structure BSt (Pt X Y In HX HY : Type) where
  τ : Table HX HY := []
  appr : List (Appr Pt In) := []
  given : List Pt := []
  held : List (Pt × Nat) := []
  sets : Nat → Option (List Pt) := fun _ => none
  hand : List (Nat × Pt) := []
  ph : Nat × Option In → Option (In × List (Y × X)) := fun _ => none
  k : Nat → Option (HY × X) := fun _ => none
/-- φ z − c y. -/
def com (y : Y) (e : HY × X) : Y := S.φ e.2 + smul (-S.chal e.1) y
def BSt.pub (s : BSt Pt X Y In HX HY) (y : Y) : Nat → Pub Pt Y
  | 0 => .key y
  | g + 1 => .slot ((s.sets g).getD []) (if even g then (s.k (g / 2)).map (com S y) else none)
def BSt.has (s : BSt Pt X Y In HX HY) (i : Pt) : Nat → Prop
  | 0 => i ∈ s.given
  | g + 1 => (g, i) ∈ s.hand
def BSt.Ready (P : Pol Pt) (s : BSt Pt X Y In HX HY) (a : Nat) (m : In) : Prop :=
  ∃ W, s.sets (2 * a) = some W ∧ s.sets (2 * a + 1) = some W ∧ P.Signed true s.appr m ∧
    ∃ i, P.cor i = false ∧ ∀ g ∈ [0, 2 * a + 1, 2 * a + 2], (i, g) ∈ s.held
noncomputable def hashB (s : BSt Pt X Y In HX HY) (x : HX) : Prog HX HY (HY × BSt Pt X Y In HX HY) :=
  match look s.τ x with
  | some h => .ret (h, s)
  | none => .ask x fun h => .ret (h, { s with τ := (x, h) :: s.τ })

abbrev Qy (Pt In HX : Type) := SH Pt In HX ⊕ IA Pt In HX
abbrev An (Pt X Y In HY : Type) := SB (Pub Pt Y) HY ⊕ IC Pt X Y In HY
/-- One call of T. The forger sets H at (y, R + φ γ, m) when the seed γ opens, and gives up if this point has a value. -/
noncomputable def implB (P : Pol Pt) (uY : List HY) (n : Nat) (y : Y) (s : BSt Pt X Y In HX HY) :
    Qy Pt In HX → Prog HX HY (An Pt X Y In HY × BSt Pt X Y In HX HY)
  | .inl (.hash x) => (hashB s x).map fun r => (.inl (.y r.1), r.2)
  | .inl (.approve a) => .ret (.inl .unit, { s with appr := a :: s.appr })
  | .inl (.key i) => .ret (.inl (.key (if i ∈ s.given then some (.key y) else none)), s)
  | .inr (.inl .appr) => .ret (.inr (.inl (.appr s.appr)), s)
  | .inr (.inl (.hold i g)) => if s.has i g then .ret (.inr (.inl (.pub (some (s.pub S y g)))), { s with held := (i, g) :: s.held })
      else .ret (.inr (.inl (.pub none)), s)
  | .inr (.inl (.bind a m)) => if s.ph (a, none) = none ∧ s.Ready P a m then
      .ret (.inr (.inl (.bit true)), { s with ph := put s.ph (a, none) (some (m, [])) }) else .ret (.inr (.inl (.bit false)), s)
  | .inr (.inl (.opn a _)) => match s.ph (a, none), s.k a with
    | some (m, []), some e => .coin (Dist.unif S.uX) fun d =>
        if look s.τ (S.enc y (com S y e + S.φ d) m) = none then .ret (.inr (.inl (.val (some (0, d)))),
          { s with τ := (S.enc y (com S y e + S.φ d) m, e.1) :: s.τ, ph := put s.ph (a, none) (some (m, [(0, d)])) })
        else Prog.fail
    | some (m, [d]), some e => .ret (.inr (.inl (.val (some (0, e.2 + d.2)))),
        { s with ph := put s.ph (a, none) (some (m, [d, (0, e.2 + d.2)])) })
    | _, _ => .ret (.inr (.inl (.val none)), s)
  | .inr (.inr (.inl .pub)) => .ret (.inr (.inr (.inl (some y))), s)
  | .inr (.inr (.inl (.give i))) => .ret (.inr (.inr (.inl none)), { s with given := i :: s.given })
  | .inr (.inr (.inl (.new g W))) =>
    if g < n ∧ s.sets g = none then
      if even g then .coin (Dist.unif uY) fun h => .coin (Dist.unif S.uX) fun z => .ret (.inr (.inr (.inl (some (com S y (h, z))))),
        { s with sets := put s.sets g (some W), k := put s.k (g / 2) (some (h, z)) })
      else .ret (.inr (.inr (.inl none)), { s with sets := put s.sets g (some W) })
    else .ret (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inl (.hand g i))) => if ∃ W, s.sets g = some W ∧ i ∈ W then
      .ret (.inr (.inr (.inl none)), { s with hand := (g, i) :: s.hand }) else .ret (.inr (.inr (.inl none)), s)
  | .inr (.inr (.inr x)) => (hashB s x).map fun r => (.inr (.inr (.inr r.1)), r.2)

/-- **The key-only forger.** It runs T once and outputs its message and signature. -/
noncomputable def toKo (P : Pol Pt) (uY : List HY) (n : Nat) (T : Prog (Qy Pt In HX) (An Pt X Y In HY) (Pt × In × Y × X))
    (y : Y) : Prog HX HY (In × Y × X) := (T.via (implB S P uY n y) {}).map fun r => r.1.2

/-- Calls of H at either interface. -/
def cH : Qy Pt In HX → Nat | .inl (.hash _) => 1 | .inr (.inr (.inr _)) => 1 | _ => 0
def cS : Qy Pt In HX → Nat | .inr (.inl (.opn _ _)) => 1 | _ => 0

/-- Nonces are uniform on a group, each image under φ has probability at most p, and the input of H names R and m. -/
structure Sigma.Fit (p : Rat) : Prop where
  ne : S.uX ≠ []
  shift : ∀ (t : X) (G : X → Rat), (Dist.unif S.uX).E (fun z => G (z + t)) = (Dist.unif S.uX).E G
  spread : ∀ r : Y, (Dist.unif S.uX).Pr (fun d => decide (S.φ d = r)) ≤ p
  inj : ∀ y r r' m m', S.enc y r m = S.enc y r' m' → r = r' ∧ m = m'

end Frm.Sig
