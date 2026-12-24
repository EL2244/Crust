import Frm.Game
namespace Frm.Sig
open Skel Comp Classical Lean.Grind
open Frm.Mod (smul)

/-- A linear map φ, the distribution of the key, the list on which nonces are uniform, the input of H and the challenge. -/
structure Sigma (K X Y In HX HY : Type) [CommRing K] [Mod K X] [Mod K Y] where
  φ : X → Y
  lin : ∀ a b (r : K), φ (a + smul r b) = φ a + smul r (φ b)
  gen : Dist X
  uX : List X
  enc : Y → Y → In → HX
  chal : HY → K

/-- The public key, or the signer set of a nonce with its image under φ if this is public. -/
inductive Pub (Pt Y : Type) | key (y : Y) | slot (W : List Pt) (r : Option Y)
variable {K X Y In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)

/-- **The single-party signer** and the verifier. -/
def Sigma.alg : Alg X (Pub Pt Y) In (Y × X) HX HY where
  gen := S.gen
  pub x := .key (S.φ x)
  eval x m := .coin (Dist.unif S.uX) fun k => .ask (S.enc (S.φ x) (S.φ k) m) fun h => .ret (S.φ k, k + smul (S.chal h) x)
noncomputable def Sigma.vf : Pub Pt Y → In → Y × X → Prog HX HY Bool
  | .key y, m, s => .ask (S.enc y s.1 m) fun h => .ret (decide (S.φ s.2 = s.1 + smul (S.chal h) y))
  | _, _, _ => .ret false

inductive SA (Pt : Type) | pub | give (i : Pt) | new (g : Nat) (W : List Pt) | hand (g : Nat) (i : Pt)
structure SSt (Pt X : Type) where
  x : X
  ks : List X
  given : List Pt := []
  sets : Nat → Option (List Pt) := fun _ => none
  hand : List (Nat × Pt) := []
def shown (sh : Nat → Bool) (ks : List X) (g : Nat) : Option Y := if sh g then some (S.φ (ks.getD g 0)) else none
/-- Record 0 is the key, record g + 1 the value number g. The adversary names its set, and sees its image if sh g. -/
noncomputable def src (sh : Nat → Bool) (n : Nat) : Src Pt (Pub Pt Y) X (SA Pt) (Option Y) where
  σ := SSt Pt X
  init := S.gen.bind fun x => (iid (Dist.unif S.uX) n).map fun ks => { x := x, ks := ks }
  hon s q := .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (.key (S.φ s.x), s.x) else none
    | g + 1 => if (g, q.1) ∈ s.hand then some (.slot ((s.sets g).getD []) (shown S sh s.ks g), s.ks.getD g 0) else none, s)
  adv s q := .pure <| match q with
    | .pub => (some (S.φ s.x), s)
    | .give i => (none, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.sets g = none then (shown S sh s.ks g, { s with sets := put s.sets g (some W) }) else (none, s)
    | .hand g i => if ∃ W, s.sets g = some W ∧ i ∈ W then (none, { s with hand := (g, i) :: s.hand }) else (none, s)

abbrev PG (Pt X Y In HX HY : Type) := Prg Pt (Pub Pt Y) In Nat X (Y × X) HX HY
/-- Open φ k, then k + c x. -/
def late : PG Pt X Y In HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key _, _], [] => .ret (some fun v => (S.φ (v (a + 1)), 0))
    | [.key y, _], [r] => .ask (S.enc y r.1 m) fun h => .ret (some fun v => (0, v (a + 1) + smul (S.chal h) (v 0)))
    | _, _ => .ret none
  o0 := (0, 0)
/-- R = φ k is public. Open the seed γ, then k + γ + c x for c = H(y, R + φ γ, m). -/
noncomputable def seeded : PG Pt X Y In HX HY where
  once := true
  G a := [0, 2 * a + 1, 2 * a + 2]
  W _ p := match p with | [_, .slot W _, .slot W' _] => if W = W' then some W else none | _ => none
  next a p m vs := match p, vs with
    | [.key _, _, _], [] => .ret (some fun v => (0, v (2 * a + 2)))
    | [.key y, .slot _ (some r), _], [d] => .ask (S.enc y (r + S.φ d.2) m) fun h =>
        .ret (some fun v => (0, v (2 * a + 1) + v (2 * a + 2) + smul (S.chal h) (v 0)))
    | _, _ => .ret none
  o0 := (0, 0)
/-- R = φ k is public and there is no seed: one opening. -/
def early : PG Pt X Y In HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [_, .slot W _] => some W | _ => none
  next a p m vs := match p, vs with
    | [.key y, .slot _ (some r)], [] => .ask (S.enc y r m) fun h => .ret (some fun v => (0, v (a + 1) + smul (S.chal h) (v 0)))
    | _, _ => .ret none
  o0 := (0, 0)

abbrev IA (Pt In HX : Type) := EA Pt In Nat ⊕ (SA Pt ⊕ HX)
abbrev IC (Pt X Y In HY : Type) := EC Pt (Pub Pt Y) In (Y × X) ⊕ (Option Y ⊕ HY)
/-- The ideal execution of Γ on the source. -/
noncomputable def idl (Γ : PG Pt X Y In HX HY) (P : Pol Pt) (uY : List HY) (sh : Nat → Bool) (n : Nat) :
    Res (SH Pt In HX) (SB (Pub Pt Y) HY) (IA Pt In HX) (IC Pt X Y In HY) := ideal Γ P 0 uY (src S sh n)

/-- **Key-only forgery**: B gets the public key and calls H. -/
noncomputable def ko (uY : List HY) (B : Y → Prog HX HY (In × Y × X)) : Rat :=
  S.gen.E fun x => (((B (S.φ x)).bind fun o => S.vf (Pt := Unit) (.key (S.φ x)) o.1 o.2).out
    ⟨Table HX HY, .pure [], lazy uY⟩).Pr id

end Frm.Sig
