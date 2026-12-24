import Frm.RunSim
namespace Frm.Pub
open Comp Classical
variable {Pt Pb Pb' L X X' O O' A C : Type}

/-- S with the public data read through f and the values read through pr. -/
@[reducible] def mapSrc (f : Pb' → Pb) (pr : X' → X) (S : Src Pt Pb' X' A C) : Src Pt Pb X A C where
  σ := S.σ
  init := S.init
  hon s q := (S.hon s q).map fun r => (r.1.map fun z => (f z.1, pr z.2), r.2)
  adv := S.adv

/-- Public data and values below (primed) give those above, and targets above are written as targets below. -/
structure View (Pb' X' O' Pb X O : Type) where
  f : Pb' → Pb
  pr : X' → X
  enc : O → O'
  dec : O' → O
  dec_enc : ∀ o, dec (enc o) = o
variable (V : View Pb' X' O' Pb X O)
def View.fn (φ : (Nat → X) → O) : (Nat → X') → O' := fun v => V.enc (φ fun g => V.pr (v g))
/-- The request below, under a label that holds the request above. -/
def View.low (r : Req Pt L X O) : Req Pt (Req Pt L X O) X' O' := ⟨r, r.W, r.G, V.fn r.fn⟩
def View.up : BB Pb' O' → BB Pb O
  | .pub o => .pub (o.map V.f)
  | .bit b => .bit b
  | .val o => .val (o.map V.dec)
/-- **The parties' code.** It keeps no state and sends nothing of its own. -/
noncomputable def narrow (adm : List Nat → ((Nat → X) → O) → Prop) :
    Proto (BH Pt L X O) (BB Pb O) Empty Empty (BH Pt (Req Pt L X O) X' O') (BB Pb' O') where
  τ := Unit
  t0 := ()
  hon _ q := match q with
    | .info i g => (call (.info i g)).map fun a => (V.up a, ())
    | .opn i r => if adm r.G r.fn then (call (.opn i (V.low r))).map fun a => (V.up a, ()) else .ret (.bit false, ())
    | .get i r => (call (.get i (V.low r))).map fun a => (V.up a, ())
  net _ q := q.elim
noncomputable def simNarrow (A C : Type) : Simu (Empty ⊕ (BN Pt (Req Pt L X O) X' O' ⊕ A)) (Empty ⊕ (BD Pt (Req Pt L X O) X' O' ⊕ C))
    (BN Pt L X O ⊕ A) (BD Pt L X O ⊕ C) where
  τ := Unit
  t0 := ()
  step _ q := match q with
    | .inl e => e.elim
    | .inr (.inl .log) => (inL (call .log)).map fun a =>
        (.inr (.inl (match a with | .log l => .log (l.map fun e => (e.1, V.low e.2.1, V.enc e.2.2)) | .bit b => .bit b)), ())
    | .inr (.inl (.allow i r)) => if r = V.low r.lab then (inL (call (.allow i r.lab))).map fun a =>
        (.inr (.inl (match a with | .log _ => .bit false | .bit b => .bit b)), ()) else .ret (.inr (.inl (.bit false)), ())
    | .inr (.inr a) => (inR (call a)).map fun c => (.inr (.inr c), ())
/-- The same corrupt parties, sets and default value, and each map that may open above may open below. -/
structure View.Fits (B' : BoxPar Pt X' O') (B : BoxPar Pt X O) : Prop where
  cor : B'.cor = B.cor
  Q : B'.Q = B.Q
  x0 : V.pr B'.x0 = B.x0
  adm : ∀ G φ, B.adm G φ → B'.adm G (V.fn φ)

end Frm.Pub
