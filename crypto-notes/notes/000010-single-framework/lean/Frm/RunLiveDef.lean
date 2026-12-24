import Frm.AdV
import Frm.StdDef
namespace Frm.Live
open Skel Comp Classical Frm.Ad
variable {Pt Pb In Sl X O HX HY A C A' C' L α β γ : Type}

/-- A layer R is complete with error δ if the relay ρ, on the adversary's interface of R, offers what verified openings offer:
it tells who asked for what, and it delivers and returns a value once all honest members have asked. -/
def Complete (δ : Rat) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (R : Res (BH Pt L X O) (BB Pb O) A' C')
    (ρ : Simu (VN Pt L X O ⊕ A) (VD Pt L X O ⊕ C) A' C') : Prop := Realizes δ ((vbox B).on S) ρ R

abbrev NQ (Pt In Sl X O HX A : Type) := SH Pt In HX ⊕ ((Pt × Act Sl In) ⊕ ((VN Pt (Lab Sl In) X O ⊕ A) ⊕ HX))
abbrev NA (Pt Pb In Sl X O HY C : Type) := SB Pb HY ⊕ (Unit ⊕ ((VD Pt (Lab Sl In) X O ⊕ C) ⊕ HY))
abbrev NP (Pt Pb In Sl X O HX HY A C α : Type) := Prog (NQ Pt In Sl X O HX A) (NA Pt Pb In Sl X O HY C) α

def act (i : Pt) (x : Act Sl In) : NP Pt Pb In Sl X O HX HY A C Unit := .ask (.inr (.inl (i, x))) fun _ => .ret ()
def layer (q : VN Pt (Lab Sl In) X O) : NP Pt Pb In Sl X O HX HY A C (VD Pt (Lab Sl In) X O) :=
  .ask (.inr (.inr (.inl (.inl q)))) fun a => match a with | .inr (.inr (.inl (.inl d))) => .ret d | _ => Prog.fail
/-- One delivery: the request of i with the label (a, m, j) is allowed, and i takes its next step. The result is the value. -/
noncomputable def deliver (a : Sl) (m : In) (j : Nat) (i : Pt) : NP Pt Pb In Sl X O HX HY A C (Option O) :=
  (layer .log).bind fun d => match d with
    | .log l => match l.find? fun x => x.1 = i ∧ x.2.lab = (a, m, j) with
      | some x => (layer (.allow i x.2)).bind fun b => (layer (.look x.2)).bind fun v => (act i (.next a m)).map fun _ =>
          match b, v with | .bit true, .val o => o | _, _ => none
      | none => .ret none
    | _ => Prog.fail
def each {Q Y : Type} (f : Pt → Prog Q Y α) : List Pt → Prog Q Y (List α)
  | [] => .ret []
  | i :: l => (f i).bind fun x => (each f l).map (x :: ·)
/-- n rounds from the label j on, with one delivery to each party of V in a round. -/
noncomputable def rounds (V : List Pt) (a : Sl) (m : In) : Nat → Nat → NP Pt Pb In Sl X O HX HY A C (List (List (Option O)))
  | 0, _ => .ret []
  | n + 1, j => (each (deliver a m j) V).bind fun row => (rounds V a m n (j + 1)).map (row :: ·)
/-- **The network that delivers**: Begin at each party of V, then d + 1 rounds on a one-time slot and d on a reusable one. -/
noncomputable def session (once : Bool) (V : List Pt) (a : Sl) (m : In) (d : Nat) :
    NP Pt Pb In Sl X O HX HY A C (List (List (Option O))) :=
  (each (act · (.begin a m)) V).bind fun _ => if once then rounds V a m (d + 1) 0 else rounds V a m d 1
/-- Calls U at the source, an approval of m by each party of V (for the set o, or for all sets), the session, and then any
computation K with H on the result of U and on what was delivered. -/
noncomputable def honestRun (U : Prog A C α) (once : Bool) (V : List Pt) (o : Option (List Pt)) (a : Sl) (m : In) (d : Nat)
    (K : α → List (List (Option O)) → Prog HX HY γ) : NP Pt Pb In Sl X O HX HY A C γ :=
  (inR (inR (inL (inR U)))).bind fun u => (each (fun i => call (.inl (.approve (i, m, o)))) V).bind fun _ =>
    (session once V a m d).bind fun l => viaHash (K u l)
/-- Round t gives entry t of l to each party of V. -/
def rows (V : List Pt) : Nat → List O → List (List (Option O))
  | 0, _ => []
  | n + 1, l => V.map (fun _ => l.head?) :: rows V n l.tail
/-- What the session delivers if the program opens l: the echo on a one-time slot, then l. -/
def delivered (Γ : Prg Pt Pb In Sl X O HX HY) (V : List Pt) (d : Nat) (l : List O) : List (List (Option O)) :=
  if Γ.once then rows V (d + 1) (Γ.o0 :: l) else rows V d l

/-- One machine draws y from D, runs the program on the records rec y, and then K y on the values as they are delivered. -/
noncomputable def law (Γ : Prg Pt Pb In Sl X O HX HY) (uY : List HY) (D : Dist β) (rec : β → Nat → Pb × X) (V : List Pt)
    (a : Sl) (m : In) (d : Nat) (K : β → List (List (Option O)) → Prog HX HY γ) : Dist γ :=
  D.bind fun y => (((Std.trace Γ a ((Γ.G a).map fun g => (rec y g).1) m (fun g => (rec y g).2) d []).prog.bind fun l =>
    K y (delivered Γ V d l)).run (lazy uY) []).map (·.1)

/-- In the states I of the source, the parties V hold the records G, with public data and values rec. -/
def Holds (S : Src Pt Pb X A C) (V : List Pt) (G : List Nat) (rec : Nat → Pb × X) (I : S.σ → Prop) : Prop :=
  ∀ s, I s → ∀ i ∈ V, ∀ g ∈ G, (S.hon s (i, g)).mass = 1 ∧ ∀ r, (S.hon s (i, g)).Supp r → r.1 = some (rec g) ∧ I r.2
/-- The slot a with the records rec has the allowed set W with the honest members V, and its requests may open. -/
structure Opens (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (a : Sl) (m : In) (rec : Nat → Pb × X)
    (W V : List Pt) : Prop where
  cor : B.cor = P.cor
  reads : B.Reads
  set : Γ.W a ((Γ.G a).map fun g => (rec g).1) = some W
  ok : P.ok W
  q : B.Q W
  mem : ∀ i, i ∈ V ↔ i ∈ W ∧ P.cor i = false
  nodup : V.Nodup
  ne : V ≠ []
  echo : Γ.once = true → B.adm [] fun _ => Γ.o0
  adm : ∀ vs, Std.All (fun o => ∀ φ, o = some φ → B.adm (Γ.G a) φ) (Γ.next a ((Γ.G a).map fun g => (rec g).1) m vs)
/-- The calls U return out y and leave the source in a state f y, for y drawn from D, in which V hold the records rec y. -/
def Ready (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (B : BoxPar Pt X O) (S : Src Pt Pb X A C) (U : Prog A C α) (a : Sl) (m : In)
    (D : Dist β) (out : β → α) (rec : β → Nat → Pb × X) (W V : List Pt) : Prop :=
  ∃ f : β → S.σ, (S.init.bind (U.run S.adv)).Eqv (D.map fun y => (out y, f y)) ∧
    ∀ y, D.Supp y → Opens Γ P B a m (rec y) W V ∧ ∃ I, I (f y) ∧ Holds S V (Γ.G a) (rec y) I
/-- A state of the parties and of the openings in which the session is new at each party of V, and each of them approved m. -/
def New (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (m : In) (rec : Nat → Pb × X) (W V : List Pt)
    (ps : Pt → PSt Pt Pb In Sl X O) (b : BSt Pt Pb (Lab Sl In) X O) : Prop :=
  (∀ g ∈ Γ.G a, ∀ x, b.c g = some x → x = rec g) ∧ ∀ i ∈ V, (ps i).ph (Γ.name a m) = .idle ∧ Approved (ps i).appr i W m ∧
    ∀ r, b.Asked i r → r.lab.1 = a → r.lab.2.1 ≠ m

end Frm.Live
