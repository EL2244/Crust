import Frm.AdDef
import Base.Coupling
namespace Frm.Ad.Eng
open Skel Comp Classical Lean.Grind
variable {K Pt Pb L X O A C : Type} [CommRing K] [Mod K X] [Mod K O]
scoped infixr:73 " ⋆ " => Frm.Mod.smul

/-- A linear sharing scheme. ZX: sharings of 0 in X; ShO e y: e is a sharing of y in O; ell C: a sharing of 1 that vanishes on C. -/
structure Sch (K Pt X O : Type) where
  ZX : (Pt → X) → Prop
  ShO : (Pt → O) → O → Prop
  ell : List Pt → Pt → K
  fit : List Pt → Prop
  m : Nat
abbrev Hid (Pt X : Type) := Nat → Pt → X
structure Sch.Ok (S : Sch K Pt X O) (B : BoxPar Pt X O) : Prop where
  start : S.fit []
  adm : ∀ G φ, B.adm G φ → Lin K G φ ∧ ∀ g ∈ G, g < S.m
  hid : ∀ c, S.fit c → ∀ i ∈ c, S.ell c i = 0
  move : ∀ c c', S.fit c → S.fit c' → ∀ u x, S.ZX u → S.ZX fun i => u i + (S.ell c i - S.ell c' i) ⋆ x
  push : ∀ c, S.fit c → ∀ G φ, Lin K G φ → ∀ (u : Hid Pt X) y, (∀ g, S.ZX (u g)) → S.ShO (fun i => φ (u · i) + S.ell c i ⋆ y) y
  recover : ∀ c, S.fit c → ∀ W, B.Q W → ∀ e y e' y', S.ShO e y → S.ShO e' y' → (∀ j ∈ W, j ∉ c → e j = e' j) → y = y'
def Sch.cut (S : Sch K Pt X O) (y : Nat → X) : Nat → X := fun g => if g < S.m then y g else 0
/-- u + (ℓ_c − ℓ_c') y. -/
def Sch.mv (S : Sch K Pt X O) (c c' : List Pt) (y : Nat → X) (u : Hid Pt X) : Hid Pt X :=
  fun g i => u g i + (S.ell c i - S.ell c' i) ⋆ S.cut y g
/-- The dealer draws sharings of 0, and its distribution does not change under the moves. -/
structure Sch.Fair (S : Sch K Pt X O) (D : Dist (Hid Pt X)) : Prop where
  zero : ∀ u, D.Supp u → ∀ g, S.ZX (u g)
  move : ∀ c c', S.fit c → S.fit c' → ∀ y G, D.E (fun u => G (S.mv c c' y u)) = D.E G
/-- The solver returns a common preimage of admissible maps whenever there is one. -/
def Solves (B : BoxPar Pt X O) (solve : List (((Nat → X) → O) × O) → Nat → X) : Prop :=
  ∀ l : List (((Nat → X) → O) × O), (∀ p ∈ l, ∃ G, B.adm G p.1) → (∃ y, ∀ p ∈ l, p.1 y = p.2) → ∀ p ∈ l, p.1 (solve l) = p.2

abbrev Ent (Pt L X O : Type) := Pt × Req Pt L X O × O
abbrev Got (Pt L X O : Type) := Pt → List (Req Pt L X O × O)
/-- The dealer's values and sharings of 0, the tagged opening shares, and the values that each party has accepted. When the value x of a
record is fixed, its sharing is u + ℓ x for the ℓ of the parties corrupted by then, and stays so. -/
structure Z (Pt Pb L X O : Type) where
  c : Cache Pb X
  atC : Nat → List Pt
  u : Hid Pt X
  tags : List (Ent Pt L X O)
  got : Got Pt L X O
def Sch.share (S : Sch K Pt X O) (z : Z Pt Pb L X O) (g : Nat) (i : Pt) : X := z.u g i + S.ell (z.atC g) i ⋆ S.cut (z.c.val 0) g
def Z.fix (z : Z Pt Pb L X O) (f : List Pt) (c : Cache Pb X) : Z Pt Pb L X O :=
  { z with c := c, atC := fun g => if (z.c g).isSome then z.atC g else f }
noncomputable def look (l : List (Req Pt L X O × O)) (r : Req Pt L X O) : Option O := (l.find? fun x => x.1 = r).map (·.2)
/-- The listed opening shares of W belong to one sharing of y. -/
def Sch.Code (S : Sch K Pt X O) (W : List Pt) (e : Pt → O) (y : O) : Prop := ∃ e', S.ShO e' y ∧ ∀ j ∈ W, e j = e' j
noncomputable def Sch.value (S : Sch K Pt X O) (W : List Pt) (e : Pt → O) : O := if h : ∃ y, S.Code W e y then choose h else 0
/-- The tests of party i on a delivered list: i is not corrupted, its own opening share, one sharing, and the tags of the others. -/
def Passes (S : Sch K Pt X O) (f : List Pt) (T : List (Ent Pt L X O)) (i : Pt) (r : Req Pt L X O) (e : Pt → O) : Prop :=
  i ∉ f ∧ (i, r, e i) ∈ T ∧ (∃ y, S.Code r.W e y) ∧ ∀ j ∈ r.W, j ∈ f ∨ (j, r, e j) ∈ T

/-- Deliver a list, read the share of a corrupted party, read all opening shares, read what a corrupted party has accepted. -/
inductive EN (Pt L X O : Type) | take (i : Pt) (r : Req Pt L X O) (e : Pt → O) | peek (g : Nat) (j : Pt) | tags | mem (i : Pt)
inductive ED (Pt L X O : Type)
  | bit (b : Bool) | share (o : Option X) | tags (l : List (Ent Pt L X O)) | mem (o : Option (List (Req Pt L X O × O)))
noncomputable def engH (S : Sch K Pt X O) (B : BoxPar Pt X O) (f : List Pt) (z : Z Pt Pb L X O) :
    BH Pt L X O → SP Pt Pb X (BB Pb O × Z Pt Pb L X O)
  | .info i g => (read1 z.c i g).map fun x => (.pub x.1, z.fix f x.2)
  | .opn i r => if mem f i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then (readAll i r.G z.c).map fun x =>
      (.bit x.1, { z.fix f x.2 with tags := if x.1 then
        (i, r, r.fn fun g => if g ∈ r.G then S.share (z.fix f x.2) g i else 0) :: z.tags else z.tags })
    else .ret (.bit false, z)
  | .get i r => .ret (.val (look (z.got i) r), z)
/-- The answer and the accepted values, from the shares sh and the opening shares T. -/
noncomputable def ans (S : Sch K Pt X O) (f : List Pt) (sh : Hid Pt X) (T : List (Ent Pt L X O)) (got : Got Pt L X O) :
    EN Pt L X O → ED Pt L X O × Got Pt L X O
  | .take i r e => if Passes S f T i r e then (.bit true, put got i ((r, S.value r.W e) :: got i)) else (.bit false, got)
  | .peek g j => (.share (if j ∈ f then some (sh g j) else none), got)
  | .tags => (.tags T, got)
  | .mem i => (.mem (if i ∈ f then some (got i) else none), got)
noncomputable def engP (S : Sch K Pt X O) (B : BoxPar Pt X O) (f : List Pt) :
    Proto (BH Pt L X O) (BB Pb O) (EN Pt L X O) (ED Pt L X O) (Pt × Nat) (Option (Pb × X)) where
  τ := Z Pt Pb L X O
  t0 := ⟨fun _ => none, fun _ => [], fun _ _ => 0, [], fun _ => []⟩
  hon := engH S B f
  net z q := .ret ((ans S f (S.share z) z.tags z.got q).1, { z with got := (ans S f (S.share z) z.tags z.got q).2 })
/-- **The MPC layer.** -/
noncomputable def engine (S : Sch K Pt X O) (B : BoxPar Pt X O) (D : Dist (Hid Pt X)) (R : Src Pt Pb X A C) :
    Res (BH Pt L X O ⊕ Pt) (BB Pb O ⊕ Unit) ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) :=
  Fam.dyn ⟨Z Pt Pb L X O × R.σ, D.bind fun u => R.init.map fun s => (⟨fun _ => none, fun _ => [], u, [], fun _ => []⟩, s),
    fun f => ((engP S B f).on R).hon, fun f => ((engP S B f).on R).adv⟩ S.fit

def Sch.entry (S : Sch K Pt X O) (f : List Pt) (u : Hid Pt X) (x : Ent Pt L X O) : Ent Pt L X O :=
  (x.1, x.2.1, x.2.1.fn (u · x.1) + S.ell f x.1 ⋆ x.2.2)
/-- The corrupted parties and the log at the last call, and the accepted values. -/
abbrev Aux (Pt L X O : Type) := List Pt × List (Ent Pt L X O) × Got Pt L X O
abbrev BP (Pt L X O A C α : Type) := Prog ((BN Pt L X O ⊕ A) ⊕ Unit) ((BD Pt L X O ⊕ C) ⊕ List Pt) α
noncomputable def act (S : Sch K Pt X O) (u : Hid Pt X) (f : List Pt) (T : List (Ent Pt L X O)) (got : Got Pt L X O) :
    (EN Pt L X O ⊕ A) ⊕ Unit → BP Pt L X O A C (((ED Pt L X O ⊕ C) ⊕ List Pt) × Got Pt L X O)
  | .inl (.inl (.take i r e)) => if Passes S f T i r e then .ask (.inl (.inl (.allow i r))) fun _ =>
      .ret (.inl (.inl (.bit true)), put got i ((r, S.value r.W e) :: got i)) else .ret (.inl (.inl (.bit false)), got)
  | .inl (.inl q) => .ret (.inl (.inl (ans S f u T got q).1), got)
  | .inl (.inr a) => .ask (.inl (.inr a)) fun x => match x with | .inl (.inr y) => .ret (.inl (.inr y), got) | _ => Prog.fail
  | .inr _ => .ret (.inr f, got)
noncomputable def step (S : Sch K Pt X O) (A C : Type) (mv : Hid Pt X × Aux Pt L X O → List Pt → Hid Pt X)
    (t : Hid Pt X × Aux Pt L X O) (q : (EN Pt L X O ⊕ A) ⊕ Unit) :
    BP Pt L X O A C (((ED Pt L X O ⊕ C) ⊕ List Pt) × (Hid Pt X × Aux Pt L X O)) :=
  .ask (.inr ()) fun a => match a with
    | .inr f => .ask (.inl (.inl .log)) fun b => match b with
      | .inl (.inl (.log l)) =>
        let u := mv t f
        (act S u f (l.map (S.entry f u)) t.2.2.2 q).map fun r => (r.1, (u, (f, l, r.2)))
      | _ => Prog.fail
    | _ => Prog.fail
def eqs (l : List (Ent Pt L X O)) : List (((Nat → X) → O) × O) := l.map fun x => (x.2.1.fn, x.2.2)
/-- Catch up with the adaptive corruptions since the last call, if there are any, on values that meet all openings revealed so far. -/
noncomputable def catchUp (S : Sch K Pt X O) (solve : List (((Nat → X) → O) × O) → Nat → X) (t : Hid Pt X × Aux Pt L X O) (f : List Pt) :
    Hid Pt X := if f = t.2.1 then t.1 else S.mv t.2.1 f (solve (eqs t.2.2.1)) t.1
/-- **The simulator** draws its own sharings of 0 at its first call. -/
noncomputable def sim (S : Sch K Pt X O) (solve : List (((Nat → X) → O) × O) → Nat → X) (D : Dist (Hid Pt X)) (A C : Type) :
    Simu ((EN Pt L X O ⊕ A) ⊕ Unit) ((ED Pt L X O ⊕ C) ⊕ List Pt) ((BN Pt L X O ⊕ A) ⊕ Unit) ((BD Pt L X O ⊕ C) ⊕ List Pt) where
  τ := Option (Hid Pt X × Aux Pt L X O)
  t0 := none
  step := Ls.drawStep (step S A C (catchUp S solve)) (D.map fun u => (u, ([], [], fun _ => [])))

end Frm.Ad.Eng
