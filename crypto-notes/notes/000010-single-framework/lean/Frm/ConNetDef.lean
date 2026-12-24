import Frm.ConCr
import Frm.ConDef
namespace Frm.Con
open Skel Comp Classical Lean.Grind Frm.Sig Frm.Lss
open Frm.Mod (smul)

/-- Commit under a label, open, test the labels of commitments, test claimed values. A commitment is named by its number. -/
inductive CH (Lab Y : Type) | commit (l : Lab) (y : Y) | opn (h : Nat) | labels (c : List (Nat × Lab)) | values (c : List (Nat × Y))
structure Com (Lab Y : Type) where
  lab : Lab
  val : Y
  opened : Bool
/-- **Ideal commitments.** The adversary commits to f v under any label, also one that names an honest party, and these
commitments are open at once. With f = id it names the value, and with f = φ it proves knowledge of a preimage. -/
noncomputable def coms (Lab : Type) {V Y : Type} (f : V → Y) : Res (CH Lab Y) (Nat ⊕ Bool) (Lab × V) Nat where
  σ := List (Com Lab Y)
  init := .pure []
  hon s q := .pure <| match q with
    | .commit l y => (.inl s.length, s ++ [⟨l, y, false⟩])
    | .opn h => (.inr true, s.modify h fun c => { c with opened := true })
    | .labels c => (.inr (decide (∀ p ∈ c, s[p.1]?.map (·.lab) = some p.2)), s)
    | .values c => (.inr (decide (∀ p ∈ c, ∃ l, s[p.1]? = some ⟨l, p.2, true⟩)), s)
  adv s q := .pure (s.length, s ++ [⟨q.1, f q.2, true⟩])

variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] (S : Sigma K X Y In HX HY)
/-- A commitment is bound to the party and the session, and the echo is on the session and the list of commitments. -/
abbrev CLab (Pt In : Type) := Pt × Sess Pt In
abbrev Echo (Pt In : Type) := Sess Pt In × List Nat
/-- The public key with the images of all shares. -/
abbrev PK (Pt Y : Type) := Y × (Pt → Y)
inductive Rnd (Pt X : Type)
  | idle | com (k : X) (h : Nat) | listed (k : X) (L : Pt → Nat) | shown (k : X) (L : Pt → Nat) | done (L : Pt → Nat)
/-- The adversary starts a session, delivers the commitments L, lets a party open, and delivers the images B. -/
inductive NA (Pt In Y : Type)
  | begin (s : Sess Pt In) | list (s : Sess Pt In) (L : Pt → Nat) | opn (s : Sess Pt In) | resp (s : Sess Pt In) (B : Pt → Y)
inductive NC (X Y : Type) | no | handle (h : Nat) | tag | img (r : Y) | val (z : X)
abbrev NH (Pt In Y HX : Type) := CH (CLab Pt In) Y ⊕ (TgH Pt (Echo Pt In) ⊕ HX)
abbrev NP (Pt In Y HX HY α : Type) := Prog (NH Pt In Y HX) ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY)) α
def test (q : CH (CLab Pt In) Y) : NP Pt In Y HX HY Bool := (inL (call q)).map fun a => match a with | .inr b => b | _ => false
def echo (on : Bool) (s : Sess Pt In) (L : Pt → Nat) : NP Pt In Y HX HY Bool :=
  if on then inR (inL (checkEach (fun _ => (s, s.2.1.map L)) s.2.1)) else .ret true

/-- **One step of signer i** with public key y, share x, approvals l and sessions st. The echo is checked before the opening
(four rounds), or, if early, before the response (three rounds: the opening needs no message after the list). -/
noncomputable def signer (early : Bool) (lam : List Pt → Pt → K) (ok : List Pt → Prop) (i : Pt) (y : Y) (x : X)
    (l : List (Appr Pt In)) (st : Sess Pt In → Rnd Pt X) : NA Pt In Y → NP Pt In Y HX HY (NC X Y × (Sess Pt In → Rnd Pt X))
  | .begin s => if st s = .idle ∧ ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved l i s.2.1 s.2.2 then
      .coin (Dist.unif S.uX) fun k => (inL (call (.commit (i, s) (S.φ k)))).map fun a => match a with
        | .inl h => (.handle h, put st s (.com k h)) | _ => (.no, st)
      else .ret (.no, st)
  | .list s L => match st s with
    | .com k h => (test (.labels (s.2.1.map fun j => (L j, (j, s))))).bind fun b => if b = true ∧ L i = h then
        (inR (inL (call (.send i (s, s.2.1.map L))))).map fun _ => (.tag, put st s (.listed k L)) else .ret (.no, st)
    | _ => .ret (.no, st)
  | .opn s => match st s with
    | .listed k L => (echo (!early) s L).bind fun b => if b then
        (inL (call (.opn (L i)))).map fun _ => (.img (S.φ k), put st s (.shown k L)) else .ret (.no, st)
    | _ => .ret (.no, st)
  | .resp s B => match st s with
    | .shown k L => (echo early s L).bind fun b => (test (.values (s.2.1.map fun j => (L j, B j)))).bind fun b' =>
        if b = true ∧ b' = true then (inR (inR (call (S.enc y (msum K s.2.1 B) s.2.2)))).map fun h =>
          (.val (k + smul (S.chal h * lam s.2.1 i) x), put st s (.done L))
        else .ret (.no, st)
    | _ => .ret (.no, st)
noncomputable def signers (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) :
    Proto (SH Pt In HX) (SB (Pub Pt Y) HY) (Pt × NA Pt In Y) (NC X Y)
      (Pt ⊕ NH Pt In Y HX) (Option (PK Pt Y × X) ⊕ ((Nat ⊕ Bool) ⊕ (Bool ⊕ HY))) where
  τ := Pt → List (Appr Pt In) × (Sess Pt In → Rnd Pt X)
  t0 := fun _ => ([], fun _ => .idle)
  hon s q := match q with
    | .hash x => (inR (inR (inR (call x)))).map fun y => (.y y, s)
    | .approve a => .ret (.unit, put s a.1 (a :: (s a.1).1, (s a.1).2))
    | .key i => (inL (call i)).map fun o => (.key (o.map fun k => .key k.1.1), s)
  net s q := if P.cor q.1 then .ret (.no, s) else (inL (call q.1)).bind fun o => match o with
    | some k => (inR (signer S early lam P.ok q.1 k.1.1 k.2 (s q.1).1 (s q.1).2 q.2)).map fun r => (r.1, put s q.1 ((s q.1).1, r.2))
    | none => .ret (.no, s)
/-- **Commit, echo, open, respond** among parties, on a resource R that gives the shares, ideal commitments, ideal tags and H. -/
noncomputable def rounds (early : Bool) (lam : List Pt → Pt → K) (P : Pol Pt) (f : V → Y) (uY : List HY) {A C : Type}
    (R : Res Pt (Option (PK Pt Y × X)) A C) :=
  (signers S early lam P).on (R.par ((coms (CLab Pt In) f).par ((tags P.cor (Echo Pt In)).par (oracle uY))))
/-- A dealing with the images of all shares in the public key. -/
def withImages (D : Dist (Y × (Pt → X))) : Dist (PK Pt Y × (Pt → X)) := D.map fun k => ((k.1, fun i => S.φ (k.2 i)), k.2)

inductive NmA (Pt A : Type) | name (a : A) | pub | give (i : Pt)
/-- The dealer that takes the known part from the adversary and draws the secret. -/
noncomputable def named {A Pb Sh : Type} (Y : Split Pt A X Pb Sh) : Res Pt (Option (Pb × Sh)) (NmA Pt A) (Option Pb) where
  σ := Option (A × X) × List Pt
  init := .pure (none, [])
  hon s i := .pure (if i ∈ s.2 then s.1.map fun k => (Y.pub k.1 k.2, Y.sh k.1 k.2 i) else none, s)
  adv s q := match q, s.1 with
    | .name a, none => Y.gen.map fun x => (none, (some (a, x), s.2))
    | .pub, some k => .pure (some (Y.pub k.1 k.2), s)
    | .give i, some _ => .pure (none, (s.1, i :: s.2))
    | _, _ => .pure (none, s)
noncomputable def simDeal {A Pb Sh : Type} (cor : Pt → Bool) (DA' : Dist A) (vis : A → Pt → Sh) :
    Simu (DA Pt) (Option (Pb ⊕ Sh)) (NmA Pt A) (Option Pb) where
  τ := Option A
  t0 := none
  step t q := match q, t with
    | .start, none => .coin DA' fun a => (call (.name a)).map fun _ => (none, some a)
    | .pub, some _ => (call .pub).map fun p => (p.map .inl, t)
    | .give i, some _ => (call (.give i)).map fun _ => (none, t)
    | .show j, some a => .ret (if cor j then some (.inr (vis a j)) else none, t)
    | _, _ => .ret (none, t)
/-- Shares a i + μ i x, with their images public. -/
def imgSplit (μ : Pt → K) : Split Pt (Pt → X) X (PK Pt Y) X :=
  ⟨S.gen, fun a x => (S.φ x, fun i => S.φ (a i + smul (μ i) x)), fun a x i => a i + smul (μ i) x⟩

def RA.under (f : V → Y) : RA Pt In X V → RA Pt In X Y
  | .list i s e => .list i s fun j => f (e j)
  | .appr => .appr | .pub => .pub | .name a => .name a | .give i => .give i
  | .begin i s => .begin i s | .reveal i s => .reveal i s | .resp i s => .resp i s
/-- The machine cr, to which the adversary names the images of corrupt parties as f v. -/
noncomputable def crV (P : Pol Pt) (Z : Shr Pt K) (f : V → Y) (uY : List HY) :
    Res (SH Pt In HX) (SB (Pub Pt Y) HY) (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) :=
  { cr S P Z uY with adv := fun s q => (cr S P Z uY).adv s (match q with | .inl q => .inl (q.under f) | .inr z => .inr z) }

/-- What the adversary can see of the sessions: stages, commitments with the values that can be opened, and tags. -/
structure Front (Pt In Y : Type) where
  st : Sess Pt In → Pt → Rnd Pt Unit := fun _ _ => .idle
  cs : List (CLab Pt In × Option Y) := []
  log : List (Pt × Echo Pt In) := []
namespace Front
variable (F : Front Pt In Y) (P : Pol Pt) (i : Pt) (s : Sess Pt In) (L : Pt → Nat)
noncomputable def to (g : Rnd Pt Unit) : Front Pt In Y := { F with st := put F.st s (put (F.st s) i g) }
noncomputable def begin : Front Pt In Y := { F.to i s (.com () F.cs.length) with cs := F.cs ++ [((i, s), none)] }
noncomputable def list : Front Pt In Y := { F.to i s (.listed () L) with log := (i, (s, s.2.1.map L)) :: F.log }
noncomputable def «show» (y : Y) : Front Pt In Y := { F.to i s (.shown () L) with cs := F.cs.modify (L i) fun c => (c.1, some y) }
def Labels : Prop := ∀ j ∈ s.2.1, F.cs[L j]?.map (·.1) = some (j, s)
def Values (B : Pt → Y) : Prop := ∀ j ∈ s.2.1, ∃ l, F.cs[L j]? = some (l, some (B j))
def Echoed : Prop := ∀ j ∈ s.2.1, P.cor j = true ∨ (j, (s, s.2.1.map L)) ∈ F.log
end Front
/-- The number of the party's own commitment. -/
def Rnd.own (j : Pt) : Rnd Pt Unit → Option Nat
  | .idle => none | .com _ h => some h | .listed _ L => some (L j) | .shown _ L => some (L j) | .done L => some (L j)
/-- The list holds the own commitment of each honest member. -/
def Front.Genuine (F : Front Pt In Y) (P : Pol Pt) (s : Sess Pt In) (L : Pt → Nat) : Prop :=
  ∀ j ∈ hon P s.2.1, (F.st s j).own j = some (L j)
/-- One number for a list, of about twice its length in bits: for each entry a run of k zeros, a one, and the entry in k bits. -/
def code (l : List Nat) : Nat := l.foldr (fun a n => 2 ^ (a.log2 + 1) * (2 * (a + 2 ^ (a.log2 + 1) * n) + 1)) 0
/-- The session of cr that serves the session s and the list L. -/
def sub (s : Sess Pt In) (L : Pt → Nat) : Sess Pt In := (code (s.1 :: s.2.1.map L), s.2)
abbrev VP (Pt In X V Y HX HY α : Type) := Prog (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) α
def setup (s : Sess Pt In) (e : Pt → V) : List Pt → VP Pt In X V Y HX HY Unit
  | [] => .ret ()
  | j :: l => .ask (.inl (.begin j s)) fun _ => .ask (.inl (.list j s e)) fun _ => setup s e l
structure WSt (Pt In X V Y : Type) where
  F : Front Pt In Y := {}
  a : Option (Pt → X) := none
  given : List Pt := []
  /-- what the adversary named in each of its commitments -/
  pre : Nat → V
abbrev WA (Pt In X V Y HX : Type) := (Pt × NA Pt In Y) ⊕ (NmA Pt (Pt → X) ⊕ ((CLab Pt In × V) ⊕ (Unit ⊕ HX)))
abbrev WC (Pt In X Y HY : Type) := NC X Y ⊕ (Option (PK Pt Y) ⊕ (Nat ⊕ (List (Pt × Echo Pt In) ⊕ HY)))

noncomputable def simAct (early : Bool) (P : Pol Pt) (t : WSt Pt In X V Y) (i : Pt) :
    NA Pt In Y → VP Pt In X V Y HX HY (NC X Y × WSt Pt In X V Y)
  | .begin s => .ask (.inl .appr) fun c => match c with
    | .inl (.appr l) => if t.F.st s i = .idle ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved l i s.2.1 s.2.2 then
        .ret (.handle t.F.cs.length, { t with F := t.F.begin i s }) else .ret (.no, t)
    | _ => Prog.fail
  | .list s L => match t.F.st s i with
    | .com _ h => if t.F.Labels s L ∧ L i = h then .ret (.tag, { t with F := t.F.list i s L }) else .ret (.no, t)
    | _ => .ret (.no, t)
  | .opn s => match t.F.st s i with
    | .listed _ L => if early = false → t.F.Echoed P s L then
        if t.F.Genuine P s L then
          (setup (sub s L) (fun j => t.pre (L j)) (hon P s.2.1)).bind fun _ => .ask (.inl (.reveal i (sub s L))) fun c =>
            match c with | .inl (.img y) => .ret (.img y, { t with F := t.F.show i s L y }) | _ => Prog.fail
        else .coin (Dist.unif S.uX) fun k => .ret (.img (S.φ k), { t with F := t.F.show i s L (S.φ k) })
      else .ret (.no, t)
    | _ => .ret (.no, t)
  | .resp s B => match t.F.st s i with
    | .shown _ L => if (early = true → t.F.Echoed P s L) ∧ t.F.Values s L B then .ask (.inl (.resp i (sub s L))) fun c =>
        match c with | .inl (.val z) => .ret (.val z, { t with F := t.F.to i s (.done L) }) | _ => Prog.fail
      else .ret (.no, t)
    | _ => .ret (.no, t)
/-- **The simulator.** It extracts the adversary's commitments and leaves the honest ones empty. At an opening under a list
that holds all honest commitments it runs a session of cr for this list. Under any other list it draws the nonce itself. -/
noncomputable def simRounds (early : Bool) (P : Pol Pt) (μ : Pt → K) (f : V → Y) (v0 : V) :
    Simu (WA Pt In X V Y HX) (WC Pt In X Y HY) (RA Pt In X V ⊕ (Empty ⊕ HX)) (RC Pt In X Y ⊕ (Empty ⊕ HY)) where
  τ := WSt Pt In X V Y
  t0 := { pre := fun _ => v0 }
  step t q := match q with
    | .inl (i, x) => if P.cor i = false ∧ i ∈ t.given then (simAct S early P t i x).map fun r => (.inl r.1, r.2)
        else .ret (.inl .no, t)
    | .inr (.inl d) => (match d, t.a with
      | .name a, none => .ask (.inl (.name a)) fun _ => .ret (.inr (.inl none), { t with a := some a })
      | .pub, some a => .ask (.inl .pub) fun c => match c with
        | .inl (.img y) => .ret (.inr (.inl (some (y, fun i => S.φ (a i) + smul (μ i) y))), t) | _ => Prog.fail
      | .give i, some _ => .ask (.inl (.give i)) fun _ => .ret (.inr (.inl none), { t with given := i :: t.given })
      | _, _ => .ret (.inr (.inl none), t))
    | .inr (.inr (.inl c)) => .ret (.inr (.inr (.inl t.F.cs.length)),
        { t with F := { t.F with cs := t.F.cs ++ [(c.1, some (f c.2))] }, pre := put t.pre t.F.cs.length c.2 })
    | .inr (.inr (.inr (.inl _))) => .ret (.inr (.inr (.inr (.inl t.F.log))), t)
    | .inr (.inr (.inr (.inr x))) => .ask (.inr (.inr x)) fun c => match c with
      | .inr (.inr h) => .ret (.inr (.inr (.inr (.inr h))), t) | _ => Prog.fail
theorem app_keep {α : Type} {l : List α} {h : Nat} {x : α} (y : α) (e : l[h]? = some x) : (l ++ [y])[h]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1, e]

end Frm.Con
