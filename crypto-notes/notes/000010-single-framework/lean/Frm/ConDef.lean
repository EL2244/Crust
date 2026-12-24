import Frm.Game
import Frm.LssBase
namespace Frm.Con
open Skel Comp Classical Frm.Lss

structure LPrg (Pt In N Im Rep Msg S Pb HX HY : Type) where
  law : Dist N
  img : N → Im
  /-- the reply after k replies is taken only if all honest parties of W have sent on the same set, input and replies -/
  echo : Nat → Bool
  step : Pb → Pt → List Pt → In → N → S → List Rep → HP HX HY (Option Msg)
abbrev Ctx (Pt In Rep : Type) := List Pt × In × List Rep
inductive LAct (Pt In Rep : Type) | draw (a : Nat) | begin (a : Nat) (W : List Pt) (m : In) (r : Rep) | reply (a : Nat) (r : Rep)
inductive LA (Im Msg : Type) | no | img (x : Im) | msg (x : Option Msg)
/-- The slots of a party, and the context of each slot in use. -/
structure LSt (Pt In N Rep : Type) where
  slot : Nat → Option N := fun _ => none
  run : Nat → Option (Ctx Pt In Rep) := fun _ => none
abbrev TP (Pt In Rep HX HY α : Type) := Prog (TgH Pt (Ctx Pt In Rep) ⊕ HX) (Bool ⊕ HY) α

variable {Pt In N Im Rep Msg S Pb HX HY A X : Type} (L : LPrg Pt In N Im Rep Msg S Pb HX HY)
/-- Compute the message on the context c, and tag c. -/
noncomputable def send (i : Pt) (k : Pb × S) (s : LSt Pt In N Rep) (a : Nat) (n : N) (c : Ctx Pt In Rep) :
    TP Pt In Rep HX HY (LA Im Msg × LSt Pt In N Rep) :=
  (inR (L.step k.1 i c.1 c.2.1 n k.2 c.2.2).prog).bind fun o =>
    (inL (call (.send i c))).map fun _ => (.msg o, { s with run := put s.run a (some c) })
/-- **One step of party i**, with public key and share k, approvals l and state s. A slot serves one input. -/
noncomputable def act (ok : List Pt → Prop) (i : Pt) (k : Pb × S) (l : List (Appr Pt In)) (s : LSt Pt In N Rep) :
    LAct Pt In Rep → TP Pt In Rep HX HY (LA Im Msg × LSt Pt In N Rep)
  | .draw a => if s.slot a = none then .coin L.law fun n => .ret (.img (L.img n), { s with slot := put s.slot a (some n) })
      else .ret (.no, s)
  | .begin a W m r => match s.slot a, s.run a with
    | some n, none => if ok W ∧ i ∈ W ∧ Approved l i W m then send L i k s a n (W, m, [r]) else .ret (.no, s)
    | _, _ => .ret (.no, s)
  | .reply a r => match s.slot a, s.run a with
    | some n, some c => (if L.echo c.2.2.length then inL (checkEach (fun _ => c) c.1) else .ret true).bind fun b =>
        if b then send L i k s a n (c.1, c.2.1, c.2.2 ++ [r]) else .ret (.no, s)
    | _, _ => .ret (.no, s)

inductive DA (Pt : Type) | start | pub | give (i : Pt) | show (j : Pt)
/-- It draws the public key and all shares at start, and reveals the shares of corrupt parties. -/
noncomputable def dealer (D : Dist (Pb × (Pt → S))) (cor : Pt → Bool) : Res Pt (Option (Pb × S)) (DA Pt) (Option (Pb ⊕ S)) where
  σ := Option (Pb × (Pt → S)) × List Pt
  init := .pure (none, [])
  hon s i := .pure (if i ∈ s.2 then s.1.map fun k => (k.1, k.2 i) else none, s)
  adv s q := match q, s.1 with
    | .start, none => D.map fun k => (none, (some k, s.2))
    | .pub, some k => .pure (some (.inl k.1), s)
    | .give i, some _ => .pure (none, (s.1, i :: s.2))
    | .show j, some k => .pure (if cor j then some (.inr (k.2 j)) else none, s)
    | _, _ => .pure (none, s)
noncomputable def parties (P : Pol Pt) : Proto (SH Pt In HX) (SB Pb HY) (Pt × LAct Pt In Rep) (LA Im Msg)
    (Pt ⊕ (TgH Pt (Ctx Pt In Rep) ⊕ HX)) (Option (Pb × S) ⊕ (Bool ⊕ HY)) where
  τ := Pt → List (Appr Pt In) × LSt Pt In N Rep
  t0 := fun _ => ([], {})
  hon s q := match q with
    | .hash x => (inR (inR (call x))).map fun y => (.y y, s)
    | .approve a => .ret (.unit, put s a.1 (a :: (s a.1).1, (s a.1).2))
    | .key i => (inL (call i)).map fun o => (.key (o.map (·.1)), s)
  net s q := if P.cor q.1 then .ret (.no, s) else (inL (call q.1)).bind fun o => match o with
    | some k => (inR (act L P.ok q.1 k (s q.1).1 (s q.1).2 q.2)).map fun r => (r.1, put s q.1 ((s q.1).1, r.2))
    | none => .ret (.no, s)
noncomputable def real (P : Pol Pt) (D : Dist (Pb × (Pt → S))) (uY : List HY) :=
  (parties L P).on ((dealer D P.cor).par ((tags P.cor (Ctx Pt In Rep)).par (oracle uY)))

/-- The distribution of the secret, and public key and shares as functions of the known part and the secret. -/
structure Split (Pt A X Pb S : Type) where
  gen : Dist X
  pub : A → X → Pb
  sh : A → X → Pt → S
inductive CA (Pt In Rep A : Type) | appr | name (a : A) | pub | give (i : Pt) | act (i : Pt) (x : LAct Pt In Rep)
inductive CC (Pt In Im Msg Pb : Type) | appr (l : List (Appr Pt In)) | pub (p : Option Pb) | out (o : LA Im Msg)
structure CSt (Pt In N Rep A X : Type) where
  key : Option (A × X) := none
  given : List Pt := []
  appr : List (Appr Pt In) := []
  st : Pt → LSt Pt In N Rep := fun _ => {}
noncomputable def machine (P : Pol Pt) (Y : Split Pt A X Pb S) : Proto (SH Pt In HX) (SB Pb HY) (CA Pt In Rep A) (CC Pt In Im Msg Pb)
    (TgH Pt (Ctx Pt In Rep) ⊕ HX) (Bool ⊕ HY) where
  τ := CSt Pt In N Rep A X
  t0 := {}
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, { s with appr := a :: s.appr })
    | .key i => .ret (.key (if i ∈ s.given then s.key.map fun k => Y.pub k.1 k.2 else none), s)
  net s q := match q, s.key with
    | .appr, _ => .ret (.appr s.appr, s)
    | .name a, none => .coin Y.gen fun x => .ret (.pub none, { s with key := some (a, x) })
    | .pub, some k => .ret (.pub (some (Y.pub k.1 k.2)), s)
    | .give i, some _ => .ret (.pub none, { s with given := i :: s.given })
    | .act i x, some k => if P.cor i = false ∧ i ∈ s.given then
        (act L P.ok i (Y.pub k.1 k.2, Y.sh k.1 k.2 i) s.appr (s.st i) x).map fun r => (.out r.1, { s with st := put s.st i r.2 })
        else .ret (.out .no, s)
    | .act _ _, none => .ret (.out .no, s)
    | _, _ => .ret (.pub none, s)
/-- **The ideal execution of a local program.** The echo rule is the log of contexts. -/
noncomputable def execC (P : Pol Pt) (Y : Split Pt A X Pb S) (uY : List HY) :=
  (machine L P Y).on ((tags P.cor (Ctx Pt In Rep)).par (oracle uY))

/-- The dealing is a known part a beside an independent secret, and vis gives the shares of corrupt parties from a alone. -/
structure Splits (cor : Pt → Bool) (D : Dist (Pb × (Pt → S))) (Y : Split Pt A X Pb S) (DA : Dist A) (vis : A → Pt → S) : Prop where
  law : Dist.Eqv D (DA.bind fun a => Y.gen.map fun x => (Y.pub a x, Y.sh a x))
  vis : ∀ a x j, cor j = true → Y.sh a x j = vis a j

abbrev TA (HX : Type) := Unit ⊕ HX
abbrev TC (Pt In Rep HY : Type) := List (Pt × Ctx Pt In Rep) ⊕ HY
/-- It draws the known part, names it, answers share requests of corrupt parties with vis, and passes all else on. -/
noncomputable def simC (cor : Pt → Bool) (DA' : Dist A) (vis : A → Pt → S) :
    Simu ((Pt × LAct Pt In Rep) ⊕ (DA Pt ⊕ TA HX)) (LA Im Msg ⊕ (Option (Pb ⊕ S) ⊕ TC Pt In Rep HY))
      (CA Pt In Rep A ⊕ TA HX) (CC Pt In Im Msg Pb ⊕ TC Pt In Rep HY) where
  τ := Option A
  t0 := none
  step t q := match q with
    | .inl (i, x) => (inL (call (.act i x))).map fun c => (.inl (match c with | .out o => o | _ => .no), t)
    | .inr (.inl d) => (match d, t with
      | .start, none => .coin DA' fun a => (inL (call (.name a))).map fun _ => (.inr (.inl none), some a)
      | .pub, some _ => (inL (call .pub)).map fun c => (.inr (.inl (match c with | .pub p => p.map .inl | _ => none)), t)
      | .give i, some _ => (inL (call (.give i))).map fun _ => (.inr (.inl none), t)
      | .show j, some a => .ret (.inr (.inl (if cor j then some (.inr (vis a j)) else none)), t)
      | _, _ => .ret (.inr (.inl none), t))
    | .inr (.inr z) => (inR (call z)).map fun c => (.inr (.inr c), t)

end Frm.Con
