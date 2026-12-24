import Frm.StdDef
import Frm.SumDef
namespace Frm.Arr
open Skel Comp Classical
variable {Pt Pb L In Sl X O HX HY A C : Type}

/-- k deliveries do not exceed the cap, if there is one. -/
def Within (cap : Option Nat) (k : Nat) : Prop := ∀ q, cap = some q → k ≤ q
/-- Reads of the source draw no coin and change nothing. -/
def Still (S : Src Pt Pb X A C) : Prop := ∃ I : S.σ → Prop, (∀ s, S.init.Supp s → I s) ∧
  (∀ s a r, I s → (S.adv s a).Supp r → I r.2) ∧ ∀ s q, I s → ∃ o, S.hon s q = .pure (o, s)

/-- **Openings behind a network that delivers.** The call (r, V) returns the value of r and gives it to the honest members of
the quorum V, once all of them, one at least, have made the request. Any other call stops the resource. -/
noncomputable def fair (B : BoxPar Pt X O) (quo : List Pt → List Pt → Prop) (cap : Option Nat) :
    Proto (BH Pt L X O) (BB Pb O) (Req Pt L X O × List Pt) O (Pt × Nat) (Option (Pb × X)) where
  τ := BSt Pt Pb L X O × Nat
  t0 := (⟨fun _ => none, [], []⟩, 0)
  hon s q := ((box B).hon s.1 q).map fun r => (r.1, (r.2, s.2))
  net s q :=
    if q.2 ⊆ q.1.W ∧ quo q.1.W q.2 ∧ honest B.cor q.2 ≠ [] ∧ (∀ j ∈ honest B.cor q.2, s.1.Asked j q.1) ∧
        Within cap (s.2 + (honest B.cor q.2).length) then
      .ret (q.1.fn (s.1.c.val B.x0), ({ s.1 with allowed := (honest B.cor q.2).map (·, q.1) ++ s.1.allowed },
        s.2 + (honest B.cor q.2).length))
    else Prog.fail

/-- No other conditional request has been made on the record of masks γ x. -/
def Sole (γ : Sum.GReq Pt L X O → Nat) (l : List (Pt × Sum.GReq Pt L X O)) (x : Sum.GReq Pt L X O) : Prop :=
  x.gate = true → ∀ y ∈ l, y.2.gate = true → γ y.2 = γ x → y.2 = x
/-- **Sums behind a coordinator that adds.** The call x returns the value of the sum x, once, after all honest members have made
the request, if its claims hold. Any other call stops the resource. -/
noncomputable def fairSum (B : BoxPar Pt X O) (Q' : Sum.GReq Pt L X O → Prop) (γ : Sum.GReq Pt L X O → Nat) :
    Proto (Sum.GH Pt L X O) (BB Pb O) (Sum.GReq Pt L X O) O (Pt × Nat) (Option (Pb × X)) where
  τ := (BSt Pt Pb L X O × List (Pt × Sum.GReq Pt L X O)) × List (Sum.GReq Pt L X O)
  t0 := ((⟨fun _ => none, [], []⟩, []), [])
  hon s q := ((Sum.gbox B Q').hon s.1 q).map fun r => (r.1, (r.2, s.2))
  net s x :=
    if x ∉ s.2 ∧ Sum.AllAsked B.cor s.1.2 x ∧ (x.gate = true → Sum.Holds x.chk (s.1.1.c.val B.x0)) ∧ Sole γ s.1.2 x then
      .ret (x.r.fn (s.1.1.c.val B.x0), (s.1, x :: s.2))
    else Prog.fail

/-- A session: slot, public data, input, set W, the members V that take part, the number d of steps to run, and the values
reported for claimed steps, from the values before them. -/
structure Call (Pt Pb In Sl O : Type) where
  a : Sl
  p : List Pb
  m : In
  W : List Pt
  V : List Pt
  d : Nat
  said : List O → O
/-- Each party of the list reads the records G. -/
noncomputable def loadAll (G : List Nat) : List Pt → Cache Pb X → SP Pt Pb X (Bool × Cache Pb X)
  | [], c => .ret (true, c)
  | i :: l, c => (readAll i G c).bind fun r => if r.1 then loadAll G l r.2 else .ret (false, r.2)
structure ASt (Pt Pb In Sl X : Type) where
  c : Cache Pb X := fun _ => none
  appr : List (Appr Pt In) := []
  used : List (Sl × Option In) := []
  spent : Nat := 0
/-- When a session may run (on the approvals so far), what must hold of its values, and the cap on deliveries. -/
structure Rule (Pt Pb In Sl O : Type) where
  may : Call Pt Pb In Sl O → List (Appr Pt In) → Prop
  ends : Call Pt Pb In Sl O → List O → Prop
  cap : Option Nat
/-- **One machine that runs whole sessions.** On a new session whose honest members V hold the records, it returns the values of
the first d maps. A session counts for d + 1 deliveries to each of these members. Any other call stops the machine, and so do
values that the rule refuses. -/
noncomputable def auto (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ρ : Rule Pt Pb In Sl O) (x0 : X) :
    Proto (SH Pt In HX) (SB Pb HY) (Call Pt Pb In Sl O) (List O) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) where
  τ := ASt Pt Pb In Sl X
  t0 := {}
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, { s with appr := a :: s.appr })
    | .key i => (inL (read1 s.c i 0)).map fun x => (.key x.1, { s with c := x.2 })
  net s q :=
    if Γ.name q.a q.m ∉ s.used ∧ honest cor q.V ≠ [] ∧ ρ.may q s.appr ∧
        Within ρ.cap (s.spent + (honest cor q.V).length * (q.d + 1)) then
      (inL (loadAll (Γ.G q.a) (honest cor q.V) s.c)).bind fun x =>
        if x.1 = true ∧ pubs x.2 (Γ.G q.a) = some q.p then
          (inR (Std.trace Γ q.a q.p q.m (x.2.val x0) q.d []).prog).bind fun vs =>
            if ρ.ends q vs then
              .ret (vs, ⟨x.2, s.appr, Γ.name q.a q.m :: s.used, s.spent + (honest cor q.V).length * (q.d + 1)⟩) else Prog.fail
        else Prog.fail
    else Prog.fail
noncomputable def sessions (Γ : Prg Pt Pb In Sl X O HX HY) (cor : Pt → Bool) (ρ : Rule Pt Pb In Sl O) (x0 : X) (uY : List HY)
    (S : Src Pt Pb X A C) := (auto Γ cor ρ x0).on (S.par (oracle uY))

end Frm.Arr
