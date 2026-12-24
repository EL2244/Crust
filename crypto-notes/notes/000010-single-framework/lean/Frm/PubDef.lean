import Frm.RunSim
namespace Frm.Pub
open Skel Comp Classical
variable {Pt Pb L X O A C : Type}

structure Par (X O : Type) where
  D : Nat → List Nat
  ψ : Nat → Option ((Nat → X) → O)

inductive PN (Pt : Type) | look (i : Pt) (g : Nat) | take (i : Pt) (g : Nat)
structure PSt (Pt Pb X : Type) where
  c : Cache Pb X := fun _ => none
  seen : List Nat := []
  taken : List (Pt × Nat) := []
/-- A party holds a published record only after take. look reveals the value once a party holds the records that it reads. -/
noncomputable def shown (Z : Par X O) (x0 : X) :
    Proto (Pt × Nat) (Option ((Pb × Option O) × X)) (PN Pt) (Option O) (Pt × Nat) (Option (Pb × X)) where
  τ := PSt Pt Pb X
  t0 := {}
  hon s q := if (Z.ψ q.2).isSome = true ∧ q ∉ s.taken then .ret (none, s) else (read1 s.c q.1 q.2).map fun r =>
    (r.1.map fun p => ((p, (Z.ψ q.2).map (· (r.2.val x0))), r.2.val x0 q.2), { s with c := r.2 })
  net s q := match q with
    | .look i g => match Z.ψ g with
      | some φ => (readAll i (Z.D g) s.c).map fun r =>
          (if r.1 then some (φ (r.2.val x0)) else none, { s with c := r.2, seen := if r.1 then g :: s.seen else s.seen })
      | none => .ret (none, s)
    | .take i g => .ret (none, if g ∈ s.seen then { s with taken := (i, g) :: s.taken } else s)

def tr (r : Req Pt L X O) : Req Pt (L ⊕ Nat) X O := ⟨.inl r.lab, r.W, r.G, r.fn⟩
def rq (Z : Par X O) (g : Nat) (W : List Pt) (φ : (Nat → X) → O) : Req Pt (L ⊕ Nat) X O := ⟨.inr g, W, Z.D g, φ⟩
inductive Act (Pt : Type) | ask (g : Nat) (W : List Pt) | take (g : Nat) (W : List Pt)
abbrev LP (Pt Pb L X O α : Type) := Prog (BH Pt (L ⊕ Nat) X O) (BB Pb O) α
/-- The record is not published, or the party has its value. -/
def clear (Z : Par X O) (got : Nat → Option O) (g : Nat) : Bool := (Z.ψ g).isNone || (got g).isSome
/-- Load the records in turn, up to the first that the party does not hold. -/
def loadAll (i : Pt) : List Nat → LP Pt Pb L X O Unit
  | [] => .ret ()
  | g :: l => .ask (.info i g) fun a => match a with | .pub (some _) => loadAll i l | _ => .ret ()
def up : BB Pb O → Option O → BB (Pb × Option O) O
  | .pub o, v => .pub (o.map (·, v))
  | .bit b, _ => .bit b
  | .val o, _ => .val o
noncomputable def publish (Z : Par X O) (B : BoxPar Pt X O) :
    Proto (BH Pt L X O) (BB (Pb × Option O) O) (Pt × Act Pt) Unit (BH Pt (L ⊕ Nat) X O) (BB Pb O) where
  τ := Pt → Nat → Option O
  t0 := fun _ _ => none
  hon s q := match q with
    | .info i g => if clear Z (s i) g then (call (.info i g)).map fun a => (up a (s i g), s) else .ret (.pub none, s)
    | .opn i r => if r.G.all (clear Z (s i)) then (call (.opn i (tr r))).map fun a => (up a none, s)
        else if B.cor i = false ∧ i ∈ r.W ∧ B.Q r.W ∧ B.adm r.G r.fn then
          (loadAll i (r.G.takeWhile (clear Z (s i)))).map fun _ => (.bit false, s)
        else .ret (.bit false, s)
    | .get i r => (call (.get i (tr r))).map fun a => (up a none, s)
  net s q := match q.2 with
    | .ask g W => match Z.ψ g with
      | some φ => (call (.opn q.1 (rq Z g W φ))).map fun _ => ((), s)
      | none => .ret ((), s)
    | .take g W => match Z.ψ g with
      | some φ => (call (.get q.1 (rq Z g W φ))).map fun a => match a with
        | .val (some v) => ((), put s q.1 (put (s q.1) g (some v)))
        | _ => ((), s)
      | none => .ret ((), s)

abbrev Ent (Pt L X O : Type) := Pt × Req Pt L X O × O
structure SS (Pt L X O : Type) where
  /-- the log below, and how many entries of the log above it covers -/
  log : List (Ent Pt (L ⊕ Nat) X O) := []
  seen : Nat := 0
  al : List (Pt × Req Pt (L ⊕ Nat) X O) := []
def SS.cur (t : SS Pt L X O) (l : List (Ent Pt L X O)) : List (Ent Pt (L ⊕ Nat) X O) :=
  (l.take (l.length - t.seen)).map (fun e => (e.1, tr e.2.1, e.2.2)) ++ t.log
abbrev IA (Pt L X O A : Type) := BN Pt L X O ⊕ (PN Pt ⊕ A)
abbrev IC (Pt L X O C : Type) := BD Pt L X O ⊕ (Option O ⊕ C)
def withLog {α : Type} (k : List (Ent Pt L X O) → Prog (IA Pt L X O A) (IC Pt L X O C) α) : Prog (IA Pt L X O A) (IC Pt L X O C) α :=
  .ask (.inl .log) fun a => match a with | .inl (.log l) => k l | _ => Prog.fail
noncomputable def step (Z : Par X O) (B : BoxPar Pt X O) (A C : Type) (t : SS Pt L X O) :
    (Pt × Act Pt) ⊕ (BN Pt (L ⊕ Nat) X O ⊕ A) → Prog (IA Pt L X O A) (IC Pt L X O C) ((Unit ⊕ (BD Pt (L ⊕ Nat) X O ⊕ C)) × SS Pt L X O)
  | .inl (i, .ask g W) => match Z.ψ g with
    | some φ => if B.cor i = false ∧ i ∈ W ∧ B.Q W ∧ B.adm (Z.D g) φ then
        .ask (.inr (.inl (.look i g))) fun a => match a with
          | .inr (.inl (some v)) => withLog fun l => .ret (.inl (), { t with log := (i, rq Z g W φ, v) :: t.cur l, seen := l.length })
          | _ => .ret (.inl (), t)
      else .ret (.inl (), t)
    | none => .ret (.inl (), t)
  | .inl (i, .take g W) => match Z.ψ g with
    | some φ => if (i, rq Z g W φ) ∈ t.al then .ask (.inr (.inl (.take i g))) fun _ => .ret (.inl (), t) else .ret (.inl (), t)
    | none => .ret (.inl (), t)
  | .inr (.inl .log) => withLog fun l => .ret (.inr (.inl (.log (t.cur l))), t)
  | .inr (.inl (.allow i r)) => match r with
    | ⟨.inl x, W, G, φ⟩ => .ask (.inl (.allow i ⟨x, W, G, φ⟩)) fun a => match a with
      | .inl (.bit b) => .ret (.inr (.inl (.bit b)), t)
      | _ => Prog.fail
    | r => if (∃ v, (i, r, v) ∈ t.log) ∧ ∀ j ∈ r.W, B.cor j = false → ∃ v, (j, r, v) ∈ t.log then
        .ret (.inr (.inl (.bit true)), { t with al := (i, r) :: t.al }) else .ret (.inr (.inl (.bit false)), t)
  | .inr (.inr a) => .ask (.inr (.inr a)) fun c => match c with | .inr (.inr c) => .ret (.inr (.inr c), t) | _ => Prog.fail
noncomputable def sim (Z : Par X O) (B : BoxPar Pt X O) (A C : Type) :
    Simu ((Pt × Act Pt) ⊕ (BN Pt (L ⊕ Nat) X O ⊕ A)) (Unit ⊕ (BD Pt (L ⊕ Nat) X O ⊕ C)) (IA Pt L X O A) (IC Pt L X O C) :=
  ⟨SS Pt L X O, {}, step Z B A C⟩

end Frm.Pub
