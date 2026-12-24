import Frm.Box
namespace Frm
open Skel Comp Classical

/-- A computation that calls H and draws no coin. -/
inductive HP (HX HY α : Type) | ret (a : α) | ask (x : HX) (k : HY → HP HX HY α)
def HP.prog {HX HY α : Type} : HP HX HY α → Prog HX HY α
  | .ret a => .ret a
  | .ask x k => .ask x fun y => (k y).prog

noncomputable def det {HX HY α : Type} (τ : Table HX HY) : HP HX HY α → Option α
  | .ret a => some a
  | .ask x k => (look τ x).bind fun y => det τ (k y)

/-- Who is corrupt, and which lists of parties may run a session. -/
structure Pol (Pt : Type) where
  cor : Pt → Bool
  ok : List Pt → Prop
/-- The honest members of V. -/
def honest {Pt : Type} (cor : Pt → Bool) (V : List Pt) : List Pt := V.filter fun j => !cor j
theorem mem_honest {Pt : Type} {cor : Pt → Bool} {V : List Pt} {j} : j ∈ honest cor V ↔ j ∈ V ∧ cor j = false := by simp [honest]
abbrev Appr (Pt In : Type) := Pt × In × Option (List Pt)
variable {Pt Pb In Sl X O HX HY K Out A C : Type}
def Approved (l : List (Appr Pt In)) (i : Pt) (W : List Pt) (m : In) : Prop := (i, m, none) ∈ l ∨ (i, m, some W) ∈ l
/-- All honest parties of W approved m (once = true), or one did (once = false). -/
def Pol.Gate (P : Pol Pt) (once : Bool) (l : List (Appr Pt In)) (W : List Pt) (m : In) : Prop :=
  if once then ∀ i ∈ W, P.cor i = false → Approved l i W m else ∃ i ∈ W, P.cor i = false ∧ Approved l i W m
def Pol.Signed (P : Pol Pt) (once : Bool) (l : List (Appr Pt In)) (m : In) : Prop := ∃ W, P.ok W ∧ P.Gate once l W m

/-- The honest interface: calls of H, approvals of inputs, and the public data of record 0 as a party outputs them. -/
inductive SH (Pt In HX : Type) | hash (x : HX) | approve (a : Appr Pt In) | key (i : Pt)
inductive SB (Pb HY : Type) | y (y : HY) | unit | key (k : Option Pb)

/-- An online program. A slot names the records that it reads, their public data give the set W, and next gives the map that
opens next from the public data, the input and the values opened so far. A one-time slot serves one input, after an echo. -/
structure Prg (Pt Pb In Sl X O HX HY : Type) where
  once : Bool
  G : Sl → List Nat
  W : Sl → List Pb → Option (List Pt)
  next : Sl → List Pb → In → List O → HP HX HY (Option ((Nat → X) → O))
  /-- the value of an echo -/
  o0 : O
/-- Slot, input, and the number of the step (0 for the echo). -/
abbrev Lab (Sl In : Type) := Sl × In × Nat
/-- A session is named by its slot, and by its input too if the slot may serve many. -/
def Prg.name (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (m : In) : Sl × Option In := (a, if Γ.once then none else some m)

abbrev RH (Pt In Sl X O HX : Type) := BH Pt (Lab Sl In) X O ⊕ HX
abbrev RP (Pt Pb In Sl X O HX HY α : Type) := Prog (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) α
inductive Phase (Pt Pb In Sl X O : Type)
  | idle | wait (p : List Pb) (m : In) (vs : List O) (r : Req Pt (Lab Sl In) X O) | done
structure PSt (Pt Pb In Sl X O : Type) where
  appr : List (Appr Pt In) := []
  ph : Sl × Option In → Phase Pt Pb In Sl X O := fun _ => .idle
inductive Act (Sl In : Type) | begin (a : Sl) (m : In) | next (a : Sl) (m : In)

/-- The public data of the records, up to the first that the party does not hold. -/
def infos (i : Pt) : List Nat → RP Pt Pb In Sl X O HX HY (Option (List Pb))
  | [] => .ret (some [])
  | g :: l => .ask (.inl (.info i g)) fun a => match a with
    | .inl (.pub (some p)) => (infos i l).map fun o => o.map (p :: ·)
    | _ => .ret none
def opn (i : Pt) (r : Req Pt (Lab Sl In) X O) : RP Pt Pb In Sl X O HX HY Unit := .ask (.inl (.opn i r)) fun _ => .ret ()
/-- Ask for the next opening, or end the session. -/
def advance (Γ : Prg Pt Pb In Sl X O HX HY) (i : Pt) (a : Sl) (p : List Pb) (W : List Pt) (m : In) (vs : List O) :
    RP Pt Pb In Sl X O HX HY (Phase Pt Pb In Sl X O) :=
  (inR (Γ.next a p m vs).prog).bind fun o => match o with
    | some φ => (opn i ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩).map fun _ => .wait p m vs ⟨(a, m, vs.length + 1), W, Γ.G a, φ⟩
    | none => .ret .done
/-- One step of the honest party i, on its own state. -/
noncomputable def party (Γ : Prg Pt Pb In Sl X O HX HY) (ok : List Pt → Prop) (i : Pt) (s : PSt Pt Pb In Sl X O) :
    Act Sl In → RP Pt Pb In Sl X O HX HY (PSt Pt Pb In Sl X O)
  | .begin a m => match s.ph (Γ.name a m) with
    | .idle => (infos i (Γ.G a)).bind fun o => match o.bind fun p => (Γ.W a p).map (p, ·) with
      | some (p, W) =>
        if ok W ∧ i ∈ W ∧ Approved s.appr i W m then
          (if Γ.once then (opn i ⟨(a, m, 0), W, [], fun _ => Γ.o0⟩).map fun _ => .wait p m [] ⟨(a, m, 0), W, [], fun _ => Γ.o0⟩
           else advance Γ i a p W m []).map fun x => { s with ph := put s.ph (Γ.name a m) x }
        else .ret s
      | none => .ret s
    | _ => .ret s
  | .next a m => match s.ph (Γ.name a m) with
    | .wait p m' vs r => .ask (.inl (.get i r)) fun b => match b with
      | .inl (.val (some v)) => (advance Γ i a p r.W m' (if r.lab.2.2 = 0 then [] else vs ++ [v])).map fun x =>
          { s with ph := put s.ph (Γ.name a m) x }
      | _ => .ret s
    | _ => .ret s

/-- **The honest parties.** A corrupt party runs no code here. -/
noncomputable def run (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) :
    Proto (SH Pt In HX) (SB Pb HY) (Pt × Act Sl In) Unit (RH Pt In Sl X O HX) (BB Pb O ⊕ HY) where
  τ := Pt → PSt Pt Pb In Sl X O
  t0 := fun _ => {}
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, put s a.1 { s a.1 with appr := a :: (s a.1).appr })
    | .key i => .ask (.inl (.info i 0)) fun b => .ret (.key (match b with | .inl (.pub o) => o | _ => none), s)
  net s q := if P.cor q.1 then .ret ((), s) else (party Γ P.ok q.1 (s q.1) q.2).map fun t => ((), put s q.1 t)

/-- See the approvals, let a party load a record, bind an input to a slot, open the next value. -/
inductive EA (Pt In Sl : Type) | appr | hold (i : Pt) (g : Nat) | bind (a : Sl) (m : In) | opn (a : Sl) (m : In)
inductive EC (Pt Pb In O : Type) | appr (l : List (Appr Pt In)) | pub (o : Option Pb) | bit (b : Bool) | val (o : Option O)
structure ESt (Pt Pb In Sl X O : Type) where
  c : Cache Pb X := fun _ => none
  appr : List (Appr Pt In) := []
  held : List (Pt × Nat) := []
  /-- the input of a session and the values opened so far -/
  ph : Sl × Option In → Option (In × List O) := fun _ => none
def pubs (c : Cache Pb X) : List Nat → Option (List Pb)
  | [] => some []
  | g :: l => (c g).bind fun x => (pubs c l).map (x.1 :: ·)
theorem pubs_some {c : Cache Pb X} : ∀ {G p}, pubs c G = some p → ∀ g ∈ G, (c g).isSome
  | g :: l, p, h, g', m => by
    simp only [pubs] at h
    cases x : c g with
    | none => rw [x] at h; cases h
    | some y =>
      rw [x] at h
      cases z : pubs c l with
      | none => rw [z] at h; cases h
      | some q => exact (List.mem_cons.1 m).elim (fun w => by rw [w, x]; rfl) (pubs_some z g')
/-- The slot is valid, the input is approved for some allowed set, and an honest party holds the records of the slot. -/
def ESt.Ready (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (s : ESt Pt Pb In Sl X O) (a : Sl) (m : In) : Prop :=
  ∃ p W, pubs s.c (Γ.G a) = some p ∧ Γ.W a p = some W ∧ P.Signed Γ.once s.appr m ∧
    ∃ i, P.cor i = false ∧ ∀ g ∈ Γ.G a, (i, g) ∈ s.held

/-- **The ideal execution** of Γ on a source beside H. It has no parties, no sets of openings and no sharing. -/
noncomputable def exec (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) :
    Proto (SH Pt In HX) (SB Pb HY) (EA Pt In Sl) (EC Pt Pb In O) ((Pt × Nat) ⊕ HX) (Option (Pb × X) ⊕ HY) where
  τ := ESt Pt Pb In Sl X O
  t0 := {}
  hon s q := match q with
    | .hash x => (inR (call x)).map fun y => (.y y, s)
    | .approve a => .ret (.unit, { s with appr := a :: s.appr })
    | .key i => (inL (read1 s.c i 0)).map fun x => (.key x.1, { s with c := x.2 })
  net s q := match q with
    | .appr => .ret (.appr s.appr, s)
    | .hold i g => (inL (read1 s.c i g)).map fun x =>
        (.pub x.1, { s with c := x.2, held := if x.1.isSome then (i, g) :: s.held else s.held })
    | .bind a m => if s.ph (Γ.name a m) = none ∧ s.Ready Γ P a m then
        .ret (.bit true, { s with ph := put s.ph (Γ.name a m) (some (m, [])) }) else .ret (.bit false, s)
    | .opn a m => match s.ph (Γ.name a m), pubs s.c (Γ.G a) with
      | some (m', vs), some p => (inR (Γ.next a p m' vs).prog).map fun o => match o with
        | some φ => (.val (some (φ (s.c.val x0))), { s with ph := put s.ph (Γ.name a m) (some (m', vs ++ [φ (s.c.val x0)])) })
        | none => (.val none, s)
      | _, _ => .ret (.val none, s)

/-- The scheme on an MPC layer R, and the ideal execution on a source S. -/
noncomputable def scheme (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (uY : List HY)
    (R : Res (BH Pt (Lab Sl In) X O) (BB Pb O) A C) := (run Γ P).on (R.par (oracle uY))
noncomputable def ideal (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (x0 : X) (uY : List HY) (S : Src Pt Pb X A C) :=
  (exec Γ P x0).on (S.par (oracle uY))

/-- Key generation, public key, and the algorithm of the key holder (signing, decryption, evaluation). -/
structure Alg (K Pb In Out HX HY : Type) where
  gen : Dist K
  pub : K → Pb
  eval : K → In → Prog HX HY Out
inductive FA (Pt In HX : Type) | hash (x : HX) | appr | pub | give (i : Pt) | eval (m : In)
inductive FC (Pt Pb In Out HY : Type) | y (y : HY) | appr (l : List (Appr Pt In)) | pub (p : Pb) | unit | out (o : Out)
/-- **The single-party scheme with approvals**: it evaluates its algorithm on approved inputs, and stops the system on others. -/
noncomputable def Alg.res (F : Alg K Pb In Out HX HY) (P : Pol Pt) (once : Bool) (uY : List HY) :
    Res (SH Pt In HX) (SB Pb HY) (FA Pt In HX) (FC Pt Pb In Out HY) where
  σ := K × Table HX HY × List (Appr Pt In) × List Pt
  init := F.gen.map fun k => (k, [], [], [])
  hon s q := match q with
    | .hash x => (lazy uY s.2.1 x).map fun r => (.y r.1, (s.1, r.2, s.2.2))
    | .approve a => .pure (.unit, (s.1, s.2.1, a :: s.2.2.1, s.2.2.2))
    | .key i => .pure (.key (if i ∈ s.2.2.2 then some (F.pub s.1) else none), s)
  adv s q := match q with
    | .hash x => (lazy uY s.2.1 x).map fun r => (.y r.1, (s.1, r.2, s.2.2))
    | .appr => .pure (.appr s.2.2.1, s)
    | .pub => .pure (.pub (F.pub s.1), s)
    | .give i => .pure (.unit, (s.1, s.2.1, s.2.2.1, i :: s.2.2.2))
    | .eval m => if P.Signed once s.2.2.1 m then
        ((F.eval s.1 m).run (lazy uY) s.2.1).map fun r => (.out r.1, (s.1, r.2, s.2.2)) else .zero

end Frm
