import Frm.Game
namespace Frm.Std
open Skel Comp Classical
variable {Pt Pb In Sl X O Out HX HY α β : Type}

def hbind : HP HX HY α → (α → HP HX HY β) → HP HX HY β
  | .ret a, f => f a
  | .ask x k, f => .ask x fun y => hbind (k y) f
/-- All results of the computation have the property p. -/
def All (p : α → Prop) : HP HX HY α → Prop
  | .ret a => p a
  | .ask _ k => ∀ y, All p (k y)

theorem all_imp {q q' : α → Prop} (h : ∀ a, q a → q' a) : ∀ {p : HP HX HY α}, All q p → All q' p
  | .ret a, z => h a z
  | .ask _ k, z => fun y => all_imp h (z y)
/-- Reveal the public key, give the key to a party, draw slot g for the set W, hand it to a member. -/
inductive SA (Pt : Type) | pub | give (i : Pt) | new (g : Nat) (W : List Pt) | hand (g : Nat) (i : Pt)
structure SSt (Pt X : Type) where
  k : X
  given : List Pt := []
  slot : Nat → Option (List Pt × X) := fun _ => none
  handed : List (Nat × Pt) := []
/-- Record 0 is the key with public data pub k. Record g + 1, for g < n, is drawn from D k, with public data mk W. -/
noncomputable def stdSrc (gen : Dist X) (pub : X → Pb) (D : X → Dist X) (mk : List Pt → Pb) (n : Nat) :
    Src Pt Pb X (SA Pt) (Pb ⊕ Bool) where
  σ := SSt Pt X
  init := gen.map fun k => { k := k }
  hon s q := .pure (match q.2 with
    | 0 => if q.1 ∈ s.given then some (pub s.k, s.k) else none
    | g + 1 => if (g, q.1) ∈ s.handed then (s.slot g).map fun z => (mk z.1, z.2) else none, s)
  adv s q := match q with
    | .pub => .pure (.inl (pub s.k), s)
    | .give i => .pure (.inr true, { s with given := i :: s.given })
    | .new g W => if g < n ∧ s.slot g = none then (D s.k).map fun x => (.inr true, { s with slot := put s.slot g (some (W, x)) })
        else .pure (.inr false, s)
    | .hand g i => if ∃ z, s.slot g = some z ∧ i ∈ z.1 then .pure (.inr true, { s with handed := (g, i) :: s.handed })
        else .pure (.inr false, s)

/-- The key in record 0, and x in all other records. -/
def two (k x : X) : Nat → X | 0 => k | _ + 1 => x
/-- All values that the program opens after vs, in at most j further steps. -/
def trace (Γ : Prg Pt Pb In Sl X O HX HY) (a : Sl) (p : List Pb) (m : In) (v : Nat → X) : Nat → List O → HP HX HY (List O)
  | 0, vs => .ret vs
  | j + 1, vs => hbind (Γ.next a p m vs) fun o => match o with
    | some φ => trace Γ a p m v j (vs ++ [φ v])
    | none => .ret vs

/-- The shape of a program on the standard source. A slot reads the key and at most one drawn record idx a, which serves this
slot and one input only. The program ends after d steps, and its maps read only the records of the slot. -/
structure Shape (Γ : Prg Pt Pb In Sl X O HX HY) (idx : Sl → Option Nat) (d : Nat) : Prop where
  groups : ∀ a, Γ.G a = 0 :: (idx a).toList.map (· + 1)
  fresh : ∀ a g, idx a = some g → Γ.once = true ∧ ∀ a', idx a' = some g → a' = a
  depth : ∀ a p m vs, d ≤ vs.length → Γ.next a p m vs = .ret none
  reads : ∀ a p m vs, All (fun o => ∀ φ, o = some φ → ∀ v v', (∀ g ∈ Γ.G a, v g = v' g) → φ v = φ v') (Γ.next a p m vs)

/-- **Simulatable from the output.** The values opened on a fresh slot, with the table of H, follow from the output of the algorithm:
exactly for a slot that reads the key only, and up to ε for a slot with a drawn record. -/
structure OutSim (Γ : Prg Pt Pb In Sl X O HX HY) (F : Alg X Pb In Out HX HY) (D : X → Dist X) (mk : List Pt → Pb)
    (idx : Sl → Option Nat) (d : Nat) (uY : List HY) (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (ε : Rat) : Prop where
  key : ∀ k a m τ, F.gen.Supp k → idx a = none → Close 0 ((trace Γ a [F.pub k] m (two k k) d []).prog.run (lazy uY) τ)
    (((F.eval k m).bind (sim a [F.pub k] m)).run (lazy uY) τ)
  slot : ∀ k a g W m τ, F.gen.Supp k → idx a = some g →
    Close ε ((D k).bind fun x => (trace Γ a [F.pub k, mk W] m (two k x) d []).prog.run (lazy uY) τ)
      (((F.eval k m).bind (sim a [F.pub k, mk W] m)).run (lazy uY) τ)

abbrev FP (Pt Pb In Out HX HY α : Type) := Prog (FA Pt In HX) (FC Pt Pb In Out HY) α
def liftH : Prog HX HY α → FP Pt Pb In Out HX HY α
  | .ret x => .ret x
  | .ask x k => .ask (.hash x) fun a => match a with | .y y => liftH (k y) | _ => Prog.fail
  | .coin d k => .coin d fun b => liftH (k b)
def getPub (k : Pb → FP Pt Pb In Out HX HY α) : FP Pt Pb In Out HX HY α :=
  .ask .pub fun a => match a with | .pub p => k p | _ => Prog.fail
structure MSt (Pt In Sl O : Type) where
  given : List Pt := []
  ws : Nat → Option (List Pt) := fun _ => none
  handed : List (Nat × Pt) := []
  held : List (Pt × Nat) := []
  ph : Sl × Option In → Option (In × List O) := fun _ => none
  /-- the values that a session will open -/
  tr : Sl × Option In → Option (List O) := fun _ => none
/-- The public data of the records of a slot. -/
def pubsOf (mk : List Pt → Pb) (idx : Sl → Option Nat) (ws : Nat → Option (List Pt)) (p : Pb) (a : Sl) : List Pb :=
  p :: (idx a).toList.map fun g => mk ((ws g).getD [])
/-- Reveal the next value of the list l. -/
noncomputable def replay (s : MSt Pt In Sl O) (nm : Sl × Option In) (m : In) (vs l : List O) : EC Pt Pb In O × MSt Pt In Sl O :=
  match l[vs.length]? with
  | some v => (.val (some v), { s with ph := put s.ph nm (some (m, vs ++ [v])), tr := put s.tr nm (some l) })
  | none => (.val none, { s with tr := put s.tr nm (some l) })

noncomputable def simE (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (mk : List Pt → Pb) (idx : Sl → Option Nat)
    (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) (s : MSt Pt In Sl O) :
    EA Pt In Sl → FP Pt Pb In Out HX HY (EC Pt Pb In O × MSt Pt In Sl O)
  | .appr => .ask .appr fun a => match a with | .appr l => .ret (.appr l, s) | _ => Prog.fail
  | .hold i 0 => if i ∈ s.given then getPub fun p => .ret (.pub (some p), { s with held := (i, 0) :: s.held }) else .ret (.pub none, s)
  | .hold i (g + 1) => if (g, i) ∈ s.handed then .ret (.pub (some (mk ((s.ws g).getD []))), { s with held := (i, g + 1) :: s.held })
      else .ret (.pub none, s)
  | .bind a m => getPub fun p => .ask .appr fun x => match x with
    | .appr l => if s.ph (Γ.name a m) = none ∧ (∃ W, Γ.W a (pubsOf mk idx s.ws p a) = some W) ∧ P.Signed Γ.once l m ∧
          ∃ i, P.cor i = false ∧ ∀ g ∈ Γ.G a, (i, g) ∈ s.held then
        .ret (.bit true, { s with ph := put s.ph (Γ.name a m) (some (m, [])) }) else .ret (.bit false, s)
    | _ => Prog.fail
  | .opn a m => match s.ph (Γ.name a m), s.tr (Γ.name a m) with
    | none, _ => .ret (.val none, s)
    | some (m', vs), some l => .ret (replay s (Γ.name a m) m' vs l)
    | some (m', vs), none => getPub fun p => .ask (.eval m') fun x => match x with
      | .out o => (liftH (sim a (pubsOf mk idx s.ws p a) m' o)).map fun l => replay s (Γ.name a m) m' vs l
      | _ => Prog.fail

noncomputable def simS (n : Nat) (s : MSt Pt In Sl O) : SA Pt → FP Pt Pb In Out HX HY ((Pb ⊕ Bool) × MSt Pt In Sl O)
  | .pub => getPub fun p => .ret (.inl p, s)
  | .give i => .ask (.give i) fun _ => .ret (.inr true, { s with given := i :: s.given })
  | .new g W => if g < n ∧ s.ws g = none then .ret (.inr true, { s with ws := put s.ws g (some W) }) else .ret (.inr false, s)
  | .hand g i => if ∃ W, s.ws g = some W ∧ i ∈ W then .ret (.inr true, { s with handed := (g, i) :: s.handed })
      else .ret (.inr false, s)

/-- It calls the algorithm at the first opening of a session and replays the simulated values. -/
noncomputable def simStd (Γ : Prg Pt Pb In Sl X O HX HY) (P : Pol Pt) (mk : List Pt → Pb) (idx : Sl → Option Nat) (n : Nat)
    (sim : Sl → List Pb → In → Out → Prog HX HY (List O)) :
    Simu (EA Pt In Sl ⊕ (SA Pt ⊕ HX)) (EC Pt Pb In O ⊕ ((Pb ⊕ Bool) ⊕ HY)) (FA Pt In HX) (FC Pt Pb In Out HY) where
  τ := MSt Pt In Sl O
  t0 := {}
  step s q := match q with
    | .inl q => (simE Γ P mk idx sim s q).map fun r => (.inl r.1, r.2)
    | .inr (.inl q) => (simS n s q).map fun r => (.inr (.inl r.1), r.2)
    | .inr (.inr x) => (liftH (call x)).map fun y => (.inr (.inr y), s)

end Frm.Std
