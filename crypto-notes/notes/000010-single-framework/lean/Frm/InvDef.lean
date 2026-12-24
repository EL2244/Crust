import Frm.Game
namespace Frm.Inv
open Skel Comp Classical

structure Cls (Ky Pk Sp In X O HX HY : Type) where
  gen : Dist Ky
  pk : Ky → Pk
  kval : Ky → X
  slot : Ky → Dist (Sp × X)
  s0 : Sp
  x0 : X
  o0 : O
  pt : In → HX
  /-- the next map, on the values of the key and of the slot -/
  nx : Pk → Sp → In → HY → List O → Option (X → X → O)
  d : Nat
  stop : ∀ y s m h vs, d ≤ vs.length → nx y s m h vs = none

inductive Pub (Pt Pk Sp : Type) | key (y : Pk) | slot (W : List Pt) (s : Sp)
variable {Pt Ky Pk Sp In X O Out HX HY : Type} (C : Cls Ky Pk Sp In X O HX HY)

/-- The values that open after vs, in at most j further steps. -/
def Cls.go (k : Ky) (e : Sp × X) (m : In) (h : HY) : Nat → List O → List O
  | 0, _ => []
  | j + 1, vs => match C.nx (C.pk k) e.1 m h vs with
    | some ψ => ψ (C.kval k) e.2 :: Cls.go k e m h j (vs ++ [ψ (C.kval k) e.2])
    | none => []
def Cls.slots (k : Ky) (n : Nat) : Dist (Nat → Sp × X) := prodF (fun _ => C.slot k) (fun _ => (C.s0, C.x0)) (List.range n)

/-- Record 0 is the key, record a + 1 is slot a. -/
def Cls.prg : Prg Pt (Pub Pt Pk Sp) In Nat X O HX HY where
  once := true
  G a := [0, a + 1]
  W _ p := match p with | [.key _, .slot W _] => some W | _ => none
  next a p m vs := match p with
    | [.key y, .slot _ s] => .ask (C.pt m) fun h => .ret ((C.nx y s m h vs).map fun ψ v => ψ (v 0) (v (a + 1)))
    | _ => .ret none
  o0 := C.o0

inductive SA (Pt : Type) | pub | give (i : Pt) | new (a : Nat) (W : List Pt) | hand (a : Nat) (i : Pt)
inductive SC (Pk Sp : Type) | pk (y : Pk) | bit (b : Bool) | sp (s : Sp)
structure SSt (Pt Ky Sp X : Type) where
  k : Ky
  xs : Nat → Sp × X
  given : List Pt := []
  sets : Nat → Option (List Pt) := fun _ => none
  handed : List (Nat × Pt) := []
/-- What the source answers to a read. -/
noncomputable def ans (s : SSt Pt Ky Sp X) (i : Pt) : Nat → Option (Pub Pt Pk Sp × X)
  | 0 => if i ∈ s.given then some (.key (C.pk s.k), C.kval s.k) else none
  | a + 1 => if (a, i) ∈ s.handed then (s.sets a).map fun W => (.slot W (s.xs a).1, (s.xs a).2) else none
/-- **The source**: a key and n slots. The adversary names the set of a slot, sees its public part, and hands it out. -/
@[reducible] noncomputable def Cls.src (n : Nat) : Src Pt (Pub Pt Pk Sp) X (SA Pt) (SC Pk Sp) where
  σ := SSt Pt Ky Sp X
  init := C.gen.bind fun k => (C.slots k n).map fun xs => { k := k, xs := xs }
  hon s q := .pure (ans C s q.1 q.2, s)
  adv s q := .pure <| match q with
    | .pub => (.pk (C.pk s.k), s)
    | .give i => (.bit true, { s with given := i :: s.given })
    | .new a W => if a < n ∧ s.sets a = none then (.sp (s.xs a).1, { s with sets := put s.sets a (some W) }) else (.bit false, s)
    | .hand a i => if ∃ W, s.sets a = some W ∧ i ∈ W then (.bit true, { s with handed := (a, i) :: s.handed }) else (.bit false, s)

inductive GA (Pt In HX : Type) | hash (x : HX) | appr | pub | give (i : Pt) | presign (a : Nat) | run (a : Nat) (m : In)
inductive GC (Pt Pk Sp In O HY : Type) | y (y : HY) | appr (l : List (Appr Pt In)) | pk (y : Pk) | unit | sp (s : Sp) | vals (l : List O)
structure GSt (Pt Ky Sp In X HX HY : Type) where
  k : Ky
  xs : Nat → Sp × X
  τ : Table HX HY := []
  appr : List (Appr Pt In) := []
  given : List Pt := []
  used : List Nat := []
/-- **The single-party game with presignatures.** presign reveals the public part of a slot; run uses the slot once, on an
approved input, reveals all values of the program and erases the slot's values. -/
@[reducible] noncomputable def Cls.single (P : Pol Pt) (n : Nat) (uY : List HY) :
    Res (SH Pt In HX) (SB (Pub Pt Pk Sp) HY) (GA Pt In HX) (GC Pt Pk Sp In O HY) where
  σ := GSt Pt Ky Sp In X HX HY
  init := C.gen.bind fun k => (C.slots k n).map fun xs => { k := k, xs := xs }
  hon s q := match q with
    | .hash x => (lazy uY s.τ x).map fun r => (.y r.1, { s with τ := r.2 })
    | .approve a => .pure (.unit, { s with appr := a :: s.appr })
    | .key i => .pure (.key (if i ∈ s.given then some (.key (C.pk s.k)) else none), s)
  adv s q := match q with
    | .hash x => (lazy uY s.τ x).map fun r => (.y r.1, { s with τ := r.2 })
    | .appr => .pure (.appr s.appr, s)
    | .pub => .pure (.pk (C.pk s.k), s)
    | .give i => .pure (.unit, { s with given := i :: s.given })
    | .presign a => .pure (.sp (s.xs a).1, s)
    | .run a m => if a < n ∧ a ∉ s.used ∧ P.Signed true s.appr m then (lazy uY s.τ (C.pt m)).map fun r =>
        (.vals (C.go s.k (s.xs a) m r.1 C.d []), { s with τ := r.2, used := a :: s.used, xs := setAt s.xs a ((s.xs a).1, C.x0) })
      else .zero

structure Mir (Pt Pk Sp In O : Type) where
  y : Option Pk := none
  given : List Pt := []
  sets : Nat → Option (List Pt × Sp) := fun _ => none
  handed : List (Nat × Pt) := []
  held : List (Pt × Nat) := []
  /-- the input of a slot, and the values that are still to open -/
  ph : Nat → Option (In × Option (List O)) := fun _ => none
def Mir.Ready (P : Pol Pt) (t : Mir Pt Pk Sp In O) (l : List (Appr Pt In)) (a : Nat) (m : In) : Prop :=
  P.Signed true l m ∧ ∃ i, P.cor i = false ∧ (i, 0) ∈ t.held ∧ (i, a + 1) ∈ t.held
noncomputable def Mir.serve (t : Mir Pt Pk Sp In O) (a : Nat) (m : In) (l : List O) : EC Pt (Pub Pt Pk Sp) In O × Mir Pt Pk Sp In O :=
  (.val l.head?, { t with ph := put t.ph a (some (m, some l.tail)) })
@[reducible] noncomputable def simA (P : Pol Pt) (n : Nat) :
    Simu (EA Pt In Nat ⊕ (SA Pt ⊕ HX)) (EC Pt (Pub Pt Pk Sp) In O ⊕ (SC Pk Sp ⊕ HY)) (GA Pt In HX) (GC Pt Pk Sp In O HY) where
  τ := Mir Pt Pk Sp In O
  t0 := {}
  step t q := match q with
    | .inl .appr => .ask .appr fun b => match b with | .appr l => .ret (.inl (.appr l), t) | _ => Prog.fail
    | .inl (.hold i 0) => if i ∈ t.given then .ask .pub fun b => match b with
        | .pk y => .ret (.inl (.pub (some (.key y))), { t with held := (i, 0) :: t.held }) | _ => Prog.fail
        else .ret (.inl (.pub none), t)
    | .inl (.hold i (a + 1)) => match (if (a, i) ∈ t.handed then t.sets a else none) with
        | some e => .ret (.inl (.pub (some (.slot e.1 e.2))), { t with held := (i, a + 1) :: t.held })
        | none => .ret (.inl (.pub none), t)
    | .inl (.bind a m) => .ask .appr fun b => match b with
        | .appr l => if t.ph a = none ∧ t.Ready P l a m then .ret (.inl (.bit true), { t with ph := put t.ph a (some (m, none)) })
            else .ret (.inl (.bit false), t)
        | _ => Prog.fail
    | .inl (.opn a _) => match t.ph a with
        | none => .ret (.inl (.val none), t)
        | some (m, some l) => .ret (.inl (t.serve a m l).1, (t.serve a m l).2)
        | some (m, none) => .ask (.run a m) fun b => match b with
          | .vals l => .ret (.inl (t.serve a m l).1, (t.serve a m l).2) | _ => Prog.fail
    | .inr (.inl .pub) => .ask .pub fun b => match b with | .pk y => .ret (.inr (.inl (.pk y)), t) | _ => Prog.fail
    | .inr (.inl (.give i)) => .ask (.give i) fun _ => .ret (.inr (.inl (.bit true)), { t with given := i :: t.given })
    | .inr (.inl (.new a W)) => if a < n ∧ t.sets a = none then .ask (.presign a) fun b => match b with
        | .sp s => .ret (.inr (.inl (.sp s)), { t with sets := put t.sets a (some (W, s)) }) | _ => Prog.fail
        else .ret (.inr (.inl (.bit false)), t)
    | .inr (.inl (.hand a i)) => if ∃ e, t.sets a = some e ∧ i ∈ e.1 then
        .ret (.inr (.inl (.bit true)), { t with handed := (a, i) :: t.handed }) else .ret (.inr (.inl (.bit false)), t)
    | .inr (.inr x) => .ask (.hash x) fun b => match b with | .y y => .ret (.inr (.inr y), t) | _ => Prog.fail

/-- The plain algorithm ev, and a distribution fake of the opened values that reads its output and public data only. -/
structure Plain (C : Cls Ky Pk Unit In X O HX HY) (Out : Type) where
  ev : Ky → In → HY → Dist Out
  fake : Pk → In → HY → Out → Dist (List O)
variable {D : Cls Ky Pk Unit In X O HX HY} (L : Plain D Out)
def Plain.alg : Alg Ky (Pub Pt Pk Unit) In Out HX HY :=
  ⟨D.gen, fun k => .key (D.pk k), fun k m => .ask (D.pt m) fun h => .coin (L.ev k m h) .ret⟩
/-- For each key that key generation can give, the opened values on a fresh slot are ε-close to those made from the output. -/
def Plain.Hides (ε : Rat) : Prop := ∀ k, D.gen.Supp k → ∀ m h,
  Close ε ((D.slot k).map fun e => D.go k e m h D.d []) ((L.ev k m h).bind (L.fake (D.pk k) m h))
@[reducible] noncomputable def Plain.simB (n : Nat) :
    Simu (GA Pt In HX) (GC Pt Pk Unit In O HY) (FA Pt In HX) (FC Pt (Pub Pt Pk Unit) In Out HY) where
  τ := List Nat
  t0 := []
  step u q := match q with
    | .hash x => .ask (.hash x) fun b => match b with | .y y => .ret (.y y, u) | _ => Prog.fail
    | .appr => .ask .appr fun b => match b with | .appr l => .ret (.appr l, u) | _ => Prog.fail
    | .pub => .ask .pub fun b => match b with | .pub (.key y) => .ret (.pk y, u) | _ => Prog.fail
    | .give i => .ask (.give i) fun _ => .ret (.unit, u)
    | .presign _ => .ret (.sp (), u)
    | .run a m => if a < n ∧ a ∉ u then .ask (.eval m) fun b => match b with
        | .out o => .ask (.hash (D.pt m)) fun b => match b with
          | .y h => .ask .pub fun b => match b with
            | .pub (.key y) => .coin (L.fake y m h o) fun l => .ret (.vals l, a :: u)
            | _ => Prog.fail
          | _ => Prog.fail
        | _ => Prog.fail
      else Prog.fail

end Frm.Inv
