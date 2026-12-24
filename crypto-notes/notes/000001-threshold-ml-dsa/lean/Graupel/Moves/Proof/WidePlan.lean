import Graupel.Moves.Proof.Boxes
import Graupel.Moves.Proof.SumPlan
/-! # Across resharing under adaptive corruption: the games on single attempts, and their hops -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (cut coins Sealed)
open Classical Finset Function Common Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common (Game Layer Nothing Sends)
open Graupel.Adaptive.After (staged blank)
open Graupel.Tamper (above any)
variable {Q Z σ γ π τ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator} {L : Line}

/-- The keys with the machines' present shares. -/
abbrev Dealt (L : Line) := Up.Keys engine × (Seat L → RQ)
/-- The state of a layer below: the keys, the values of resharing, the rules' memory and the state of the code. -/
abbrev Floor (E : Evaluator) (L : Line) (σ : Type) := Up.Keys engine × (Deal.Record L × Deal.Stock L) × Memory E L × σ
/-- The record of resharing after a request with this reply. -/
def marking (r : Deal.Record L) : (x : Call E L) → x.Reply → Deal.Record L | .mark m, some _ => r.fall m | _, _ => r
/-- The answers: by code under the rules, on the present shares, and by the real steps of resharing on the tables cell. -/
def answering (F : Primitives E) (cell : (z : Deal.Cell L) → Prog Z V z.Ans) (code : Setting E → Dealt L → Code V E L σ) :
    (x : Both E L) → Floor E L σ → Prog Z V (x.Reply × Floor E L σ)
  | .inl x, (κ, ρ, s) => let P : Setting E := ⟨F, .above κ.table⟩
      (fun r => (r.1, κ, (marking ρ.1 x r.1, ρ.2), r.2)) <$> (code P (κ, ρ.2.share)).serve P x s
  | .inr y, (κ, ρ, m, s) => (fun r => (r.1, κ, r.2, m.stored y r.1, s)) <$> Deal.serve (.above κ.table) cell none y ρ
variable (L) in
/-- A layer in three stages that deals the key, gives these answers, and returns whether the caller forged on a message off
the list that rel chooses, with no flag set. -/
def vault (S : Source) (F : Primitives E) (rel : Bool) (ν : (z : Z) → PMF (V z)) (up : (z : Top) → Prog (Q ⊕ Z) (Two R V) (z.Ans engine))
    (cell : (z : Deal.Cell L) → Prog (Q ⊕ Z) (Two R V) z.Ans) (code : Setting E → Dealt L → Code (Two R V) E L σ) (s₀ : σ) (ok : σ → Prop) :
    Layer (Public engine) (Asked E L S) Output Unit R Bool :=
  staged ν (answering F cell code) (fun o s => (· && decide (¬ s.2.2.1.bad ∧ (∀ c, ¬ (s.2.2.1.book c).bad) ∧ ok s.2.2.2)) <$>
      Up.forges s.1.table up o (if rel then s.2.2.1.freed else s.2.2.1.mus)) false
    (fun _ => do
      let κ ← (Two.Up.start engine).via up; let a ← sample (unif (Fin (L.t 0 - 1) → RQ))
      pure (blank κ.table.toPublic, ((κ, (.start, .start (ringElement κ.x') a), .start, s₀) : Floor E L σ)))
    (fun x s => if x.isEarly then answering F cell code x s else pure (any x, s))
    (fun c s => (fun y => (y.1, After.put s.1 y, s.2)) <$> sample (S.draw c (above s.1)))
    fun d s => pure (d.1.passes s.1, d.1.low s.1, (s.2.1.1.dealt, s.2.1.2.changed d.1.shares), s.2.2.1.dealt d.2, s.2.2.2)
variable (P : Setting E) (κ : Dealt L)
/-- The test for a release at one party. -/
def frees (y : Live E L) (l' : Fin P4) : Prop := Falls.Sums.Holds E P.T κ.1.x' y.j y.b y.a y.pick.2 l'

/-- The tables of the games. Each game reads some of them. -/
inductive Table' (L : Line)
  | top (z : Top) | «seal» (z : Stem × Opener) | own (z : Commit.Own (seals caps engine)) | coin (z : Toss) | gate (z : Gate.Cell)
  | pad (c : L.Place) (z : Edge) | place (z : Place L) | deal (z : Deal.Cell L) | fresh (z : (Digest × ByParty Digest) × Digest)
abbrev Table'.Ans : Table' L → Type
  | top z => z.Ans engine | .seal _ => Digest × Digest × Rounded | own z => z.Ans | coin _ | fresh _ => Digest | gate _ => Opener
  | pad .. => Pads | place z => z.Ans | deal z => z.Ans
def Table'.law : (z : Table' L) → PMF z.Ans
  | top z => Sign.Top.dist engine z | .seal _ => unif _ | own z => z.dist | coin _ => unif _ | fresh _ => unif _ | gate _ => unif _
  | pad .. => unif _ | place z => z.law | deal z => z.law
/-- One private call. -/
def table (z : Table' L) : Prog (Q ⊕ Table' L) (Two R Table'.Ans) z.Ans := call (Sum.inr z)
/-- The pads that were given. -/
abbrev Given (L : Line) := L.Place × Edge → Option Pads
/-- A pad: the given one, or that of the table. -/
def Given.read (W : Given L) (c : L.Place) (z : Edge) : Prog (Q ⊕ Table' L) (Two R Table'.Ans) Pads := (W (c, z)).elim (table (.pad c z)) pure
/-- The signed pads of j with the other signers of x. -/
def Given.pad (W : Given L) (x : Input E L) (j : Party) : Prog (Q ⊕ Table' L) (Two R Table'.Ans) Pads :=
  Up.among (W.read x.batch.t.c) (x.name P) x.set j

/-! ## The real steps -/
/-- The steps of Protocol on the present shares, over the games on the gate. Pads and coins come from tables. -/
def plain : Code (Two Gates.Call.Reply (Table'.Ans (L := L))) E L (Given L) :=
  let up (z : Top) := table (R := Gates.Call.Reply) (L := L) (.top z); let read (z : Place L) := table (R := Gates.Call.Reply) (.place z)
  let «seal» (z : Stem × Opener) := table (R := Gates.Call.Reply) (L := L) (.seal z)
  let gate (x : Gates.Call) : Prog _ (Two Gates.Call.Reply (Table'.Ans (L := L))) x.Reply := call (Sum.inl x)
  { up := up
    commit st o _ := «seal» (st, o)
    coin _ tid l pieces s := (·, s) <$> table (.coin (tid, l, pieces))
    gate d i k a _ := gate (.inl (.ask d i k a))
    edge c k x i j s := (part k ·, s) <$> s.read c ((k, x), i, j)
    value e s := (·, s) <$> gate (.inl (.edge e))
    look := read
    give c z v s := pure (update s (c, z) (some v))
    enter e v s := (fun _ => s) <$> gate (.inr (e, v))
    lot _ j string tid s := read ⟨j.1, j.2, string, .coinOpener, ⟨tid, 0, 0⟩⟩ >>= fun o => (·.1, s) <$> «seal» (.coin tid j.2, o)
    fix _ u s := do
      let y ← u.nonce P read (κ.2 (u.B.t.c, u.j)); let v ← s.pad P (.w u.B u.a) u.j
      let o ← read ⟨u.B.t.c, u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩; let c ← «seal» (.w (u.B.rid P) u.a u.j, o)
      pure ((c.1, c.2.2 + round14 (Common.image P.T.A y + v.1)), s)
    bare _ j string tid s := (·, s) <$> read ⟨j.1, j.2, string, .coinOpener, ⟨tid, 0, 0⟩⟩
    «unseal» _ u s := (·, s) <$> read ⟨u.B.t.c, u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩
    test st c o s := (fun y => (if y.1 = c then some y.2 else none, s)) <$> «seal» (st, o)
    settle _ _ _ s := pure s
    free d j a o s := (fun _ => s) <$> gate (.inl (.free d j a o))
    emit j string W s := do
      let r ← each 56 fun a => if a ∈ W.I then read ⟨W.t.c, j, string, .wOpener, ⟨W.rid P, a, 0⟩⟩ else pure 0
      (·, s) <$> gate (.inl (.send (W.view P) j W.t.signers W.I r))
    tell _ y s := do let v ← y.value P read (κ.2 (y.B.t.c, y.j)); (fun p => (v + p.2.1, s)) <$> s.pad P (y.onValue P) y.j
    close _ y v' l' s := do
      let z ← y.response P read up (κ.2 (y.B.t.c, y.j)) v' l'; let p ← s.pad P (y.onResponse P v') y.j
      let f ← y.lock P read up (κ.2 (y.B.t.c, y.j)) v' l'; let p' ← s.pad P (y.onLock P v' l') y.j
      pure ((cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2), s)
    mark i s := pure (κ.2 i, s)
    sync _ _ _ s := pure s
    frees := frees P κ }
variable (L) (S : Source) (F : Primitives E) (rel : Bool)
def gated : Layer (Public engine) (Asked E L S) Output Unit Gates.Call.Reply Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z)) plain (fun _ => none) fun _ => True
variable {L}

/-! ## Commitments as a box -/
section
local instance : Zero (seals caps engine).Stream := inferInstanceAs (Zero (Digest × Rounded))
def box (x : Commit.Call (seals caps engine)) : Prog (_ ⊕ Table' L) (Two Sealed Table'.Ans) x.Reply := call (Sum.inl x)
/-- The steps over the games on commitments, with the gate's late keys. -/
def sealing : Code (Two Sealed (Table'.Ans (L := L))) E L (Gate.State × Given L) :=
  let up (z : Top) := box (L := L) (.ora (.inl z)); let read (z : Place L) := table (R := Sealed) (.place z)
  let gate (x : Gate.Call) (s : Gate.State × Given L) : Prog _ (Two Sealed (Table'.Ans (L := L))) (x.Reply × Gate.State × Given L) :=
    (fun r => (r.1, r.2, s.2)) <$> Gate.lateHost (fun z => table (.gate z)) x s.1
  { up := up
    commit st o _ := box (.ora (.inr (st, o)))
    coin _ tid l pieces s := (·, s) <$> table (.coin (tid, l, pieces))
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s
    edge c k x i j s := (part k ·, s) <$> s.2.read c ((k, x), i, j)
    value e := gate (.edge e)
    look := read
    give c z v s := pure (s.1, update s.2 (c, z) (some v))
    enter e v s := pure (entered s.1 e v, s.2)
    lot h j _ tid s := (fun r => ((r.map (·.1)).getD 0, s)) <$> box (.lot h (.coin tid j.2) none)
    fix h u s := do
      let y ← u.nonce P read (κ.2 (u.B.t.c, u.j)); let v ← s.2.pad P (.w u.B u.a) u.j
      (fun r => let r := r.getD (0, none); ((r.1, (r.2.getD 0).2), s)) <$>
        box (.lot h (.w (u.B.rid P) u.a u.j) (some (0, round14 (Common.image P.T.A y + v.1))))
    bare h _ _ _ s := (·.getD 0, s) <$> box (.opens h)
    «unseal» h _ s := (·.getD 0, s) <$> box (.opens h)
    test st c o s := (·, s) <$> box (.test st c o)
    settle _ _ _ s := pure s
    free d j a o s := Prod.snd <$> gate (.free d j a o) s
    emit j _ W := gate (.send (W.view P) j W.t.signers W.I 0)
    tell _ y s := do let v ← y.value P read (κ.2 (y.B.t.c, y.j)); (fun p => (v + p.2.1, s)) <$> s.2.pad P (y.onValue P) y.j
    close _ y v' l' s := do
      let z ← y.response P read up (κ.2 (y.B.t.c, y.j)) v' l'; let p ← s.2.pad P (y.onResponse P v') y.j
      let f ← y.lock P read up (κ.2 (y.B.t.c, y.j)) v' l'; let p' ← s.2.pad P (y.onLock P v' l') y.j
      pure ((cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2), s)
    mark i s := pure (κ.2 i, s)
    sync _ _ _ s := pure s
    frees := frees P κ }
variable (L) in
def committed : Layer (Public engine) (Asked E L S) Output Unit Sealed Bool :=
  vault L S F rel Table'.law (fun z => box (.ora (.inl z))) (fun z => table (.deal z)) sealing (.start, fun _ => none) fun _ => True
end

/-! ## Values that wait for the opening -/
variable (L) in
/-- The setting of the games on pads. -/
abbrev pads : Pad.Setup := { X := Input E L, M := Masked × Context, G := Pads, name := Input.name P, set := Input.set }
/-- The state of the commitments with bodies and fixed streams, the gate, the coins that were due, and the states of the
routines on pads and coins. -/
structure Waiting (L : Line) (π τ : Type) where
  (seals : Commit.State (seals caps engine)) (body : Handle → Digest × Rounded) (stream : Handle → Option (Digest × Rounded))
  (gate : Gate.State) (kept : Job L × ByParty Digest → Option (List Digest × Digest)) (pads : π) (coins : τ)
def Waiting.start (p : π) (c : τ) : Waiting L π τ := ⟨.start _, 0, fun _ => none, .start, fun _ => none, p, c⟩
section
variable (pad : (x : Pads.Call (pads L P) L.Place) → π → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (x.Reply × π))
  (toss : Toss.Call coins → τ → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Digest × τ))
/-- The signed pads of j with the parties of l, read one by one. -/
def edges (c : L.Place) (name : Masked × Context) (j : Party) : List Party → π → Prog (Q ⊕ Table' L) (Two R Table'.Ans) (Pads × π)
  | [], p => pure (0, p)
  | k :: l, p => pad (.run c (.edge name (min j k) (max j k))) p >>= fun r => (fun t => (Up.signed j k r.1 + t.1, t.2)) <$> edges c name j l r.2
/-- The steps with late openers, where the share of w is formed when w is fixed or its party is corrupted. -/
def waiting : Code (Two R (Table'.Ans (L := L))) E L (Waiting L π τ) :=
  let up (z : Top) := table (R := R) (L := L) (.top z); let read (z : Place L) := table (R := R) (.place z)
  let cell (z : Commit.Cell (seals caps engine)) := (Commit.factored _ z).via fun z => table (R := R) (L := L) (.own z)
  let gate := Gate.lateHost fun z => table (R := R) (L := L) (.gate z)
  { up := up
    commit st o s := s.seals.read cell st o
    coin m tid l pieces s := m.due P s.seals (fun z => table (.own (.inr z))) s.kept tid l pieces >>= fun
      | none => (fun r => (r.1, { s with coins := r.2 })) <$> toss (.ask (tid, l, pieces) false) s.coins
      | some (.inl c) => pure (c, s)
      | some (.inr y) => (fun r => (r.1, { s with coins := r.2, kept := update s.kept y (some (pieces, r.1)) })) <$>
          toss (.ask (tid, l, pieces) true) s.coins
    gate d i k a s := Prod.fst <$> gate (.ask d i k a) s.gate
    edge c k x i j s := (fun r => (part k r.1, { s with pads := r.2 })) <$> pad (.run c (.edge (k, x) i j)) s.pads
    value e s := (fun r => (r.1, { s with gate := r.2 })) <$> gate (.edge e) s.gate
    look := read
    give c z v s := (fun r => { s with pads := r.2 }) <$> pad (.give c z v) s.pads
    enter e v s := pure { s with gate := entered s.gate e v }
    lot h j _ tid s := (fun r => ((r.1.map (·.1)).getD 0, { s with seals := r.2 })) <$> s.seals.lot (unif Digest) h (.coin tid j.2) false
    fix h u s := (fun r => let y := r.1.getD (0, none)
      ((y.1, (y.2.getD 0).2), { s with seals := r.2, body := update s.body h (y.2.getD 0) })) <$>
      s.seals.lot (unif Digest) h (.w (u.B.rid P) u.a u.j) true
    bare h _ _ _ s := do
      let u ← toss .draw s.coins; let x ← sample (unif Rounded)
      (fun r => (r.1.getD 0, { s with seals := r.2, coins := u.2 })) <$> s.seals.opens h (u.1, x)
    «unseal» h u s := do
      let x ← (s.stream h).elim (do
        let y ← u.nonce P read (κ.2 (u.B.t.c, u.j))
        let v ← edges P pad u.B.t.c (.w, ⟨u.B.rid P, u.a, 0⟩) u.j (u.B.t.signers.erase u.j).sort s.pads
        pure (s.body h - (0, round14 (Common.image P.T.A y + v.1.1)), v.2)) fun x => pure (x, s.pads)
      (fun r => (r.1.getD 0, { s with seals := r.2, pads := x.2 })) <$> s.seals.opens h x.1
    test st c o s := (fun r => (r.1, { s with seals := r.2 })) <$> s.seals.test cell true st c o
    settle m W a s := do
      let B := W.toFixed; let H := B.t.signers \ (m.book B.t.c).marked
      let p ← pad (.run B.t.c (.all (.w B a))) s.pads
      let y ← each 128 fun k => if k ∈ H then m.worth P read up (κ.2 (B.t.c, k)) (.w B a) k else pure 0
      let h (k : Party) := (m.at' k B a).map (·.2.1)
      pure { s with
        pads := p.2
        stream := fun g => if e : ∃ k ∈ H, h k = some g then some (s.body g - (0, round14 (y e.choose + p.1 e.choose).1)) else s.stream g }
    free d j a o s := (fun r => { s with gate := r.2 }) <$> gate (.free d j a o) s.gate
    emit j _ W s := (fun r => (r.1, { s with gate := r.2 })) <$> gate (.send (W.view P) j W.t.signers W.I 0) s.gate
    tell _ y s := do
      let v ← y.value P read (κ.2 (y.B.t.c, y.j))
      (fun p => (v + p.1.2.1, { s with pads := p.2 })) <$> pad (.run y.B.t.c (.pad (y.onValue P) y.j)) s.pads
    close _ y v' l' s := do
      let z ← y.response P read up (κ.2 (y.B.t.c, y.j)) v' l'
      let p ← pad (.run y.B.t.c (.pad (y.onResponse P v') y.j)) s.pads
      let f ← y.lock P read up (κ.2 (y.B.t.c, y.j)) v' l'
      let p' ← pad (.run y.B.t.c (.pad (y.onLock P v' l') y.j)) p.2
      pure ((cut y.B.t.signers (f + p'.1.2.2.1), z + p.1.2.2.2), { s with pads := p'.2 })
    mark i s := (fun r => (κ.2 i, { s with pads := r.2 })) <$> pad (.run i.1 (.mark i.2)) s.pads
    sync _ x i s := (fun r => { s with pads := r.2 }) <$> pad (.run x.batch.t.c (.drop x i)) s.pads
    frees := frees P κ }
end
variable (L)
/-- These steps over the games on coins, with real pads. -/
def tossing : Layer (Public engine) (Asked E L S) Output Unit (fun _ : Toss.Call coins => Digest) Bool :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z))
    (fun P κ => waiting (π := (L.Place → Book (Input E L)) × Given L) P κ (Pads.realHost (pads L P) fun c z => table (.pad c z))
      fun x _ => (·, ()) <$> call (Sum.inl x))
    (.start (fun _ => .start, fun _ => none) ()) fun s => ¬ s.seals.clash ∧ ∀ c, ¬ (s.pads.1 c).bad
/-- The game with fresh coins and the given routines on pads. -/
def padded (s₀ : π) (good : π → Prop)
    (pad : (P : Setting E) → (x : Pads.Call (pads L P) L.Place) → π → Prog (Empty ⊕ Table' L) (Two Nothing Table'.Ans) (x.Reply × π)) :
    Game (Public engine) (Asked E L S) Output :=
  vault L S F rel Table'.law (fun z => table (.top z)) (fun z => table (.deal z))
    (fun P κ => waiting P κ (pad P) (Toss.host coins (fun z => table (.coin z)) (some fun k u => table (.fresh (k, u)))))
    (.start s₀ (.start _)) fun s => ¬ s.seals.clash ∧ good s.pads ∧ ¬ s.coins.bad
/-- The state of the ideal routines, whose type does not read the setting. -/
abbrev Ideal (E : Evaluator) (L : Line) := (L.Place → Book (Input E L)) × Given L × (L.Place → Input E L → Party → Pads)
def realPads := padded L S F rel ((fun _ => .start, fun _ => none) : (L.Place → Book (Input E L)) × Given L) (fun s => ∀ c, ¬ (s.1 c).bad)
  fun P => Pads.realHost (pads L P) fun c z => table (.pad c z)
def idealPads := padded L S F rel ((fun _ => .start, fun _ => none, 0) : Ideal E L) (fun s => ∀ c, ¬ (s.1 c).bad)
  fun P => Pads.idealHost (pads L P) fun c z => table (.pad c z)

/-! ## The hops -/
abbrev Asker (E : Evaluator) := Public engine → Prog _ (Asked E L S) Output
variable {L} in
/-- Marks the requests that answer an oracle call. -/
abbrev isOra : (Both E L ⊕ Change × Digest) ⊕ S.Choice → Bool := onBelow (onBelow Both.isOra)
/-- One statement for all sources, lines and callers. -/
def Each (p : ∀ (L : Line) (S : Source) (E : Evaluator) (_ : Primitives E) (_ : Bool), Asker L S E → Prop) : Prop :=
  ∀ L S E F rel B, Sums.Sized L → p L S E F rel B
/-- The gate's keys are drawn late, and commitments become a box. -/
def Gated : Prop := Each fun L S _ F rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  Gates.real.chance ((gated L S F rel).run B) ≤ (Commit.real _).chance ((committed L S F rel).run B) + (q + 56 * m) / 2 ^ 256
/-- Openers are drawn late. -/
def Seals : Prop := Each fun L S _ F rel B => ∀ q m : ℕ, (∀ i, Law.Calls (isOra S) (B i) q) → Sends (isOra S) B m →
  let k : ℝ := q + 2 ^ 8 * (m + 2)
  (Commit.real _).chance ((committed L S F rel).run B) ≤ (Commit.last _).chance ((committed L S F rel).run B) +
    (k / 2 ^ 319 + 1 / 2 ^ 250 + k * (k - 1) / 2 / 2 ^ 512)
/-- Values wait for the opening. -/
def Waits : Prop := Each fun L S _ F rel B =>
  (Commit.last _).chance ((committed L S F rel).run B) ≤ (Toss.real coins).chance ((tossing L S F rel).run B)
/-- Coins that are due are fresh. -/
def Tosses : Prop := Each fun L S _ F rel B => ∀ k : ℕ, (∀ i, Law.Calls (fun _ => true) (B i) k) →
  (Toss.real coins).chance ((tossing L S F rel).run B) ≤ (realPads L S F rel).chance B + k / 2 ^ 441
/-- Pads show nothing but sums. -/
def Padding : Prop := Each fun L S _ F rel B => (realPads L S F rel).chance B ≤ (idealPads L S F rel).chance B
/-- Padded messages are formed from sums. -/
def Joins : Prop := Each fun L S E F rel B => (idealPads L S F rel).chance B ≤ (Sums.sums L E S rel).chance ((imitate L S F).run B)
end Graupel.Reshare.Moves.Wide
