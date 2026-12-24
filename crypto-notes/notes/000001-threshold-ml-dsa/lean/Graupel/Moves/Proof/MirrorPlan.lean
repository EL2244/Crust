import Graupel.Moves.Proof.MirrorSane
/-! # Across resharing: both sides of the simulation by the layer front, at fixed tables -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
open Classical Finset Function Common Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Common.Hop (eval val)
open Graupel.Reshare.Moves.Wide (Setting Memory Table' Both Top Place table frees part cut)
open scoped ENNReal
variable {E : Evaluator} {L : Line} {kem : Kem}

/-! ## Fixed tables -/
/-- The tables of the gate: its values and its masks. -/
abbrev Latch := Gate.Edge ⊕ Digest × Party × Key × Attempt
abbrev Latch.Ans : Latch → Type := Two (fun _ => Key) fun _ => Opener
/-- The tables below front. -/
abbrev Ground (L : Line) := Latch ⊕ Table' L
abbrev Ground.Ans : Ground L → Type := Two Latch.Ans Table'.Ans
/-- The values of all tables: those below front, and those of front. -/
structure Data (L : Line) (kem : Kem) where (ground : (z : Ground L) → z.Ans) (side : (z : Side L kem.CT) → z.Ans)
namespace Data
variable (D : Data L kem)
def tab (z : Table' L) : z.Ans := D.ground (.inr z)
def top (z : Top) : z.Ans engine := D.tab (.top z)
/-- The tables that the players and the hidden stores read. -/
def oracle : (z : Oracle) → z.Ans
  | .H x => D.top (.inl (.inl (.inl (.h x))))
  | .expandA ρ => D.top (.inr (.a ρ))
  | .halvesSk seed => D.top (.inr (.main seed))
  | .halvesOk seed => D.top (.inr (.sub seed))
  | .coinCommit tid i o => let y := D.tab (.seal (.coin tid i, o)); (y.1, y.2.1)
  | .coin tid l pieces => D.tab (.coin (tid, l, pieces))
  | .blockId coin b => D.top (.inl (.inr (.name coin b)))
  | .streams id => D.top (.inl (.inr (.gen id)))
  | .wCommit rid a i o => let y := D.tab (.seal (.w rid a i, o)); (y.1, y.2.2)
  | .gate view i κ a => D.ground (.inl (.inr (view, i, κ, a)))
  | .lockMatrix rid a ct tag => D.top (.inl (.inl (.inr ⟨((rid, a), ct), tag⟩)))
  | .zMask rid a i uk => D.top (.inl (.inl (.inl (.hide (rid, a) i uk))))
def oracles : (z : Oracles) → z.Ans | .inl z => D.oracle z | .inr z => D.side (.inr z)
def spot : (z : Spot L kem.CT) → z.Ans
  | .pad c z => D.tab (.pad c z) | .gate e => D.ground (.inl (.inl e)) | .coins z => D.tab (.place z) | .deal z => D.tab (.deal z)
  | .own z => D.side (.inl z)
end Data

/-! ## The answers below front -/
/-- The state below front beside the rules' memory: the record and the values of resharing, the pads that were given, the
record of the gate and the gate values that were given. -/
structure Base (L : Line) where
  (r : Deal.Record L) (s : Deal.Stock L) (pads : Wide.Given L) (gate : Gate.Record) (values : Gate.Edge → Option Key)
abbrev Low' (L : Line) := Prog (Ground L) Ground.Ans
def up (z : Top) : Low' L (z.Ans engine) := table (.top z)
def look (z : Place L) : Low' L z.Ans := table (.place z)
def gate (x : Gate.Call) (b : Base L) : Low' L (x.Reply × Base L) := (fun r => (r.1, { b with gate := r.2 })) <$>
  Gate.realHost (fun e => (b.values e).elim (call (Sum.inl (Sum.inl e))) pure) (fun z => call (Sum.inl (Sum.inr z))) x b.gate
/-- The real steps on single attempts, with the real gate and the present shares in their state. -/
def flat (P : Setting E) (κ : Up.Keys engine) : Wide.Code (Ground.Ans (L := L)) E L (Base L) :=
  let «seal» (z : Wide.Stem × Opener) : Low' L _ := table (.seal z)
  { up := up
    commit st o _ := «seal» (st, o)
    coin _ tid l pieces b := (·, b) <$> table (.coin (tid, l, pieces))
    gate d i k a _ := call (Sum.inl (Sum.inr (d, i, k, a)))
    edge c k x i j b := (part k ·, b) <$> b.pads.read c ((k, x), i, j)
    value e := gate (.edge e)
    look := look
    give c z v b := pure { b with pads := update b.pads (c, z) (some v) }
    enter e v b := pure { b with values := update b.values e (some v), gate := { b.gate with
      read := update b.gate.read e true, bad := b.gate.bad || b.gate.read e || (b.gate.star e.2.1 e.2.2).isSome } }
    lot _ j string tid b := look ⟨j.1, j.2, string, .coinOpener, ⟨tid, 0, 0⟩⟩ >>= fun o => (·.1, b) <$> «seal» (.coin tid j.2, o)
    fix _ u b := do
      let y ← u.nonce P look (b.s.share (u.B.t.c, u.j)); let v ← b.pads.pad P (.w u.B u.a) u.j
      let o ← look ⟨u.B.t.c, u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩; let c ← «seal» (.w (u.B.rid P) u.a u.j, o)
      pure ((c.1, c.2.2 + round14 (Common.image P.T.A y + v.1)), b)
    bare _ j string tid b := (·, b) <$> look ⟨j.1, j.2, string, .coinOpener, ⟨tid, 0, 0⟩⟩
    «unseal» _ u b := (·, b) <$> look ⟨u.B.t.c, u.j, u.s, .wOpener, ⟨u.B.rid P, u.a, 0⟩⟩
    test st c o b := (fun y => (if y.1 = c then some y.2 else none, b)) <$> «seal» (st, o)
    settle _ _ _ b := pure b
    free d j a o b := Prod.snd <$> gate (.free d j a o) b
    emit j string W b := do
      let r ← each 56 fun a => if a ∈ W.I then look ⟨W.t.c, j, string, .wOpener, ⟨W.rid P, a, 0⟩⟩ else pure 0
      gate (.send (W.view P) j W.t.signers W.I r) b
    tell _ y b := do let v ← y.value P look (b.s.share (y.B.t.c, y.j)); (fun p => (v + p.2.1, b)) <$> b.pads.pad P (y.onValue P) y.j
    close _ y v' l' b := do
      let z ← y.response P look up (b.s.share (y.B.t.c, y.j)) v' l'; let p ← b.pads.pad P (y.onResponse P v') y.j
      let f ← y.lock P look up (b.s.share (y.B.t.c, y.j)) v' l'; let p' ← b.pads.pad P (y.onLock P v' l') y.j
      pure ((cut y.B.t.signers (f + p'.2.2.1), z + p.2.2.2), b)
    mark i b := pure (b.s.share i, { b with r := b.r.fall i })
    sync _ _ _ b := pure b
    frees := frees P (κ, 0) }
/-- The primitives, the count, the tables, the keys after the change and the picked handle. -/
structure World (E : Evaluator) (L : Line) (kem : Kem) where
  (F : Prims E L kem.CT) (rel : Bool) (D : Data L kem) (κ : Up.Keys engine) (pick : Option Digest)
namespace World
variable (G : World E L kem)
abbrev T : Table := .above G.κ.table
abbrev P : Setting E := ⟨G.F.base, G.T⟩
/-- The answer to a request on signing, and to a request on a run of resharing. -/
def ask (m : Memory E L) (b : Base L) (x : Wide.Call E L) : x.Reply × Memory E L × Base L := eval G.D.ground ((flat G.P G.κ).serve G.P x (m, b))
def deal (m : Memory E L) (b : Base L) (y : Deal.Call L) : y.Reply × Memory E L × Base L :=
  let r := eval G.D.ground (Deal.serve G.T (fun z => (table (.deal z) : Low' L _)) none y (b.r, b.s))
  (r.1, m.stored y r.1, { b with r := r.2.1, s := r.2.2 })
/-- The answers to the calls of front. -/
def reply : (x : Both E L ⊕ Side L kem.CT) → Memory E L × Base L → Two Both.Reply Side.Ans x × Memory E L × Base L
  | .inl (.inl x), s => G.ask s.1 s.2 x
  | .inl (.inr y), s => G.deal s.1 s.2 y
  | .inr z, s => (G.D.side z, s)
/-- The layer front with the state below it. -/
structure Right where (h : Holding G.F) (m : Memory E L) (b : Base L)
def right (x : Move (scheme G.F)) (t : G.Right) : PMF (x.Reply × G.Right) :=
  (lawWith (fun y s => .pure (G.reply y s)) (fronting G.F id x t.h) (t.m, t.b)).map fun r => (r.1.1, ⟨r.1.2, r.2.1, r.2.2⟩)
/-- The verdicts. -/
def leftEnd (f : Bytes × Sig) (s : Left G.F) : ℝ≥0∞ := if Clean s.l then fixed G.D.oracles (verdict G.F G.rel f s.g) true else 0
def rightEnd (f : Bytes × Sig) (t : G.Right) : ℝ≥0∞ :=
  if ¬ t.m.bad ∧ (∀ c, ¬ (t.m.book c).bad) ∧ ¬ t.b.gate.bad then fixed G.D.ground (Up.forges G.κ.table up
    (if weight f.2.h ≤ 55 ∧ Fit t.h.log then some f else none) (if G.rel then t.m.freed else t.m.mus)) true else 0
/-- The corrupted parties of a committee, as far as they stay under the threshold. -/
def Under (w : Log (scheme G.F)) (C : L.Place → Finset Party) : Prop :=
  ∀ c, #(C c) < L.t c ∧ (∀ j ∈ C c, w.Corrupt (c, j)) ∧ (#{j | w.Corrupt (c, j)} < L.t c → ∀ j, w.Corrupt (c, j) → j ∈ C c)
/-- The states of both sides at the change. -/
structure Begun (s : Left G.F) (t : G.Right) : Prop where
  first : s.First
  keys : s.g.κ = Tamper.above G.κ ∧ s.g.handle = G.pick ∧ s.g.log.pub.1 = G.T
  log : t.h.log = s.g.log ∧ t.h.roll = s.g.roll ∧ t.h.marks = .start ∧ t.h.notes = ⟨fun _ _ => none, [], []⟩
  past : (s.g.past = fun _ => []) ∧ (t.h.past = fun _ => []) ∧ s.g.record = []
  core : let name := G.F.hash (AfterKeygen.title G.pick G.T)
    s.g.start = s.g.core ∧ s.g.core = AfterKeygen.machines G.F s.g.log.pub.2 G.T name (fun j => t.b.s.share (0, j)) ∧
    t.h.start = t.h.core ∧ t.h.core = AfterKeygen.machines G.F s.g.log.pub.2 G.T name 0
  vault : t.h.vault = s.v
  below : ∃ C, G.Under s.g.log C ∧
    t.m = Memory.dealt { Memory.start with book := fun c => { Book.start with marked := C c } } (G.F.hash (AfterKeygen.title G.pick G.T)) ∧
    t.b = ⟨Deal.Record.dealt { Deal.Record.start with fallen := C }, ⟨t.b.s.share, 0, 0, fun _ => none, fun _ => none, fun _ => []⟩,
      fun _ => none, .start, fun _ => none⟩
end World
/-- The simulation at fixed tables, from the change on. -/
def Simulated : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) s t p, Sized L → G.Begun s t →
  val (left G.F G.D.spot G.D.oracles) G.leftEnd p s ≤ val G.right G.rightEnd p t
/-- From fixed tables to the games. -/
def Lifted : Prop := Simulated → Mirrors
end Graupel.Reshare.Moves.Mirror
