import Graupel.Proof.Top.MirRel
open Common.Hop Graupel.Proof
/-! # Graupel across resharing: the relation between a signer's state and the game below

The relation of the claim on signing, for many committees. A base holds the tables, the records of all sharings and the
place of each sharing below. A ground adds what belongs to one member: the handle of its sharing and its keys. -/
noncomputable section
namespace Graupel.Reshare.Mirror
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (Pads seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open Graupel.Mirror hiding Ground seat Frame Takes Low Floor
export Graupel.Mirror (Low Floor)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party}
variable {α β : Type}

/-! ## The tables, and the records of all sharings -/
/-- site gives the committee, the record of the pads and the number of the records of the sharing with a handle. -/
structure Base (F : Primitives E) (T N : ℕ) (C : Finset Party) where
  (R : Two.Up.Held.Rosters (setup E T N C)) (H : ℕ)
  (below : (z : Commit.Ora (seals caps engine)) → z.Ans) (spot : Place → Pads)
  (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point (setup E T N C)) (gate : Digest → Party → Key → Attempt → Opener)
  (keys : Up.Keys engine) (store : Wide.Store (setup E T N C)) (reads : List (Unit × Keyed' × Offsets.Cell 128))
  (site : Digest → ℕ × Digest × ℕ)
namespace Base
variable (G : Base F T N C)
abbrev low : Low caps (setup E T N C) := ⟨G.R, links F T N C, G.below, G.spot, G.stream, G.keys, G.store, G.H, G.reads⟩
/-- The answers of the random oracles. -/
def ora : (z : Oracle) → z.Ans
  | .H x => G.low.top (.inl (.inl (.inl (.h x))))
  | .expandA ρ => G.low.top (.inr (.a ρ))
  | .halvesSk s => G.low.top (.inr (.main s))
  | .halvesOk s => G.low.top (.inr (.sub s))
  | .coinCommit tid i o => ((G.low.lot (.coin tid i) o).1, (G.low.lot (.coin tid i) o).2.1)
  | .coin tid L p => G.low.top (.inl (.inr (.tau (coinPrefix tid L ++ p.flatMap List.ofFn))))
  | .blockId c b => G.low.top (.inl (.inr (.name c b)))
  | .streams s => G.low.top (.inl (.inr (.gen s)))
  | .wCommit rid a i o => ((G.low.lot (.w rid a i) o).1, (G.low.lot (.w rid a i) o).2.2)
  | .gate v i κ a => G.gate v i κ a
  | .lockMatrix rid a c tag => G.low.top (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | .zMask rid a i uk => G.low.top (.inl (.inl (.inl (.hide (rid, a) i uk))))
def table : Table := .above G.low.T
def mu (m : Bytes) : Bytes := Hops.Core.muOf (hashOf G.low.top) G.low.T.pk m
/-- A task below, moved to the place of the sharing with the handle h. -/
def routed (h : Digest) (U : Wide.Task) : Wide.Task :=
  ⟨{ U.text with record := (G.site h).2.1 }, U.nb, (G.site h).1, (G.site h).2.2⟩
def taskOf (h : Digest) (t : Task) : Wide.Task := G.routed h (t.below h)
def batchOf (h : Digest) (t : Task) (L : ByParty Digest) (coin : Digest) : Wide.Fixed (setup E T N C) :=
  G.low.bound (G.taskOf h t) L coin (G.low.blocks coin t.extra) 0 {a | t.Has a}
variable (l : Seen E) (w : Under E T N C)
/-- The input of a pad belongs to a batch of the usual form, and all that its name hashes is listed. -/
def Fit (x : Wide.Input (setup E T N C)) : Prop :=
  (∃ h t L coin, x.batch = G.batchOf h t L coin) ∧ ∀ h ∈ x.hashed (links F T N C), lift F h ∈ l
/-- What holds of the state below as a whole. A run n of nb + 1 blocks owns the numbers n to n + nb. -/
structure Global : Prop where
  e : w.mem.e = some G.store.1.e
  cap : w.mem.next ≤ 2 ^ 64
  fresh : ∀ n, w.mem.next ≤ n → w.mem.run n = .none ∧ (∀ a, w.mem.tries n a = .new) ∧ ∀ a u, w.drawn (n, a, u) = none
  lots : ∀ h, w.mem.next ≤ h.2.val → w.lots h = .new
  spaced : ∀ n, ∀ U ∈ (w.mem.run n).task, n + U.nb < w.mem.next ∧ ∀ n', n < n' → (w.mem.run n').task.isSome → n + U.nb < n'
  tasks : ∀ n, ∀ U ∈ (w.mem.run n).task, ∃ h t, U = G.taskOf h t ∧ .task h t ∈ l
  inputs : ∀ x ∈ w.inputs, G.Fit l x
/-- The base with new records, new reads of streams and new places. -/
abbrev grow (store : Wide.Store (setup E T N C)) (reads : List (Unit × Keyed' × Offsets.Cell 128))
    (site : Digest → ℕ × Digest × ℕ) : Base F T N C := { G with store := store, reads := reads, site := site }
end Base

/-! ## One member -/
/-- held gives the member's keys that are values, and aside the cells of the layer for its hidden keys. -/
structure Ground (F : Primitives E) (T N : ℕ) (C : Finset Party) extends Base F T N C where
  (name : Digest) (held : Party → Option Key) (aside : Party → (x : PrfInput) → x.Ans)
/-- The committee and the party of a run below. -/
def seat : Wide.Run (setup E T N C) → Option (ℕ × Party)
  | .none => none
  | .sealed j U _ | .listed j U _ | .held j U .. => some (U.target, j)
  | .fixed j B | .ready j B _ => some (B.task.target, j)
/-- The runs of all other members are unchanged. -/
def Frame (w w' : Under E T N C) (i : ℕ × Party) : Prop := ∀ n, ∀ j ∈ seat (w.mem.run n), j ≠ i → Agree w w' n
namespace Ground
variable (G : Ground F T N C)
def target : ℕ := (G.site G.name).1
def record : Digest := (G.site G.name).2.1
def number : ℕ := (G.site G.name).2.2
def bad : Finset Party := G.R.bad G.target
/-- The random functions of the ideal game, under the hidden key of the parties i and j. -/
def cell (i j : Party) : (x : PrfInput) → x.Ans
  | .pad i' j' m x => if min i j = i' ∧ max i j = j' then m.read (G.spot (((G.target, G.record), padName m x), i', j'))
      else G.aside j (.pad i' j' m x)
  | x => G.aside j x
/-- The value of the key with party j in the ideal game. -/
def key (p : Secrets) (j : Party) (x : PrfInput) : PMF x.Ans := match G.held j with
  | some k => .pure (F.prf k x)
  | none => match x with
    | .coins i s u y => PrfInput.dist (.coins i s u y)
    | x => .pure (G.cell p.id j x)
/-- The host of a party's code in the ideal game, which lists the inputs of the hash. -/
def left (p : Secrets) : (x : Call E) → Seen E → PMF (x.Ans × Seen E)
  | .oracle z, l => .pure (G.ora z, l)
  | .hash x, l => .pure (F.hash x, x :: l)
  | .prf j x, l => (G.key p j x).map (·, l)
/-- The answers to a party's own calls above the layer. -/
def ans (_p : Secrets) : (x : Call E) → x.Ans
  | .oracle z => G.ora z
  | .hash x => F.hash x
  | .prf j x => (G.held j).elim (G.aside j x) (F.prf · x)
/-- The pads toward corrupt signers. -/
def towardOf (p : Secrets) (S : Finset Party) : Up.PadName → Pads :=
  Graupel.toward F G.bad { p with keys := fun j => (G.held j).getD 0 } S
/-- The host of a party's code above the layer. A batch starts at the place of the member's sharing. -/
def mixed (p : Secrets) : (y : Call E ⊕ Below (E := E) T N C) → G.low.beneath.σ →
    PMF (Two Call.Ans Wide.Call.Reply y × G.low.beneath.σ)
  | .inl x, s => .pure (G.ans p x, s)
  | .inr (.b1 j U _), s => G.low.beneath.host (.b1 j (G.routed G.name U) (G.towardOf p U.set)) s
  | .inr y, s => G.low.beneath.host y s
/-- The party's code a in the ideal game, and the code b above the layer, end in values and states that meet P, unless
two listed inputs of the hash collide. -/
def Sim (p : Secrets) (a : Code E α) (b : Mixed (E := E) T N C β) (l : Seen E) (w : Under E T N C)
    (P : α → Seen E → β → Under E T N C → Prop) : Prop := ∀ (X : α → Seen E → ℝ≥0∞) (Y : β → G.low.beneath.σ → ℝ≥0∞),
  (∀ x l', ¬ Apart F l' → X x l' = 0) → (∀ x l' y w', P x l' y w' → X x l' ≤ Y y (G.low.up w')) →
  Hop.val (G.left p) X a l ≤ Hop.val (G.mixed p) Y b (G.low.up w)

/-! ## A party's terms below -/
def secrets (i : Party) : Secrets :=
  ⟨i, G.R.t G.target, G.R.n G.target, G.table, G.name, (G.store.2.disk G.target G.number i).getD 0, 0⟩
def toward (i : Party) (S : Finset Party) : Up.PadName → Pads := G.towardOf (G.secrets i) S
def task (t : Task) : Wide.Task := G.taskOf G.name t
def attempt (i : Party) (t : Task) (n : ℕ) (a : Attempt) (b : E.Block) : Wide.At (setup E T N C) :=
  ⟨n, i, a, b, G.toward i t.signers⟩
def batch (t : Task) (L : ByParty Digest) (coin : Digest) : Wide.Fixed (setup E T N C) := G.batchOf G.name t L coin
def Takes (t : Task) : Prop := G.R.t G.target ≤ #t.signers ∧ ∀ j ∈ t.signers, j.val < G.R.n G.target
section
variable (l : Seen E) (w : Under E T N C) (i : Party) (t : Task) (n : ℕ)
def Batched (rid : Digest) (B : Wide.Fixed (setup E T N C)) : Prop := (∃ L coin, B = G.batch t L coin) ∧
  rid = B.rid (links F T N C) ∧ .task G.name t ∈ l ∧ lift F (B.sidIn (links F T N C)) ∈ l ∧ lift F (B.ridIn (links F T N C)) ∈ l
def Waved (rid : Digest) (W : Wide.Content (setup E T N C)) : Prop := (i ∈ t.signers ∧ G.Takes t) ∧ G.Batched l t rid W.toFixed ∧
  FitReply t W.reply ∧ lift F (W.readyIn (links F T N C)) ∈ l ∧ lift F (W.requestIn (links F T N C)) ∈ l
def Started : Prop :=
  w.mem.toward n = G.toward i t.signers ∧ i ∈ t.signers ∧ G.Takes t ∧ .task G.name t ∈ l
variable (a : Attempt) (k : Kept E)
/-- The kept share of the nonce comes from the draw of B4. No other draw was read, but that of W2 if late holds. -/
def Dithered (late : Bool) : Prop :=
  (∃ d, w.drawn (n, a, .noise .nonce (5 * 256 + 6 * 256)) = some d ∧
    k.y = modq (G.low.dither (G.attempt i t n a k.block) (G.task t) d).1) ∧
  ∀ u, (∀ m, u ≠ .noise .nonce m) → (late → ∀ m, u ≠ .noise .value m) → w.drawn (n, a, u) = none
def Waits (c : Digest) : Prop := w.mem.tries n a = .fixed (G.attempt i t n a k.block) c ∧ G.Dithered w i t n a k false ∧
  t.Has a ∧ ∃ h ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w.lots h = .sealed k.opener
/-- The batch rid of party i and the run n below. -/
def TieBatch (rid : Digest) : Batch E → Prop
  | .committed t kept => G.Started l w i t n ∧ ∃ B, w.mem.run n = .fixed i B ∧ G.Batched l t rid B ∧ On t.Has kept ∧
      ∀ a, ∀ v ∈ kept a, G.Waits w i t n a v.1 v.2
  | .ready t view x kept => G.Started l w i t n ∧ ∃ B, w.mem.run n = .ready i B x ∧ G.Batched l t rid B ∧ FitReply t x ∧
      view = F.hash (.bodies rid x) ∧ .bodies rid x ∈ l ∧ ∀ a, ∀ k ∈ kept a, ∃ c, G.Waits w i t n a k c
  | .dropped => True
/-- Run r of party i, whose state is s, and the run or the attempts below. -/
def TieRun (s : State E) (g : Numbers) (r : ℕ) : Run E → Prop
  | .coinCommitted t _ tid o c => G.Started l w i t (g.run r) ∧ tid = F.hash (.task G.name t) ∧
      w.mem.run (g.run r) = .sealed i (G.task t) c ∧ Unused w t (g.run r) ∧
      ∃ h ∈ handle (C := caps) (E := engine) none (g.run r), w.lots h = .sealed o
  | .coinOpened t _ tid _ L => G.Started l w i t (g.run r) ∧ tid = F.hash (.task G.name t) ∧
      w.mem.run (g.run r) = .listed i (G.task t) L ∧ Unused w t (g.run r) ∧ On (· ∈ t.signers) L
  | .opened t rid view μ x kept => s.batch rid = some .dropped ∨ s.Alive rid ∧ ∃ W, G.Waved l i t rid W ∧ W.reply = x ∧
      W.mu = μ ∧ view = (links F T N C).hash (W.requestIn (links F T N C)) ∧ ∀ a, ∀ k ∈ kept a, t.Has a ∧
        w.mem.tries (g.batch rid) a = .opened (G.attempt i t (g.batch rid) a k.block) W ∧
        G.Dithered w i t (g.batch rid) a k false
  | .told t rid view live => s.batch rid = some .dropped ∨ s.Alive rid ∧ ∃ W o, G.Waved l i t rid W ∧
      view = (links F T N C).hash (W.seedsIn (links F T N C) o) ∧ lift F (W.seedsIn (links F T N C) o) ∈ l ∧
      ∀ a, ∀ v ∈ live a, w.mem.tries (g.batch rid) a = .told (G.attempt i t (g.batch rid) a v.1.block) W o v.2 ∧
        G.Dithered w i t (g.batch rid) a v.1 true
  | _ => True
/-- The honest party i has the state s in the ideal game, and the numbers g above the layer. -/
structure Member (s : State E) (g : Numbers) : Prop where
  secrets : s.secrets = G.secrets i
  runs : ∀ r, G.TieRun l w i s g r (s.run r)
  batches : ∀ rid, ∀ b ∈ s.batch rid, G.TieBatch l w i (g.batch rid) rid b
  early : ∀ r r', (s.run r).Early → (s.run r').Early → g.run r = g.run r' → r = r'
  apart : ∀ r r' rid a, (s.run r).Holds rid a → (s.run r').Holds rid a → r = r'
end
variable (w w' : Under E T N C)
/-- A new entry in the list of signing runs below comes from step W1. -/
def Logs (i : Party) (x : Input) (out : Output) (l : Seen E) : Prop := ∀ e ∈ w'.mem.log, e ∈ w.mem.log ∨ e.1 = i ∧
  ∃ t msg o k, x = .sign t.signers (e.2.rid (links F T N C)) e.2.tries msg ∧
    out = .openers ((links F T N C).hash (e.2.requestIn (links F T N C))) o k ∧ e.2.mu = G.mu msg ∧
    G.Batched l t (e.2.rid (links F T N C)) e.2.toFixed ∧ G.Takes t
/-- What holds after a step of party i on the input x, from the state w below. -/
structure Post (i : Party) (x : Input) (w : Under E T N C) (y : Output × State E) (l' : Seen E)
    (y' : Output × State E × Numbers) (w' : Under E T N C) : Prop where
  (out : y'.1 = y.1) (bare : y'.2.1 = y.2.bare) (global : G.Global l' w') (member : G.Member l' w' i y.2 y'.2.2)
  (frame : Frame w w' (G.target, i)) (next : w'.mem.next ≤ w.mem.next + x.size) (logs : G.Logs w w' i x y.1 l')
/-- The member's record stands below. -/
def Sound (i : Party) : Prop := (G.store.2.disk G.target G.number i).isSome
/-- The member is honest, and its keys are hidden but for those with corrupt parties. -/
structure Hides (i : Party) : Prop where
  (good : i ∉ G.bad) (own : G.held i = none) (peers : ∀ j : Party, j.val < G.R.n G.target → (G.held j = none ↔ j ∉ G.bad))
/-- The step of run r on the input x keeps the relation. -/
def Keeps (s : State E) (r : ℕ) (x : Input) : Prop := ∀ i g l w, G.Sound i → G.Hides i → G.Global l w → G.Member l w i s g →
  w.mem.next + x.size ≤ 2 ^ 64 → G.Sim (G.secrets i) (step s r x) (thin F s.bare g r x) l w (G.Post i x w)
/-- The member over a grown base. -/
abbrev grow (store : Wide.Store (setup E T N C)) (reads : List (Unit × Keyed' × Offsets.Cell 128))
    (site : Digest → ℕ × Digest × ℕ) : Ground F T N C := { G with toBase := G.toBase.grow store reads site }
end Ground
end Graupel.Reshare.Mirror
