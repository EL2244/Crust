import Graupel.Proof.Top.MirRel
import Graupel.Turns.Whole.Proof.MirAsk
import Graupel.Turns.Whole.Proof.MirCells
open Common.Hop Graupel.Proof
/-! Graupel with tokens: the relation between a party's state and the game below. -/
noncomputable section
namespace Graupel.Turns.Whole
open Common
variable {E : Evaluator}

/-! ## States with no secret -/
def Run.bare : Run E → Run E
  | .coinCommitted t _ tid _ c => .coinCommitted t 0 tid 0 c
  | .coinOpened t _ tid o L => .coinOpened t 0 tid o L
  | .opened t rid view μ x kept => .opened t rid view μ x fun a => (kept a).map Kept.shown
  | .told t rid view live => .told t rid view fun a => (live a).map fun v => (v.1.shown, v.2)
  | .locked t rid view live => .locked t rid view fun a => (live a).map fun v => ((v.1.1.shown, v.1.2), 0)
  | x => x
/-- The state with no secret. The share of s1 gives way to the party's value in z. -/
def State.bare (s : State E) (z : Party → Vec 5 Fq) : State E :=
  ⟨{ s.secrets with share := 0 }, z s.secrets.id, fun r => (s.run r).bare, fun rid => (s.batch rid).map Batch.bare⟩
/-- The run is in the first steps of a batch. -/
def Run.Early : Run E → Prop | .coinCommitted .. | .coinOpened .. => True | _ => False
/-- The run signs with attempt a of the batch rid. -/
def Run.Holds : Run E → Digest → Attempt → Prop
  | .opened _ rid _ _ _ kept, rid', a => rid' = rid ∧ (kept a).isSome
  | .told _ rid _ live, rid', a => rid' = rid ∧ (live a).isSome
  | .locked _ rid _ live, rid', a => rid' = rid ∧ (live a).isSome
  | _, _, _ => False
/-- The blocks that an input starts. -/
def Input.size : Input → ℕ | .start t => t.extra + 1 | _ => 0
end Graupel.Turns.Whole
end
noncomputable section
namespace Graupel.Turns.Whole.Mirror
export Graupel.Mirror (FitReply)
open Classical Finset Function Common
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Two.Whole
open Graupel.Proof.Up (seals handle position hashOf val_yields val_call)
open Graupel.Proof.Whole (setAt setAt_ne setAt_same)
open Graupel.Proof.Sign (Yields)
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {Z : Sizes} {C : Finset Party}
variable {α β : Type}

/-! ## The tables, and the hosts of a party's code -/
abbrev Under (E : Evaluator) (Z : Sizes) (C : Finset Party) := Floor caps (setup E Z C)
/-- The tables of both games, and what the first step fixes. side holds the layer's own cells, and offset its shares of 0. -/
structure Ground (F : Primitives E) (Z : Sizes) (C : Finset Party) where
  (below : (z : Commit.Ora (seals caps engine)) → z.Ans) (spot : Place → Pads)
  (stream : Unit × (Keyed' ⊕ Offsets.Cell 128) → Point (setup E Z C)) (side : (c : Cell) → c.Ans)
  (keys : Up.Keys engine) (store : Wide.Tokens.Store (setup E Z C)) (pairs : Party × Party → Key)
  (offset : Party → Vec 5 Fq)
namespace Ground
variable (G : Ground F Z C)
abbrev low : Low caps (setup E Z C) := ⟨rosters E Z C, links F Z C, G.below, G.spot, G.stream, G.keys, G.store, 0, []⟩
/-- The answers of the random oracles. -/
def ora : (z : Oracle) → z.Ans
  | .inl (.H x) => G.low.top (.inl (.inl (.inl (.h x))))
  | .inl (.expandA ρ) => G.low.top (.inr (.a ρ))
  | .inl (.halvesSk s) => G.low.top (.inr (.main s))
  | .inl (.halvesOk s) => G.low.top (.inr (.sub s))
  | .inl (.coinCommit tid i o) => ((G.low.lot (.coin tid i) o).1, (G.low.lot (.coin tid i) o).2.1)
  | .inl (.coin tid L p) => G.low.top (.inl (.inr (.tau (coinPrefix tid L ++ p.flatMap List.ofFn))))
  | .inl (.blockId c b) => G.low.top (.inl (.inr (.name c b)))
  | .inl (.streams s) => G.low.top (.inl (.inr (.gen s)))
  | .inl (.wCommit rid a i o) => ((G.low.lot (.w rid a i) o).1, (G.low.lot (.w rid a i) o).2.2)
  | .inl (.lockMatrix rid a c tag) => G.low.top (.inl (.inl (.inr ⟨((rid, a), c), tag⟩)))
  | z => G.side (.inl z)
/-- The random functions of the ideal game. -/
def cell : (c : PairCall) → c.Ans
  | ((i, j), .inl (.pad i' j' m x)) => if i = i' ∧ j = j' ∧ m ≠ .response then readPad m (G.spot (((0, 0), padName m x), i, j))
      else G.side (.inr ((i, j), .inl (.pad i' j' m x)))
  | ((i, j), .inr (.pad i' j' g x)) => if i = i' ∧ j = j' then (G.spot (((0, 0), nameOf (.z g) x), i, j)).2.2.2 g
      else G.side (.inr ((i, j), .inr (.pad i' j' g x)))
  | c => G.side (.inr c)
/-- The value of the key with party j in the ideal game. -/
def key (p : Secrets) (j : Party) (x : PrfInput ⊕ Keyed) : PMF (Two PrfInput.Ans Keyed.Ans x) :=
  if j ∈ C then .pure (F.prf (p.keys j) x) else match x with
    | .inl (.coins i s u y) => PrfInput.dist (.coins i s u y)
    | .inr (.token _ _ T _) => unif (Token T)
    | x => .pure (G.cell ((min p.id j, max p.id j), x))
/-- The value of the key with party j above the layer. -/
def kept (p : Secrets) (j : Party) (x : PrfInput ⊕ Keyed) : Two PrfInput.Ans Keyed.Ans x :=
  if j ∈ C then F.prf (p.keys j) x else G.side (.inr ((min p.id j, max p.id j), x))
/-- An approval value, which is the same in both games. -/
def approval (p : Secrets) (j : Party) (x : Crew.Approval) : Key :=
  F.approve (G.kept p j (.inr (.approvalKey x.toDirection))) x
/-- The host of a party's code in the ideal game, which lists the inputs of the hash. -/
def left (p : Secrets) : (x : Call E ⊕ Extra) → Seen E → PMF (Two Call.Ans Extra.Ans x × Seen E)
  | .inl (.oracle z), l => .pure (G.ora (.inl z), l)
  | .inl (.hash x), l => .pure (F.hash (.inl x), .inl x :: l)
  | .inl (.prf j x), l => (G.key p j (.inl x)).map (·, l)
  | .inr (.mask q), l => .pure (G.ora (.inr q), l)
  | .inr (.hash x), l => .pure (F.hash (.inr x), .inr x :: l)
  | .inr (.prf j x), l => (G.key p j (.inr x)).map (·, l)
  | .inr (.approval j x), l => .pure (G.approval p j x, l)
/-- The answers to a party's own calls above the layer. -/
def ans (p : Secrets) : (x : Call E ⊕ Extra) → Two Call.Ans Extra.Ans x
  | .inl (.oracle z) => G.ora (.inl z)
  | .inl (.hash x) => F.hash (.inl x)
  | .inl (.prf j x) => G.kept p j (.inl x)
  | .inr (.mask q) => G.ora (.inr q)
  | .inr (.hash x) => F.hash (.inr x)
  | .inr (.prf j x) => G.kept p j (.inr x)
  | .inr (.approval j x) => G.approval p j x
/-- The host of a party's code above the layer. -/
def mixed (p : Secrets) : (y : (Call E ⊕ Extra) ⊕ Below (E := E) Z C) → G.low.beneath.σ →
    PMF (Two (Two Call.Ans Extra.Ans) Wide.Tokens.Call.Reply y × G.low.beneath.σ)
  | .inl x, s => .pure (G.ans p x, s)
  | .inr y, s => G.low.beneath.host y s
/-- The party's code a in the ideal game, and the code b above the layer, end in values and states that meet P, unless
two listed inputs of the hash collide. -/
def Sim (p : Secrets) (a : Code E α) (b : Mixed (E := E) Z C β) (l : Seen E) (w : Under E Z C)
    (P : α → Seen E → β → Under E Z C → Prop) : Prop := ∀ (X : α → Seen E → ℝ≥0∞) (Y : β → G.low.beneath.σ → ℝ≥0∞),
  (∀ x l', ¬ Apart F l' → X x l' = 0) → (∀ x l' y w', P x l' y w' → X x l' ≤ Y y (G.low.up w')) →
  Hop.val (G.left p) X a l ≤ Hop.val (G.mixed p) Y b (G.low.up w)

/-! ## A party's terms below -/
def table : Table := .above G.low.T
def name : Digest := F.hash (.inr (.key G.table.toPublished Z))
def secrets (i : Party) : Secrets :=
  ⟨i, Z.f + 1, Z.N, G.table, G.name, (G.store.2.disk 0 0 i).getD 0, fun j => G.pairs (min i j, max i j)⟩
def mu (m : Bytes) : Bytes := Hops.Core.muOf (hashOf G.low.top) G.low.T.pk m
def task (t : Task) : Wide.Tokens.Task := taskBelow Z G.name t
def attempt (i : Party) (t : Task) (n : ℕ) (a : Attempt) (b : E.Block) : Wide.Tokens.At (setup E Z C) :=
  ⟨n, i, a, b, toward F C (G.secrets i) t.signers⟩
def batch (t : Task) (L : ByParty Digest) (coin : Digest) : Wide.Tokens.Fixed (setup E Z C) :=
  G.low.bound (G.task t) L coin (G.low.blocks coin t.extra) 0 {a | t.Has a}
end Ground
variable (Z) in
/-- The tests on the crew of a batch. -/
def Takes (t : Task) : Prop := Z.f + 1 ≤ #t.signers ∧ (Z.approvers ∨ Z.T ≤ #t.signers) ∧ ∀ j ∈ t.signers, j.val < Z.N
def seat : Wide.Tokens.Run (setup E Z C) → Option Party
  | .none => none
  | .sealed j .. | .listed j .. | .held j .. | .fixed j _ | .ready j .. => some j

namespace Ground
variable (G : Ground F Z C) (l : Seen E) (w : Under E Z C) (i : Party) (t : Task) (n : ℕ)
/-- The input of a pad belongs to a batch of the usual form, and all that its name hashes is listed. -/
def Fit (x : Wide.Tokens.Input (setup E Z C)) : Prop :=
  (∃ t L coin, x.batch = G.batch t L coin) ∧ ∀ h ∈ x.hashed (links F Z C), hashed F Z C h ∈ l
def Batched (rid : Digest) (B : Wide.Tokens.Fixed (setup E Z C)) : Prop := (∃ L coin, B = G.batch t L coin) ∧
  rid = B.rid (links F Z C) ∧ .inl (.task G.name t) ∈ l ∧ hashed F Z C (B.sidIn (links F Z C)) ∈ l ∧ hashed F Z C (B.ridIn (links F Z C)) ∈ l
def Waved (rid : Digest) (W : Wide.Tokens.Content (setup E Z C)) : Prop := i ∈ t.signers ∧ G.Batched l t rid W.toFixed ∧
  FitReply t W.reply ∧ hashed F Z C (W.readyIn (links F Z C)) ∈ l ∧ hashed F Z C (W.requestIn (links F Z C)) ∈ l
def Started : Prop :=
  w.mem.toward n = toward F C (G.secrets i) t.signers ∧ i ∈ t.signers ∧ Takes Z t ∧ .inl (.task G.name t) ∈ l
def _root_.Graupel.Turns.Whole.Mirror.Unused : Prop := (∀ a, w.mem.tries n a = .new) ∧ (∀ a u, w.drawn (n, a, u) = none) ∧
  ∀ a : Attempt, t.Has a → ∀ h ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w.lots h = .new
variable (a : Attempt) (k : Kept E)
/-- The kept share of the nonce comes from the draw of B4. No other draw was read, but that of W2 if late holds. -/
def Dithered (late : Bool) : Prop :=
  (∃ d, w.drawn (n, a, .noise .nonce (5 * 256 + 6 * 256)) = some d ∧
    k.y = modq (G.low.dither (G.attempt i t n a k.block) (G.task t) d).1) ∧
  ∀ u, (∀ m, u ≠ .noise .nonce m) → (late → ∀ m, u ≠ .noise .value m) → w.drawn (n, a, u) = none
/-- After the lock: the token is the one drawn below, and the noise on z was not drawn. -/
def Tokened (tk : Token #t.signers) : Prop :=
  (∃ d, w.drawn (n, a, .noise .nonce (5 * 256 + 6 * 256)) = some d ∧
    k.y = modq (G.low.dither (G.attempt i t n a k.block) (G.task t) d).1) ∧
  w.drawn (n, a, .token #t.signers) = some tk ∧ w.drawn (n, a, .noise .response (5 * 256)) = none
def Waits (c : Digest) : Prop := w.mem.tries n a = .fixed (G.attempt i t n a k.block) c ∧ G.Dithered w i t n a k false ∧
  t.Has a ∧ ∃ h ∈ handle (C := caps) (E := engine) (some (position a)) (n + a / 7), w.lots h = .sealed k.opener
/-- The batch rid of party i and the run n below. -/
def TieBatch (rid : Digest) : Batch E → Prop
  | .committed t kept => G.Started l w i t n ∧ ∃ B, w.mem.run n = .fixed i B ∧ G.Batched l t rid B ∧ On t.Has kept ∧
      ∀ a, ∀ v ∈ kept a, G.Waits w i t n a v.1 v.2
  | .ready t view x kept => G.Started l w i t n ∧ ∃ B, w.mem.run n = .ready i B x ∧ G.Batched l t rid B ∧ FitReply t x ∧
      view = F.hash (.inl (.bodies rid x)) ∧ .inl (.bodies rid x) ∈ l ∧ ∀ a, ∀ k ∈ kept a, ∃ c, G.Waits w i t n a k c
  | .dropped => True
/-- Run r of party i, whose state is s, and the run or the attempts below. -/
def TieRun (s : State E) (g : Numbers) (r : ℕ) : Run E → Prop
  | .coinCommitted t _ tid o c => G.Started l w i t (g.run r) ∧ tid = F.hash (.inl (.task G.name t)) ∧
      w.mem.run (g.run r) = .sealed i (G.task t) c ∧ Unused w t (g.run r) ∧
      ∃ h ∈ handle (C := caps) (E := engine) none (g.run r), w.lots h = .sealed o
  | .coinOpened t _ tid _ L => G.Started l w i t (g.run r) ∧ tid = F.hash (.inl (.task G.name t)) ∧
      w.mem.run (g.run r) = .listed i (G.task t) L ∧ Unused w t (g.run r) ∧ On (· ∈ t.signers) L
  | .opened t rid view μ x kept => s.batch rid = some .dropped ∨ s.Alive rid ∧ ∃ W, G.Waved l i t rid W ∧ W.reply = x ∧
      W.mu = μ ∧ view = (links F Z C).hash (W.requestIn (links F Z C)) ∧ ∀ a, ∀ k ∈ kept a, t.Has a ∧
        w.mem.tries (g.batch rid) a = .opened (G.attempt i t (g.batch rid) a k.block) W ∧
        G.Dithered w i t (g.batch rid) a k false
  | .told t rid view live => s.batch rid = some .dropped ∨ s.Alive rid ∧ ∃ W o, G.Waved l i t rid W ∧
      view = (links F Z C).hash (W.seedsIn (links F Z C) o) ∧ hashed F Z C (W.seedsIn (links F Z C) o) ∈ l ∧
      ∀ a, ∀ v ∈ live a, w.mem.tries (g.batch rid) a = .told (G.attempt i t (g.batch rid) a v.1.block) W o v.2 ∧
        G.Dithered w i t (g.batch rid) a v.1 true
  | .locked t rid view live => s.batch rid = some .dropped ∨ s.Alive rid ∧ ∃ W o ls, G.Waved l i t rid W ∧
      view = (links F Z C).hash (W.toldIn (links F Z C) o ls) ∧ hashed F Z C (W.seedsIn (links F Z C) o) ∈ l ∧
      hashed F Z C (W.toldIn (links F Z C) o ls) ∈ l ∧ ∀ a, ∀ v ∈ live a,
        w.mem.tries (g.batch rid) a = .locked (G.attempt i t (g.batch rid) a v.1.1.block) W o v.1.2 ls ∧
        G.Tokened w i t (g.batch rid) a v.1.1 v.2
  | _ => True
/-- The honest party i has the state s in the ideal game, and the numbers g above the layer. -/
structure Member (s : State E) (g : Numbers) : Prop where
  secrets : s.secrets = G.secrets i
  share : Z.exact → s.s1 = away C i • modq G.keys.k.s.1 + G.offset i
  runs : ∀ r, G.TieRun l w i s g r (s.run r)
  batches : ∀ rid, ∀ b ∈ s.batch rid, G.TieBatch l w i (g.batch rid) rid b
  early : ∀ r r', (s.run r).Early → (s.run r').Early → g.run r = g.run r' → r = r'
  apart : ∀ r r' rid a, (s.run r).Holds rid a → (s.run r').Holds rid a → r = r'
/-- What holds of the state below as a whole. A run n of nb + 1 blocks owns the numbers n to n + nb. -/
structure Global : Prop where
  e : w.mem.e = some G.store.1.e
  cap : w.mem.next ≤ 2 ^ 64
  fresh : ∀ n, w.mem.next ≤ n → w.mem.run n = .none ∧ (∀ a, w.mem.tries n a = .new) ∧ ∀ a u, w.drawn (n, a, u) = none
  lots : ∀ h, w.mem.next ≤ h.2.val → w.lots h = .new
  spaced : ∀ n, ∀ U ∈ (w.mem.run n).task, n + U.nb < w.mem.next ∧ ∀ n', n < n' → (w.mem.run n').task.isSome → n + U.nb < n'
  tasks : ∀ n, ∀ U ∈ (w.mem.run n).task, ∃ t, U = G.task t ∧ .inl (.task G.name t) ∈ l
  inputs : ∀ x ∈ w.inputs, G.Fit l x
end Ground
variable (w w' : Under E Z C) (n : ℕ)
/-- The run n reads the same in both states. -/
structure Agree : Prop where
  (run : w'.mem.run n = w.mem.run n) (toward : w'.mem.toward n = w.mem.toward n) (tries : w'.mem.tries n = w.mem.tries n)
  (drawn : ∀ a u, w'.drawn (n, a, u) = w.drawn (n, a, u))
  lots : ∀ U ∈ (w.mem.run n).task, ∀ h, n ≤ h.2.val → h.2.val ≤ n + U.nb → w'.lots h = w.lots h
/-- The runs of parties other than i are unchanged. -/
def Frame (i : Party) : Prop := ∀ n, ∀ j ∈ seat (w.mem.run n), j ≠ i → Agree w w' n
namespace Ground
variable (G : Ground F Z C)
/-- A new entry in the list of signing runs below comes from step R1 of a signer or a helper. -/
def Logs (i : Party) (x : Input) (out : Output) (l : Seen E) : Prop := ∀ e ∈ w'.mem.log, e ∈ w.mem.log ∨ e.1 = i ∧
  ∃ t msg o k, x = .opening e.2.signers (e.2.rid (links F Z C)) e.2.tries msg ∧
    out = .openers ((links F Z C).hash (e.2.requestIn (links F Z C))) t.signers o k ∧ e.2.mu = G.mu msg ∧
    G.Batched l t (e.2.rid (links F Z C)) e.2.toFixed ∧ Takes Z t ∧ G.Waved l i t (e.2.rid (links F Z C)) e.2 ∧
    Z.Takes e.2.signers ∧ (Z.approvers ∨ e.2.signers ⊆ t.signers)
/-- What holds after a step of party i on the input x, from the state w below. -/
structure Post (i : Party) (x : Input) (w : Under E Z C) (y : Output × State E) (l' : Seen E)
    (y' : Output × State E × Numbers) (w' : Under E Z C) : Prop where
  (out : y'.1 = y.1) (bare : y'.2.1 = y.2.bare G.offset) (global : G.Global l' w') (member : G.Member l' w' i y.2 y'.2.2)
  (frame : Frame w w' i) (next : w'.mem.next ≤ w.mem.next + x.size) (logs : G.Logs w w' i x y.1 l')
/-- Each honest party of the committee has a share below. -/
def Sound : Prop := ∀ j : Party, j.val < Z.N → j ∉ C → (G.store.2.disk 0 0 j).isSome
/-- The step of run r on the input x keeps the relation. -/
def Keeps (s : State E) (r : ℕ) (x : Input) : Prop := ∀ i g l w, G.Sound → i ∉ C → G.Global l w → G.Member l w i s g →
  w.mem.next + x.size ≤ 2 ^ 64 → G.Sim (G.secrets i) (step Z s r x) (thin F (s.bare G.offset) g r x) l w (G.Post i x w)
end Ground
end Graupel.Turns.Whole.Mirror
