import Graupel.Proof.CommitGuard
import Graupel.Proof.TwoWholeWideJoinDefs
import Graupel.Proof.UpJoinDefs
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed Stem handle hashOf position streamsOf)
export Graupel (Party)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole.Wide.Ground
export Graupel.Proof.Whole.Wide.Ground (Firm)
end Graupel.Proof.Two.Whole.Wide.Ground
noncomputable section
namespace Graupel.Proof.Two.Whole.Wide.Ground
open Classical Finset Function Graupel.Proof.Games Common Graupel.Proof.Two.Up
open Graupel.Proof.Hops.Core (muOf)
open Graupel.Proof.Sign (Top Caps)
open Graupel.Proof.Two.Sign (Engine)
variable {E : Engine} {S : Setup E} {C : Caps} (G : Ground C S) (s : Memory S) (w : World C S)

def Coined (r : ℕ) (j : Graupel.Party) (U : Task) (L : Listed Dig) : Prop := j ∈ U.hon G.R ∧
  ((G.R.at U.target).Takes U.set ∧ ∃ y, w.Has U j y) ∧ (U, L, j) ∈ w.shown ∧
  ∃ h c y, handle none r = some h ∧ L j = some c ∧ w.lots.stage h = .opened (G.coin U j) (c, y)
def Evaluates (U : Task) (L : Listed Dig) (tau : Dig) (v : Fin 8 → Option S.Block) : Prop :=
  (∀ k ∈ U.hon G.R, Firm w.lots (G.coin U k) ((L k).getD 0)) ∧ tau = G.tau w.lots U L ∧
  (∀ b, S.passes (S.eval G.T (streamsOf G.top tau U.nb b))) ∧
  ∀ k b, v k = some b → ∃ h : k.val < U.nb + 1, b = S.eval G.T (streamsOf G.top tau U.nb ⟨k, h⟩)
abbrev Evaluated (B : Fixed S) : Prop := G.Evaluates w B.task B.seals B.tau B.blocks
def Running (r : ℕ) : Run S → Prop
  | .none => True
  | .sealed j U c => j ∈ U.hon G.R ∧ ((G.R.at U.target).Takes U.set ∧ ∃ y, w.Has U j y) ∧
      ∃ h, handle none r = some h ∧ w.lots.stage h = .sealed (G.coin U j) c
  | .listed j U L => G.Coined w r j U L
  | .held j U L tau v => G.Coined w r j U L ∧ G.Evaluates w U L tau v
  | .fixed j B => G.Coined w r j B.task B.seals ∧ G.Evaluated w B
  | .ready j B x => (G.Coined w r j B.task B.seals ∧ G.Evaluated w B) ∧ ∀ i a c, s.tries r i = .fixed a c → (x i).2 j = some c
def Awaits (a : At S) (B : Fixed S) (c : Dig) : Prop := B.block a.i = some a.b ∧ ∃ h, a.handle = some h ∧
  w.lots.stage h = .sealed (.w (B.rid G.N) a.i a.party) c ∧ w.kept h = some (a, B, w.body h)
def Trying (r : ℕ) (i : Fin 56) : Try S → Prop
  | .fixed a c => a.run = r ∧ a.i = i ∧ ∃ B, s.Holds r a.party B ∧ G.Awaits w a B c
  | .marked a W m => a.run = r ∧ a.i = i ∧ s.Holds r a.party W.toFixed ∧ (∃ c, (W.reply i).2 a.party = some c ∧
      G.Awaits w a W.toFixed c) ∧ W.mu = muOf (hashOf G.top) G.T.pk m ∧ (a.party, W) ∈ s.log ∧ i ∈ W.tries
  | .opened a W => a.run = r ∧ a.i = i ∧ Shown w W a
  | .steered a W _ o => a.run = r ∧ a.i = i ∧ Shown w W a ∧ G.Steers w.lots W i (some o)
  | .told a W ρ o => a.run = r ∧ a.i = i ∧ Shown w W a ∧ G.Steers w.lots W i (some o) ∧ (w.sent (a.onL G.T W ρ o) a.party).isSome
  | _ => True
def Agreed (U : Task) (L : Listed Dig) : Prop := (U.hon G.R).Nonempty ∧ ∀ k ∈ U.hon G.R, (U, L, k) ∈ w.shown
def Alive : Prop := Up.Pad.Clear (pads G.R G.N) w.asked ∧ ¬ w.lots.clash ∧ (opened G.N s.log).ncard ≤ C.tries
def Source : Stem → Prop
  | .coin d k => ∃ r U, (s.run r).task = some U ∧ d = G.N.hash (.task U) ∧ k ∈ U.hon G.R
  | .w d i k => ∃ B : Fixed S, d = B.rid G.N ∧ .w B i ∈ w.asked ∧ k ∈ B.hon G.R
def Counted (τ : Sign.Name) : Prop :=
  τ ∈ opened G.N s.log ∧ ∃ B : Fixed S, τ.1 = B.sid G.N ∧ .w B τ.2 ∈ w.asked ∧ s.All G.R B τ.2 3
def Signed (mu : Bytes) : Prop := ∃ e ∈ s.log, e.2.mu = mu ∧ ∀ j ∈ e.2.task.hon G.R, (j, e.2) ∈ s.log
def Stored : Prop := w.e = G.e ∧ (∀ r name j, (w.disks.disk r name j).isSome ↔
    (r, name, j) ∈ w.written ∨ r = 0 ∧ name = 0 ∧ G.R.targets.Honest 0 j) ∧
  ∀ p ρ i x, w.disks.proc p = .listed ρ i x → w.writes p = some (ρ.task.target, i)
structure Sealed : Prop where
  apart : Commit.Apart w.lots
  honest : ∀ h st y, w.lots.stage h = .opened st y → G.Source s w st
  shown : ∀ U L k, (U, L, k) ∈ w.shown → ∃ h c y, L k = some c ∧ w.lots.stage h = .opened (G.coin U k) (c, y)
structure Ran : Prop where
  (runs : ∀ r, G.Running s w r (s.run r)) (tries : ∀ r i, G.Trying s w r i (s.tries r i))
  (fresh : ∀ r, s.next ≤ r → s.run r = .none) (cap : s.next ≤ C.blocks)
  room : w.made + ∑ r ∈ range C.blocks, (s.run r).size ≤ s.next
  errors : s.e = some G.e
  tasks : ∀ r r' U U', (s.run r).task = some U → (s.run r').task = some U' → G.N.hash (.task U) = G.N.hash (.task U') → U = U'
  logged : ∀ e ∈ s.log, s.Logged e
structure Based : Prop where
  made : w.made = w.t.blocks.length
  base : ∀ U L, G.Agreed w U L → ∀ b : Fin (U.nb + 1), w.t.blocks[w.base U L + b]? = some (streamsOf G.top (G.tau w.lots U L) U.nb b)
  apart : ∀ U L U' L' (b b' : ℕ), G.Agreed w U L → G.Agreed w U' L' → b ≤ U.nb → b' ≤ U'.nb →
    w.base U L + b = w.base U' L' + b' → U = U' ∧ L = L'
structure Padded : Prop where
  (memo : ∀ x k, w.sent x k = none → w.memo x k = none) (sent : ∀ x k r u, w.sent x k = some (r, u) → G.Sent s w x k r u)
  content : ∀ B i k W, w.content B i k = some W → (w.sent (.w B i) k).isSome ∧ W.toFixed = B ∧ (k, W) ∈ s.log ∧
    ∃ h c y, (W.reply i).2 k = some c ∧ w.lots.stage h = .opened (.w (B.rid G.N) i k) (c, y)
structure Boxed : Prop where
  staged : ∀ W i, (W.hon G.R).Nonempty → G.Full w W i → G.Staged s w W i (w.t.stage (W.rid G.N, i))
  begun : ∀ τ, w.t.stage τ ≠ .new → ∃ B : Fixed S, τ.1 = B.rid G.N ∧ .w B τ.2 ∈ w.asked ∧ s.All G.R B τ.2 3
  used : ∀ u ∈ w.t.used, ∃ (B : Fixed S) (i : Fin 56), G.Agreed w B.task B.seals ∧ i.val / 7 ≤ B.task.nb ∧
    u = (w.base B.task B.seals + i / 7, position i) ∧ s.All G.R B i 3
  count : w.t.used.length ≤ {τ | G.Counted s w τ}.ncard
  mus : ∀ mu ∈ w.t.mus, G.Signed s mu
structure Drawn : Prop where
  (once : w.read.Nodup) (read : ∀ c ∈ w.read, ∃ k B, s.Holds c.1 k B ∧ s.All G.R B c.2.1 c.2.2.rank)
structure Inv : Prop where
  (alive : G.Alive s w) (sealed : G.Sealed s w) (ran : G.Ran s w) (based : G.Based w) (padded : G.Padded s w)
  (boxed : G.Boxed s w) (drawn : G.Drawn s w) (stored : G.Stored w)
end Graupel.Proof.Two.Whole.Wide.Ground
