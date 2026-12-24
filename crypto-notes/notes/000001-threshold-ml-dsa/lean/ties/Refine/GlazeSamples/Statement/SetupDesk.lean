import Rust.GlazeSamplesRounds.Funs
import Refine.GlazeSamples.Statement.Shape
import Refine.GlazeSamples.Statement.Tie
/-! # The request and the coordinator of a set-up (section 5 of specs/glaze-lasting-samples.md, over section 5 of specs/glaze-lasting.md)

O stands for the hashes of the engine's channel, and E for the engine. The state of the coordinator and the parts to be summed are those of the lasting key. -/
noncomputable section
namespace Refine.GlazeSamples.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting_samples Classical
open Common (Bytes)
open Moulin (P)
open Glaze (Words64 cshake digest text two)
open GlazeLasting (Alike AreZ need packZ unpackZ)
open GlazeLasting.Setup (Ask Desk addAt partner)
open MoulinUnaided.Wire (Box Calls Chan ChannelIs Engine GatherIs Holding Seat ascii calls len packMod readMod)
open glaze_lasting (error.Abort)

/-! ## The text -/
def task (a : Ask) : List Bytes := [ascii "glaze/ss", le 1 2, le 1 0, a.key, le 1 a.N ++ a.indices.flatMap (le 2),
  digest cshake "glaze-samples/setup-task" [le 1 a.T, [2, 32, 39, 6, 5],
    [256, 132, 10239, 1, 20, 12, 24, 13, 18, 216, 28, 97, 14, 24, 117, 28].flatMap two ++ le 8 13254327155855343 ++ le 8 (47 * 10 ^ 9) ++
    [(1, 0), (1, 10), (6, 70400), (11, 305 * 10 ^ 6)].flatMap fun x => le 1 x.1 ++ le 8 x.2]]
def channel (a : Ask) (place : ℕ) (key : ℕ → Bytes) (party : Bool) : Chan := { a.channel place key party with task := some (task a) }
variable {ε ω : Type} (O : Calls) (E : Engine ε ω)
def opened (a : Ask) (round : ℕ) (ch : Chan) : Desk := { Desk.opened E a round ch with gather := some ⟨Shape.fields a E round, ch.parties, fun _ => none⟩ }
def start (a : Ask) : Desk × Bytes := (opened E a 0 (channel a 0 (fun _ => []) false), MoulinUnaided.Wire.encode (task a))
variable (d : Desk)
/-- After the first c bytes, a message y of i holds N - 1 parts to be summed and N - 1 parts on links, each by rising partner. These are the places at which
the first k parts begin, and the end of the last one, if each part on a link ends within y. -/
def cuts (i c : ℕ) (y : Bytes) (k : ℕ) : Option (List ℕ × ℕ) := let n := d.ask.N - 1
  (List.range k).foldlM (init := ([], c)) fun (s, x) k =>
    (if k < n then some (x + d.part i (partner i k)) else (Shape.span d.round i (partner i (k - n)) y x).map (·.2)).map (s ++ [x], ·)
/-- The message y of party i. -/
def take (i : ℕ) (y : Bytes) : Except error.Abort Desk := do
  let a := d.ask; let n := a.N - 1; let dealt := a.dealtBy i
  let some g := d.gather | throw .State
  need (i < a.N) .State
  let c := len (g.fields.flatMap (·.sent g.parties i))
  let some (s, last) := cuts d i c y (2 * n) | throw .Form
  need (y.length = last) .Form
  let x (k : ℕ) := (y.take (s ++ [last])[k + 1]!).drop s[k]!
  let residues (k : ℕ) := unpackZ (if x k = [] then 0 else dealt.length) (x k)
  need (∀ k < n, if d.round = 10 then MoulinUnaided.Wire.Fits [.mod P (a.handed (partner i k))] (x k) else (residues k).isSome) .Form
  need (d.round = 12 → (Packed.readSamples 148 8207 (y.take c)).isSome) .Form
  need (d.round = 20 → (Tie.opened (y.take 121)).isSome) .Form
  need (d.round = 22 → (unpackZ 1 ((y.drop (81 + 32 * n)).take 17)).isSome) .Form
  let g ← (g.take i (y.take c)).mapError .Engine
  let each {α : Type} [Inhabited α] (s : List α) (f : ℕ → α → α) := (List.range n).foldl (fun s k => s.set (partner i k) (f k s[partner i k]!)) s
  pure { d with
    gather := some g
    small := if d.round = 10 then each d.small fun k v => List.zipWith (· + ·) v (readMod P (x k)) else d.small
    large := if d.round = 10 then d.large else each d.large fun k v => addAt v dealt ((residues k).getD [])
    links := each d.links fun k v => v.set i (x (n + k)) }
/-- The replies by party, and after the last round the name of the store. Round 11 and rounds 13 to 18 leave the digest as it is. -/
def close : Except error.Abort ((List Bytes × Option Bytes) × Desk) := do
  let some g := d.gather | throw .State
  need (g.owing = []) .State
  let handed := E.handOut d.ask.N g.products
  let replies := (List.range d.ask.N).map fun h => g.reply handed O h ++ packMod d.small[h]! ++ packZ d.large[h]! ++ d.links[h]!.flatten
  let ch := if d.round < 11 ∨ d.round = 12 ∨ 19 ≤ d.round then d.ch.absorb O (g.landed handed) else d.ch
  pure (if d.round = 23 then ((replies, some ch.dg), { d with ch, gather := none }) else ((replies, none), opened E d.ask (d.round + 1) ch))

/-! ## The calls -/
def RequestIs (q : setup.Request) (a : Ask) : Prop := ShapeIs q.shape a ∧ bytes q.key.val = a.key
variable [Ext] {E : Type}
/-- The lists by receiver have the lengths of the round, and the open round has its fields. -/
structure DeskIs (En : Engine ε ω) (L : moulin_mpc.layout.Layout) (c : setup.coordinator.Coordinator E) (d : Desk) : Prop where
  (shape : ShapeIs c.shape d.ask) (round : c.round.val = d.round ∧ d.round ≤ 23) (layout : c.prep.layout = L)
  channel : ChannelIs c.channel d.ch ∧ ¬ d.ch.party ∧ d.ch.parties = ⟨false, d.ask.indices, 0⟩ ∧ (d.ch.task ≠ none → d.round = 0)
  gather : Option.Rel (fun G g => GatherIs G g ∧ g.parties = d.ch.parties ∧ g.fields = Shape.fields d.ask En d.round) c.gather d.gather
  small : List.Forall₂ (Holding ·.val ·) c.small.val d.small ∧ d.small.length = d.ask.N ∧
    ∀ h < d.ask.N, d.small[h]!.length = if d.round = 10 then d.ask.handed h else 0
  large : List.Forall₂ (AreZ ·.val ·) c.large.val d.large ∧ d.large.length = d.ask.N ∧
    ∀ h < d.ask.N, d.large[h]!.length = if d.round = 11 then d.ask.sums else 0
  links : List.Forall₂ (owned ·.val = ·) c.links.val d.links ∧ d.links.length = d.ask.N ∧
    ∀ h < d.ask.N, d.links[h]!.length = d.ask.N ∧ ∀ y ∈ d.links[h]!, y.length < 2 ^ 20

/-- **A request** in the form on samples is refused just outside the ranges of T and N. -/
def Requests : Prop := ∀ key T N, let a : Ask := ⟨bytes key.val, T.val, N.val⟩
  setup.Request.new key T N params.Form.SAMPLES ⦃ r => Alike (fun q _ => RequestIs q a) r (need a.Fits .Task) ⦄
/-- **The coordinator** starts, takes each message and closes each round as the text does, on any place and any bytes, for an engine that meets Box.
A refusal changes nothing. -/
def Desks : Prop := Words64 → ∀ (E ε ω : Type) (I : moulin_mpc.engine.Engine E) (En : Engine ε ω) σ q a L (_ : Box I L En σ),
  RequestIs q a → q.shape.layout = .ok L → σ.signers = a.indices →
  setup.coordinator.Coordinator.new I q ⦃ r => DeskIs En L r.1 (start En a).1 ∧ text r.2 = (start En a).2 ⦄ ∧
  ∀ c d, DeskIs En L c d → d.ask = a →
    (∀ i (y : Slice U8), c.take I i y ⦃ r => match take d i.val (bytes y.val) with
      | .ok d' => r.1 = .Ok () ∧ DeskIs En L r.2 d' | .error e => r.1 = .Err e ∧ r.2 = c ⦄) ∧
    c.close I ⦃ r => match close calls En d with
      | .ok (x, d') => (∃ y, r.1 = .Ok y ∧ owned y.1.val = x.1 ∧ y.2.map (bytes ·.val) = x.2) ∧ DeskIs En L r.2 d'
      | .error e => r.1 = .Err e ∧ r.2 = c ⦄
/-- The coordinator rests on the laws of residues and bytes. -/
def Desk.Claim : Prop := ∀ [Ext], Requests ∧ ∀ [GlazeLasting.Arith.Laws] [Wide.Laws] [Packed.Laws] [Tie.Tests], Desks

end Refine.GlazeSamples.Setup
