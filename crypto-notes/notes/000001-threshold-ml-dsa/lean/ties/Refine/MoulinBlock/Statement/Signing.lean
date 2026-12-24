import Refine.MoulinBlock.Statement.Online
import Refine.MoulinUnaided.Statement.Signing
import Block.Statement.Scheme
/-! # A signing request on bytes, on the attempts of a block

A request is that of Refine.MoulinUnaided.Statement.Signing, with its start, its fields and its digests. Rounds 2 and 3 read the
row of the block's parameter set. Plays says that these are the values that a party of the scheme with blocks posts. -/
noncomputable section
namespace Refine.MoulinBlock
open Common _root_.Moulin Classical Refine.MoulinUnaided.Wire
open _root_.Block (Machine Loaded Place Run)
variable (O : Calls) (H : Bytes → Out)

/-- The shares of rounds 2 and 3. -/
def shareV (f : Fixed) (msg : Bytes) (t : Item) (W' : Fin 768 → Fp) : Option (Moulin.Pick × Fp) :=
  value H (t.a.openV f.first call (rowOf f.k) f.d f.pk.A (f.mu H msg) W')
def shareCheck (f : Fixed) (c : Chosen) (v' : Fp) : F := c.t.a.openCheck (rowOf f.k) f.d c.p.c c.t.dw c.W' v'
/-- The steps after a reply, which read the block b. -/
def signing (b : Batch) : Session Request Unit (List Sig) where
  step ch r l := do
    check .OutOfTurn (b.ch.sid = ch.sid ∧ b.ch.place = ch.place ∧ b.ch.party = ch.party)
    let sums := l.values P 0; let f := b.fixed
    match r.flight with
    | .w ts =>
      let got := ts.zipIdx.map fun (t, k) => (shareV H f r.msg t (chunk 768 sums k)).map fun (p, v) =>
        (Chosen.mk t (chunk 768 sums k) p, v)
      let picks := got.map fun | some (c, _) => le 2 c.p.offset ++ c.p.ct | none => []
      let ch := { ch with dg := O.digest "pick" (ch.dg :: picks) }
      let kept := got.reduceOption
      if kept = [] then pure (.done, ch, { r with flight := .over [] })
      else pure (.round (padded O ch 2 (kept.map (·.2))), ch, { r with flight := .v (kept.map (·.1)) })
    | .v cs =>
      let shares := cs.zipIdx.flatMap fun (c, k) => List.ofFn (coords (shareCheck f c (sums.getD k 0)))
      pure (.round (padded O ch 3 shares), ch, { r with flight := .check cs })
    | .check cs =>
      if ch.party then
        let shares := cs.zipIdx.flatMap fun (c, k) => List.ofFn (f.shareZ c (coords.symm (chunk 3 sums k)))
        pure (.last (padded O ch 4 shares), ch, { r with flight := .over [] })
      else pure (.last ⟨[.values (1280 * cs.length)], [[]]⟩, ch, { r with flight := .z cs })
    | .z cs =>
      let sigs := cs.zipIdx.filterMap fun (c, k) => f.signature H r.msg c (chunk 1280 sums k)
      pure (.done, ch, { r with flight := .over sigs })
    | .over _ => .error .OutOfTurn
  handOut _ _ _ := []
  atParty _ := pure ()
  atCoordinator r := match r.flight with | .over l => pure l | _ => pure []

variable [set : Grade]
/-- Runs a step of the scheme's party on the oracles g, where ok answers each release and each pass. It gives the result
and the acts on the board. -/
def play {α : Type} (g : (z : IdealSigner.Oracle) → z.Answer) (ok : Prop) :
    Block.Party α → Option (α × List (Channels.Act Block.rounds Block.Val F))
  | .ret a => some (a, [])
  | .ask (.inl (.inl z)) k => play g ok (k (g z))
  | .ask (.inr x) k => (play g ok (k (match x with
      | .release _ | .passes _ => ok | .send .. | .commit .. | .follow _ => ()))).map fun r => (r.1, x :: r.2)
  | _ => none
/-- The shares of a request are the values that the scheme's party sends for each attempt, and an attempt goes on just
when the scheme's run does. -/
def Plays : Prop := ∀ g ok i n (m : Machine) sid (b : Loaded) a ypub msg, m.loaded sid = some b →
  let H := fun y => g (.hash y); let A := g (.expandA b.hold.key.1); let first := b.task.first i
  let f : Fixed := ⟨true, first, set.size, ⟨b.hold.key.1, A, b.hold.key.2⟩, b.D.1,
    b.task.weight Fq i • m.sq b.old + (m.got sid false).pads.2⟩
  let t : Item := ⟨b.dw a, ypub, (m.got sid false).attempt first A a⟩
  let run c L := play g ok (m.online i n sid a msg c L)
  let send L (y : Block.Val) : Channels.Act Block.rounds Block.Val F :=
    .send (Place.at ⟨sid, b.task, (a, msg), L ++ [.loaded b.D b.dw]⟩) y
  let next c L := ((none, []), m.set n (Run.online sid a msg c L))
  (∀ c, run c [] = some (((none, [.release []]), (next none []).2), [.follow b.run, send [] (Block.Field.W.of (f.shareW t))])) ∧
  (∀ c W', run c [.W W'] = some (match shareV H f msg t W' with
    | some (p, v) => (next p [.W W'], [send [.W W'] (Block.Field.v.of v)])
    | none => (((none, []), m.set n none), []))) ∧
  (∀ p W' v', run (some p) [.v v', .W W'] =
    some (next p [.v v', .W W'], [send [.v v', .W W'] (Block.Field.masked.of (shareCheck f ⟨t, W', p⟩ v'))])) ∧
  ∀ p W' v' σ', run (some p) [.sum σ', .v v', .W W'] = some (((none, []), m.set n none),
    [send [.sum σ', .v v', .W W'] (Block.Field.z.of (f.shareZ ⟨t, W', p⟩ σ'))])
end Refine.MoulinBlock
