import Refine.GlazeLevers.Statement.Hub
import Refine.GlazeLevers.Statement.Late
import Refine.GlazeSamples.Statement.Joins
/-! # A signer reads what the coordinator writes

These claims are on the two texts. They say that the bytes beside Upload and beside the chain and each request from Prove on pass the tests on lengths and frames and carry
the parts of the replies. They do not say that a signer's replies have the lengths asked here, or that the other tests pass. -/
noncomputable section
namespace Refine.GlazeLevers.Desk
open Rust Classical
open Common (Bytes)
open GlazeJoined (Setting head verified)
open GlazeJoined.Pool (framed)
open GlazeSamples (Block frame)
open GlazeSamples.Desk (Sent)
open MoulinUnaided.Wire (Fits calls len packMod readMod)
open Glaze (F)

/-- Upload takes a message of fields, samples and one framed message for each other member, adds the samples, and keeps message k for the other member number k. -/
def Takes : Prop := ∀ (a : Pool.Ask) (h : Hub) g s j u x (ms : List Bytes), let n := a.set.length
  h.gather = some g → h.sums = some s → j < n → j ∈ g.owing → Fits (g.fields.flatMap (·.sent g.parties j)) u → x.length = a.plan.sentSamples →
  (s.take x).isSome → ms.length = n - 1 → (∀ m ∈ ms, m.length < 2 ^ 16) → (h.frames.length = n ∧ ∀ y ∈ h.frames, y.length = n) →
  let k := h.take a j (u ++ x ++ ms.flatMap frame)
  k.1 = .ok () ∧ k.2.sums = s.take x ∧ ∀ r < n, ∀ i < n, (k.2.frames[r]!)[i]! = if i = j ∧ r ≠ j then ms[if r < j then r else r - 1]! else (h.frames[r]!)[i]!
/-- In the chain a message holds the bits and then the values, and the coordinator adds both. -/
def Adds : Prop := ∀ (a : Pool.Ask) (h : Hub) g j (bits : Bytes) (v : List F) c, h.gather = some g → h.sums = none → a.stage h.round = .chain → j < a.set.length →
  j ∈ g.owing → g.fields = [] → v.length = h.values.length → bits.length = (if h.carries.isSome then a.plan.sentBits a.set.length else 0) →
  h.carries.mapM (·.take bits) = some c → ∃ g', g.take j [] = .ok g' ∧
    h.take a j (bits ++ packMod v) = (.ok (), { h with carries := c, gather := some g', values := List.zipWith (· + ·) h.values v })
variable [glaze_lasting_levers.Ext]
/-- The round closes and its replies ys leave with the word, for a member ρ at the same round and chain. -/
def Leaves (a : Pool.Ask) (h : Hub) (word : Bool) (ys : List Bytes) (ρ : Pool.Run) : Prop := (∃ p, HubIs p a h) ∧ (h.close calls a).1 = .ok () ∧
  ((h.close calls a).2.replies a word).1 = .ok ys ∧ ρ.ask = a ∧ ρ.round = h.round ∧ ρ.chain = h.chain ∧ ρ.ch.parties = h.ch.parties ∧ ρ.place < ρ.size
/-- A member cuts the reply to Upload into the reply on the channel, the sums, its quotients and the messages kept for it, under 2^16 bytes each. The sums enter both digests. -/
def Uploads : Prop := ∀ a h word ys ρ s, Leaves a h word ys ρ → h.sums = some s → (∀ x ∈ h.frames, ∀ m ∈ x, m.length < 2 ^ 16) →
  let y := ys[ρ.place]!; let z := y.drop ρ.onChannel; let n := a.plan.summed ρ.size; let m := a.plan.quotients ρ.size ρ.place; let x := a.plan.closeSums ρ.size s.sums
  ρ.onChannel ≤ y.length ∧ n + m ≤ z.length ∧ z.take n = x.1 ∧ (z.drop n).take m = x.2[ρ.place]! ∧
    framed (ρ.size - 1) (z.drop (n + m)) = some (((List.range ρ.size).erase ρ.place).map fun i => (h.frames[ρ.place]!)[i]!) ∧
    ∃ g ∈ h.gather, y.take ρ.onChannel = g.reply [] calls ρ.place ∧ (h.close calls a).2.ch.dg = Chain.fold (h.ch.absorb calls (g.landed [])).dg (z.take n)
/-- A reply of the chain has the length and the form that the member asks, holds the sums and the word, and the coordinator folds the bytes that a member folds. -/
def Chains : Prop := ∀ a h word ys ρ, Leaves a h word ys ρ → a.stage h.round = .chain →
  let y := ys[ρ.place]!; let c := h.chain; let n := (44 * c.values a.L + 7) / 8; let m := if c.Waits then n + 1 else n
  let k := (h.close calls a).2; let k' := (k.replies a word).2
  ρ.onChannel = 0 ∧ y.length = m + (if c.round = 0 then a.plan.carries ρ.size ρ.place else 0) ∧ Fits [.mod Moulin.P (c.values a.L)] (y.take n) ∧
    readMod Moulin.P (y.take n) = k.values ∧ (word ↔ c.Waits ∧ y[n]! = 1) ∧ (¬ c.Waits ∨ word ∨ y[n]! = 0 ∧ ¬ c.Empty) ∧
    k'.ch.dg = Chain.fold k.ch.dg (y.take m) ∧ k'.chain = c.advance word
/-- After the word a member finds the carries of its place, and the sums are those less Q cy. -/
def Carries : Prop := ∀ a h word ys ρ, Leaves a h word ys ρ → a.stage h.round = .chain →
  let y := ys[ρ.place]!; let c := h.chain; let n := (44 * c.values a.L + 7) / 8; let m := if c.Waits then n + 1 else n
  ∀ u, h.carries = some u → y.drop m = (closeCarries ρ.size u.sums).2[ρ.place]! ∧ (h.close calls a).2.values = h.carried a (closeCarries ρ.size u.sums).1
/-- A round of the chain opens on zeros, and after Multiply its close keeps the sums. -/
def Keeps : Prop := (∀ (a : Pool.Ask) (h : Hub), a.stage h.round = .chain → (h.opened a).values = .replicate (h.chain.values a.L) 0) ∧
  ∀ a h word ys ρ, Leaves a h word ys ρ → a.stage h.round = .chain → h.carries = none → (h.close calls a).2.values = h.values
omit [glaze_lasting_levers.Ext]
/-- The head names its block. -/
def Heads : Prop := ∀ (p : Sign.Pool) b rest, 8 ≤ p.run.sid.length → b < p.state.length → b < 2 ^ 32 → p.block (head p.run.sid b ++ rest) = .ok b
/-- Weigh reads all links and the sums of the shares. The coordinator keeps the parts of the proofs. -/
def Weighs : Prop := ∀ (Γ : Setting) (p : Sign.Pool) (B : Block) m (xs : List Sent) (c : Sign.Called), let t := xs.length
  8 ≤ B.d.sid.length → B.d.set.length = t → p.run.size = t → (xs.map (·.link))[p.run.place]! = c.link →
  (∀ x ∈ xs, x.shares.length = p.count ∧ x.listed.length = m ∧ x.handed.length = Γ.T - 1 ∧ ∀ y ∈ x.handed, y.length < 2 ^ 16) →
  ∃ y, B.weighRequest Γ p.count m (xs.map (·.bytes)) = some (head B.d.sid B.d.block ++ y, xs.map fun x => (x.listed, x.handed)) ∧
    y.length = 22 * t + p.sumsBytes ∧
    p.readSums c (y.take (22 * t)) (y.drop (22 * t)) = .ok (xs.map (·.link), (List.range p.count).map fun i => (xs.map (·.shares[i]!)).sum)
/-- The place number i that j verifies makes its handed part i for j. -/
def Slices : Prop := ∀ (Γ : Setting) (p : Sign.Pool) j i, j < p.run.size → Γ.T ≤ p.run.size → i < Γ.T - 1 →
  p.run.place = (verified j p.run.size Γ.T)[i]! → (p.later Γ)[i]! = j
/-- **The texts of signer and coordinator meet.** Prove and Answer are those of Refine.GlazeSamples, and the lengths of head and requests are in Refine.GlazeLasting.Main.joined. -/
def Joins : Prop := Takes ∧ Adds ∧ (∀ [glaze_lasting_levers.Ext], Uploads ∧ Chains ∧ Carries ∧ Keeps) ∧ Heads ∧ GlazeSamples.Desk.Proves ∧ Weighs ∧ GlazeSamples.Desk.Answers ∧ Slices

end Refine.GlazeLevers.Desk
