import Refine.GlazeLevers.Statement.Calls
import Refine.GlazeJoined.Statement.Rules
/-! # Rules of one step of a signer

The rules are read off the text, for all functions S, C and O of the layers below. Statement/History gives the reading from which Signs carries them
to the code. -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (readCall)
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash)
open GlazeJoined (Setting Key verified cut)

def Phase.rank : Phase → ℕ
  | .fresh => 0 | .committed .. => 1 | .bound .. => 2 | .scored .. => 3 | .proved _ => 4 | .weighed .. => 5 | .spent => 6
/-- The rank of the phase in which a step of a block runs, and its request. -/
def Call.needs : Call → Option (ℕ × Bytes)
  | .commit m _ => some (0, m) | .reveal m .. => some (1, m) | .score m _ => some (2, m) | .prove m _ => some (3, m)
  | .weigh m => some (4, m) | .answer m => some (5, m) | _ => none
/-- The phases before and after a step of a block that passes. -/
def Call.Moves : Call → Phase → Phase → Prop
  | .commit .., .fresh, .committed .. | .reveal .., .committed .., .bound .. | .score .., .bound .., .scored .. | .prove .., .scored .., .proved _
  | .weigh _, .proved _, .weighed .. | .answer _, .weighed .., .spent => True
  | _, _, _ => False
/-- The first tests of a step on block b pass, and the step takes the block. -/
def Call.Takes (H : Hash) (Γ : Setting) (κ : Key) (p : Pool) (b : ℕ) : Call → Prop
  | .score m u => (∃ x ∈ u, x ≠ 0) ∧ m.length = 12 + Γ.per * Γ.hb ∧ ∃ x y z, p.state[b]! = .bound x y z
  | .prove m u => ∃ y, p.take H Γ κ m u = .ok y
  | .weigh _ => ∃ c, p.state[b]! = .proved c
  | .answer _ => ∃ w k, p.state[b]! = .weighed w k
  | _ => False
/-- The call reads the store first. -/
def Call.Stored (c : Call) : Prop := c.needs.isSome ∨ c = .resume ∨ ∃ y, c = .round y
/-- A rule on each step that ends, from signer s and load l to result r, signer s' and load l'. -/
def Rule (R : Hash → Pool.Fns → Check.Fns → GlazeSamples.Prover.Fns → Setting → Key → Signer → Loaded → Call → Except Abort Out → Signer → Loaded → Prop) : Prop :=
  ∀ [glaze_lasting_levers.Ext] H S C O Γ κ s l c r s' l', Signer.step H S C O Γ κ s l c = some (r, s', l') → R H S C O Γ κ s l c r s' l'

/-- **Blocks and groups move forward.** But for a start that passes, a pool comes from the pool before, a block keeps its phase, is spent or is that of
a request that passes, no block moves back and no group becomes free. A step that passes finds its block in its own phase and leaves it in the next one, and Prove takes a free group. -/
def Forward : Prop := Rule fun _ _ _ _ Γ _ s _ c r s' _ => (∀ a t n u, c = .start a t n u → ∃ e, r = .error e) → ∀ p' ∈ s'.pool, ∃ p ∈ s.pool,
  (∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent ∨ ∃ i m, c.needs = some (i, m) ∧ p.block m = .ok b ∧ ∃ x, r = .ok x) ∧
  (∀ b : ℕ, p.state[b]!.rank ≤ p'.state[b]!.rank) ∧ (∀ g : ℕ, p.called[g]? = some true → p'.called[g]? = some true) ∧
  ∀ i m x, c.needs = some (i, m) → r = .ok x → ∃ b, p.block m = .ok b ∧ c.Moves p.state[b]! p'.state[b]! ∧ p.state[b]!.rank = i ∧ i < p'.state[b]!.rank ∧
    (i = 3 → ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ p'.called[y.group]? = some true)
/-- **No reply without the store.** A start, a round, a step of a block and resume pass only on the load of the pool, with no write owed and no member
marked. Rounds and steps of a block pass only if no step waits for a write. Retire and end read no store. Reveal passes only on an approval for this key and set.
A step of a block that passes keeps the pool. After a write a step waits. A round leaves the store
that the session left, and each call but round and Answer leaves the store as it was. -/
def Guarded : Prop := Rule fun _ S _ _ _ κ s l c r s' l' => ((∀ m, c ≠ .answer m) → (∀ y, c ≠ .round y) → l' = l) ∧ ∀ x, r = .ok x →
  (c.Stored → ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ (c ≠ .resume → p.waiting = none)) ∧ (c.needs.isSome → s'.pool.isSome) ∧
  (∀ a t n u, c = .start a t n u → l.admits l.load a.set = .ok ()) ∧ (∀ m g set M, c = .reveal m g set M → g = κ.group ∧ set = κ.set) ∧
  (∀ w, x = .write w → ∃ p' ∈ s'.pool, p'.waiting.isSome) ∧
  ∀ y, c = .round y → ∃ p ∈ s.pool, ∃ next ρ, (S.take p.run κ l s.last y).run = some (.ok (next, ρ, l')) ∧ ∀ w, x = .write w ↔ next = .write w
/-- **Refusals count too.** A refusal leaves the store. A mark in the set ends the pool, and so does a refusal in a round, in Multiply, in Answer
or in the verdict of Check. A refusal past the first tests of a step spends the block, and at Prove the group. -/
def Spent : Prop := Rule fun H _ C _ Γ κ s l c r s' l' => ∀ e, r = .error e → l' = l ∧ ∀ p ∈ s.pool,
  (c.Stored → l.admits p.run.load p.run.ask.set = .error .Marked → s'.pool = none) ∧ (l.admits p.run.load p.run.ask.set = .ok () →
    (c = .resume → (p.waiting = some .multiply ∨ ∃ w t, p.waiting = some (.answer w t) ∧ ∀ σ ∈ p.run.session, C.accept σ l t ≠ .ok ()) →
      s'.pool = none) ∧ (p.waiting = none → ((∃ y, c = .round y) → ¬ p.run.Over → s'.pool = none) ∧
    ∀ i m b, c.needs = some (i, m) → p.block m = .ok b → c.Takes H Γ κ p b → if i = 5 then s'.pool = none else
      ∃ p' ∈ s'.pool, p'.state = p.state.set b .spent ∧ (i = 3 → ∃ y ∈ readCall Γ m, p'.called[y.group]? = some true)))
/-- In the request m for Answer on block b, the parts of each of the T - 1 members before the party pass the tests that read no digit, with node and tag. -/
def Pool.Opened (H : Hash) (O : GlazeSamples.Prover.Fns) (Γ : Setting) (p : Pool) (l : Loaded) (b : ℕ) (m : Bytes) (w : Weighed) (read : List O.Read) : Prop :=
  let places := verified p.run.place p.run.size Γ.T; let e := p.run.ask.listed Γ.per; let x := m.drop (12 + (p.run.size - 1) * 179)
  ∃ handed ∈ GlazeJoined.Pool.framed places.length (x.drop (places.length * e)),
    List.Forall₂ (fun (j, y, z) r => (p.reading H O Γ l b w j y z).run = some (.ok r)) (places.zip ((cut e places.length x).zip handed)) read
/-- The messages of Check for the call k pass such tests too, and the digit tests, which may fail, give the verdict t, the write and the store l'. -/
def Pool.Passes (H : Hash) (O : GlazeSamples.Prover.Fns) (C : Check.Fns) (Γ : Setting) (p : Pool) (l : Loaded) (b : ℕ) (m : Bytes) (w : Weighed) (k : GlazeSamples.Check.Call)
    (t : GlazeSamples.Check.Tested) (write : Write) (l' : Loaded) : Prop := ∃ read, p.Opened H O Γ l b m w read ∧ ∃ σ ∈ p.run.session, ∃ checked failed,
  C.read σ l k ((m.drop 12).take ((p.run.size - 1) * 179)) = .ok checked ∧ p.verdicts O l (verified p.run.place p.run.size Γ.T) read = some failed ∧
    C.test σ l checked failed = .ok (t, write, l')
/-- The T - 1 proofs in the request m hold: each has passed its digit test too. -/
def Pool.Held (H : Hash) (O : GlazeSamples.Prover.Fns) (Γ : Setting) (p : Pool) (l : Loaded) (b : ℕ) (m : Bytes) (w : Weighed) : Prop :=
  ∃ read, p.Opened H O Γ l b m w read ∧ read.length = Γ.T - 1 ∧ ∀ i j x, ((verified p.run.place p.run.size Γ.T).zip read)[i]? = some (j, x) →
    O.fails x p.run.party i (l.partner p.run.ask.set[j]!) = some false
/-- **No response without the tests of Answer and Check.** Answer sends nothing, passes the tests that read no digit on the call that its block keeps, runs
the digit tests, owes their write, and leaves their verdict waiting. No other call sets a verdict of Check, and only a refusal that changes nothing leaves it.
Its response leaves at resume, after Check has accepted it, under the label of the kept view. An admitted Answer whose test of Check gives a
verdict does not refuse, so the write is owed whatever the verdict is. -/
def Gated : Prop := Rule fun H _ C O Γ κ s l c r s' l' =>
  (∀ m x, c = .answer m → r = .ok x → ∃ p ∈ s.pool, ∃ b w k t write, p.block m = .ok b ∧ p.state[b]! = .weighed w k ∧
    p.Passes H O C Γ l b m w k t write l' ∧ x = .write write ∧ ∃ p' ∈ s'.pool, p'.waiting = some (.answer w t)) ∧
  (∀ p' ∈ s'.pool, ∀ w t, p'.waiting = some (.answer w t) → (∃ m x, c = .answer m ∧ r = .ok x) ∨ (s' = s ∧ ∃ e, r = .error e)) ∧
  (∀ p ∈ s.pool, ∀ w t z, c = .resume → p.waiting = some (.answer w t) → r = .ok z →
    (∃ σ ∈ p.run.session, C.accept σ l t = .ok ()) ∧ (∃ p' ∈ s'.pool, p'.waiting = none) ∧ z = .send (Pool.respond H Γ κ w)) ∧
  ∀ p ∈ s.pool, ∀ m b w k t write l₁, c = .answer m → l.admits p.run.load p.run.ask.set = .ok () → p.waiting = none → p.block m = .ok b →
    p.state[b]! = .weighed w k → 12 + (p.run.size - 1) * 179 + (Γ.T - 1) * p.run.ask.listed Γ.per ≤ m.length →
    p.Passes H O C Γ l b m w k t write l₁ → r = .ok (.write write) ∧ l' = l₁
/-- **A failed digit test of a proof marks its prover.** If the proof of the member at place j fails on its slice i, the test of Check on these verdicts marks
that member, and its verdict lets no response pass. -/
def Marks : Prop := ∀ (O : GlazeSamples.Prover.Fns) (Γ : Setting) (p : Pool) l read failed (σ : Sess) checked t write l', let places := verified p.run.place p.run.size Γ.T
  p.run.place < p.run.size → Γ.T ≤ p.run.size → σ.pairs.set = p.run.ask.set → σ.pairs.place = p.run.place → p.verdicts O l places read = some failed →
  Check.test σ l checked failed = .ok (t, write, l') → ∀ i j x, (places.zip read)[i]? = some (j, x) →
  O.fails x p.run.party i (l.partner p.run.ask.set[j]!) = some true → l'.marks.testBit p.run.ask.set[j]! ∧ ∀ σ' L, Check.accept σ' L t ≠ .ok ()
/-- **An accepted verdict had the T - 1 proofs hold**, on the text of Check. -/
def Cleared : Prop := ∀ H O (Γ : Setting) (p : Pool) l b m w k t write l' σ L, p.run.place < p.run.size → Γ.T ≤ p.run.size →
  p.Passes H O Check.text Γ l b m w k t write l' → Check.accept σ L t = .ok () → p.Held H O Γ l b m w
/-- **Past the tests, round and Answer end.** An admitted round that the session passes while the chain is not over ends without a refusal and leaves the store of the session. An admitted Answer whose
tests give a verdict ends with their write. On the text of Check and a session with the set and the place of the pool, the test after a read gives a verdict.
No clause is on whether the digit test of a proof ends, or on which refusal a call gives. -/
def Ends : Prop := (∀ [glaze_lasting_levers.Ext] H (S : Pool.Fns) C O Γ κ (s : Signer) (l : Loaded), ∀ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () → p.waiting = none →
    (∀ y next ρ l', ¬ p.run.Over → (S.take p.run κ l s.last y).run = some (.ok (next, ρ, l')) → ∃ x s', s.step H S C O Γ κ l (.round y) = some (.ok x, s', l')) ∧
    ∀ m b w k t write l', p.block m = .ok b → p.state[b]! = .weighed w k → 12 + (p.run.size - 1) * 179 + (Γ.T - 1) * p.run.ask.listed Γ.per ≤ m.length →
      p.Passes H O C Γ l b m w k t write l' → ∃ s', s.step H S C O Γ κ l (.answer m) = some (.ok (.write write), s', l')) ∧
  ∀ (O : GlazeSamples.Prover.Fns) (p : Pool) l places read failed (σ : Sess) k y checked, p.run.place < p.run.size → σ.pairs.set = p.run.ask.set → σ.pairs.place = p.run.place →
    Check.read σ l k y = .ok checked → p.verdicts O l places read = some failed → ∃ z, Check.test σ l checked failed = .ok z
/-- **Prove takes a ready block.** -/
def Ready : Prop := Rule fun _ _ _ _ _ _ s _ c r _ _ => ∀ m u x, c = .prove m u → r = .ok x → ∃ p ∈ s.pool, ∃ b, p.block m = .ok b ∧ p.run.ready[b]!.isSome
/-- **The early test gives a verdict once its read has passed**, on the text of the session, at its stage, on an admitted load, with weights and tables. -/
def Tries : Prop := ∀ [glaze_lasting_levers.Ext] (σ : Sess) (l : Loaded) dg (y : MoulinUnaided.Wire.Landed) i m, σ.stage = 5 → σ.admitted l = .ok () → σ.read 5 dg (y.own.getD i []) 5 = .ok m →
  σ.early ≠ none → (∀ a ∈ σ.keys, a.columns ≠ none) → ∃ x, (Session.testEarly σ l dg y i).run = some (.ok x)
/-- The response is that of the joined form, whose masks cancel in the sum. -/
def Rules : Prop := Forward ∧ Guarded ∧ Spent ∧ Gated ∧ GlazeJoined.Adds

end Refine.GlazeLevers.Sign
