import Refine.GlazeLasting.Statement.Calls
import Refine.GlazeJoined.Statement.Rules
/-! # Rules of one step of a signer

The rules are read off the text, for all functions S, C and O of the layers below. Statement/History gives the reading from which Signs carries them
to the code. -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Glaze (Hash)
open Glaze.Steering (challenge)
open GlazeJoined (Setting Key verified cut)

def Phase.rank {P : Type} : Phase P → ℕ
  | .fresh => 0 | .committed .. => 1 | .bound .. => 2 | .scored .. => 3 | .proved _ | .fixed _ => 4 | .tossed .. => 5 | .weighed .. => 6 | .spent => 7
/-- The rank of the phase in which a step of a block runs, and its request. -/
def Call.needs : Call → Option (ℕ × Bytes)
  | .commit m _ => some (0, m) | .reveal m .. => some (1, m) | .score m _ => some (2, m) | .prove m _ | .fix m _ => some (3, m)
  | .weigh m | .call m => some (4, m) | .open m => some (5, m) | .answer m => some (6, m) | _ => none
/-- The phases before and after a step of a block that passes. -/
def Call.Moves {P : Type} : Call → Phase P → Phase P → Prop
  | .commit .., .fresh, .committed .. | .reveal .., .committed .., .bound .. | .score .., .bound .., .scored .. | .prove .., .scored .., .proved _
  | .fix .., .scored .., .fixed _ | .weigh _, .proved _, .weighed .. | .call _, .fixed _, .tossed .. | .open _, .tossed .., .weighed ..
  | .answer _, .weighed .., .spent => True
  | _, _, _ => False
/-- The first tests of a step on block b pass, and the step takes the block. -/
def Call.Takes {O : Relation.Fns} (H : Hash) (Γ : Setting) (κ : Key) (p : Pool O.Part) (b : ℕ) : Call → Prop
  | .score m u => (∃ x ∈ u, x ≠ 0) ∧ m.length = 12 + Γ.per * Γ.hb ∧ ∃ x y z, p.state[b]! = .bound x y z
  | .prove m u => κ.form.1 ≠ 4 ∧ ∃ y, p.take H Γ κ m u = .ok y
  | .fix m u => κ.form.1 = 4 ∧ ∃ y, p.take H Γ κ m u = .ok y
  | .weigh _ => ∃ c, p.state[b]! = .proved c | .call _ => ∃ h, p.state[b]! = .fixed h | .open _ => ∃ h s, p.state[b]! = .tossed h s
  | .answer _ => ∃ w k, p.state[b]! = .weighed w k
  | _ => False
/-- The call reads the store first. -/
def Call.Stored (c : Call) : Prop := c.needs.isSome ∨ c = .resume ∨ ∃ y, c = .round y
/-- A rule on each step that ends, from signer s and load l to result r, signer s' and load l'. -/
def Rule (R : ∀ {O : Relation.Fns}, Hash → Pool.Fns → Check.Fns → Setting → Key → Signer O.Part → Loaded → Call → Except Abort Out →
    Signer O.Part → Loaded → Prop) : Prop :=
  ∀ [glaze_lasting.Ext] H S C (O : Relation.Fns) Γ κ (s : Signer O.Part) l c r s' l', s.step H S C Γ κ l c = some (r, s', l') → R H S C Γ κ s l c r s' l'

/-- **Blocks and groups move forward.** But for a start that passes, a pool comes from the pool before, a block keeps its phase, is spent or is that of
a request that passes, no block moves back and no group becomes free. A step that passes finds its block in its own phase and leaves it in the next one, and Prove and Fix take a free group. -/
def Forward : Prop := Rule fun _ _ _ Γ _ s _ c r s' _ => (∀ a t n u, c = .start a t n u → ∃ e, r = .error e) → ∀ p' ∈ s'.pool, ∃ p ∈ s.pool,
  (∀ b : ℕ, p'.state[b]! = p.state[b]! ∨ p'.state[b]! = .spent ∨ ∃ i m, c.needs = some (i, m) ∧ p.block m = .ok b ∧ ∃ x, r = .ok x) ∧
  (∀ b : ℕ, p.state[b]!.rank ≤ p'.state[b]!.rank) ∧ (∀ g : ℕ, p.called[g]? = some true → p'.called[g]? = some true) ∧
  ∀ i m x, c.needs = some (i, m) → r = .ok x → ∃ b, p.block m = .ok b ∧ c.Moves p.state[b]! p'.state[b]! ∧ p.state[b]!.rank = i ∧ i < p'.state[b]!.rank ∧
    (i = 3 → ∃ y ∈ readCall Γ m, p.called[y.group]? = some false ∧ p'.called[y.group]? = some true)
/-- **No reply without the store.** A start, a round, a step of a block and resume pass only on the load of the pool, with no write owed and no member
marked. Rounds and steps of a block pass only if no verdict waits. Retire and end read no store. Reveal passes only on an approval for this key and set,
Prove only for a plain key and Fix only for a tossed one. A step of a block that passes keeps the pool. After a write a verdict waits. A round leaves the store
that the session left, and each call but round and Answer leaves the store as it was. -/
def Guarded : Prop := Rule fun _ S _ _ κ s l c r s' l' => ((∀ m, c ≠ .answer m) → (∀ y, c ≠ .round y) → l' = l) ∧ ∀ x, r = .ok x →
  (c.Stored → ∃ p ∈ s.pool, l.admits p.run.load p.run.ask.set = .ok () ∧ (c ≠ .resume → p.waiting = none)) ∧ (c.needs.isSome → s'.pool.isSome) ∧
  (∀ a t n u, c = .start a t n u → l.admits l.load a.set = .ok ()) ∧ (∀ m g set M, c = .reveal m g set M → g = κ.group ∧ set = κ.set) ∧
  (∀ m u, (c = .prove m u → κ.form.1 ≠ 4) ∧ (c = .fix m u → κ.form.1 = 4)) ∧ (∀ w, x = .write w → ∃ p' ∈ s'.pool, p'.waiting.isSome) ∧
  ∀ y, c = .round y → ∃ p ∈ s.pool, ∃ next ρ, (S.take p.run κ l s.last y).run = some (.ok (next, ρ, l')) ∧ ∀ w, x = .write w ↔ next = .write w
/-- **Refusals count too.** A refusal leaves the store. A mark in the set ends the pool, and so does a refusal in a round, in Multiply, in the messages
of Check or in its verdict. A refusal past the first tests of a step spends the block, and at Prove and Fix the group. -/
def Spent : Prop := Rule fun H _ C Γ κ s l c r s' l' => ∀ e, r = .error e → l' = l ∧ ∀ p ∈ s.pool,
  (c.Stored → l.admits p.run.load p.run.ask.set = .error .Marked → s'.pool = none) ∧ (l.admits p.run.load p.run.ask.set = .ok () →
    (c = .resume → (p.waiting = some .multiply ∨ ∃ b w t y, p.waiting = some (.answer b w t y) ∧ ∀ σ ∈ p.run.session, C.accept σ l t ≠ .ok ()) →
      s'.pool = none) ∧ (p.waiting = none → ((∃ y, c = .round y) → p.run.record = none → s'.pool = none) ∧
    ∀ i m b, c.needs = some (i, m) → p.block m = .ok b → c.Takes H Γ κ p b → if i = 6 then s'.pool = none else
      ∃ p' ∈ s'.pool, p'.state = p.state.set b .spent ∧ (i = 3 → ∃ y ∈ readCall Γ m, p'.called[y.group]? = some true)))
/-- **No response without Check and the proofs.** Call toss passes only with the own string at the own place. Answer tests the messages of Check for the
call that its block keeps, sends nothing, owes the write of that test, and leaves the verdict waiting with the rest of the request. No other call sets such
a verdict, and only a refusal that changes nothing leaves it. The response leaves at resume, after Check has accepted and the proof of each of the T - 1
members before the party has held, under the label of the kept view. -/
def Gated : Prop := Rule fun {O} H _ C Γ κ s l c r s' l' =>
  (∀ m x, c = .call m → r = .ok x → ∃ p ∈ s.pool, ∃ b h, p.block m = .ok b ∧ p.state[b]! = .fixed h ∧
    (cut 48 p.run.size ((m.drop (12 + 22 * p.run.size)).take (48 * p.run.size)))[p.run.place]! = O.string h.part) ∧
  (∀ m x, c = .answer m → r = .ok x → ∃ p ∈ s.pool, ∃ b w k, p.block m = .ok b ∧ p.state[b]! = .weighed w k ∧
    let n := (p.run.size - 1) * Check.size p.run.ask.plan.lanes
    ∃ σ ∈ p.run.session, ∃ t write σ', (C.test σ l k ((m.drop 12).take n)).run = some (.ok ((t, write, l'), σ')) ∧ x = .write write ∧
      ∃ p' ∈ s'.pool, p'.waiting = some (.answer b w t (m.drop (12 + n)))) ∧
  (∀ p' ∈ s'.pool, ∀ b w t y, p'.waiting = some (.answer b w t y) → (∃ m x, c = .answer m ∧ r = .ok x) ∨ (s' = s ∧ ∃ e, r = .error e)) ∧
  ∀ p ∈ s.pool, ∀ b w t y z, c = .resume → p.waiting = some (.answer b w t y) → r = .ok z → let places := verified p.run.place p.run.size Γ.T
    (∃ σ ∈ p.run.session, C.accept σ l t = .ok ()) ∧ (∃ p' ∈ s'.pool, p'.waiting = none) ∧
    (∃ replies ∈ GlazeJoined.Pool.framed places.length y, ∀ x ∈ places.zip replies, p.holds H Γ b w x.1 x.2 = some true) ∧
    z = .send (GlazeJoined.Pool.respond H Γ κ (Strings.label H w.view.digest) (challenge Γ.S w.called.ct) w.called.y)
/-- The response is that of the joined form, whose masks cancel in the sum. -/
def Rules : Prop := Forward ∧ Guarded ∧ Spent ∧ Gated ∧ GlazeJoined.Adds

end Refine.GlazeLasting.Sign
