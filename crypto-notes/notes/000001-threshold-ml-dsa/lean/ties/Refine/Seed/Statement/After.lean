import Refine.Seed.Statement.Session

/-!
# A member after its carry is taken, after an abort, after the end, and under another name

Round and Finish speak of a member that holds a state of the machine. Most aborts change nothing, and Signing leaves
the next state, so these claims go on to the next call. Four ends leave a member that holds no such state: its carry is
taken, too few dealers counted, it has finished, or its keys could not be made. The claims here say what later calls of
step (the inner call of a round), finish and erased give on such a member, on any delivery. Calls after a delivery that Clashes have no claim.
-/

namespace Refine.Seed.Session

open Aeneas Aeneas.Std Aeneas.Std.WP varve

/-- The member without its carry, as take_carry leaves it (Tells). -/
def bare (r : session.Member) : session.Member := { r with carry := none }
/-- The member as the abort at step 3 or 4 leaves it (Round). -/
def dropped (r : session.Member) : session.Member := { r with dealt := none, held := alloc.vec.Vec.new _ }
/-- The member as finish leaves it (Finish). -/
def finished (r : session.Member) : session.Member := { r with table := none, carry := none }
/-- The abort a, or Malformed if the framing of the delivery breaks. -/
def orMalformed {α : Type} (x : Option α) (a : Abort) : Abort := if x.isSome then a else .Malformed

/-- Without its carry, any member acts as with it: each call gives the same reply and the same state less the carry,
and finish hands out no carry. The one step that makes a carry follows the join, and up to it a member has none. -/
def Taken [varve.Ext] : Prop :=
  (∀ r st id b, r.last ≠ some .Join → session.Member.step (bare r) st id b =
    session.Member.step r st id b >>= fun o => .ok (o.1, bare o.2)) ∧
  (∀ r st b, session.Member.finish (bare r) st b = session.Member.finish r st b >>= fun o =>
    .ok (match o.1 with | .Ok d => .Ok { d with carry := none } | .Err a => .Err a, bare o.2)) ∧
  (∀ r, session.Member.erased (bare r) = session.Member.erased r) ∧
  ∀ H st π m r, Holds H st π m r → r.last = some .Join → bare r = r

/-- After too few dealers counted, each step gives TooFew (Malformed if the framing breaks), finish gives Order, nothing changes, and the member still
holds its seed. -/
def Dropped [varve.Ext] : Prop := ∀ H st π id m r (b : Slice U8), CallsAre H → Laws H → Ready H st π id →
  Reached H st π m → Holds H st π m r → number m.last = 3 ∨ number m.last = 4 →
  session.Member.step (dropped r) st id b ⦃ o =>
    o = (.Err (orMalformed (delivered H st π m r (Rust.nats b.val)) .TooFew), dropped r) ⦄ ∧
  session.Member.finish (dropped r) st b ⦃ o => o = (.Err .Order, dropped r) ⦄ ∧
  session.Member.erased (dropped r) ⦃ y => y = false ⦄

/-- After the end, each step gives Order (Malformed if the framing breaks), finish gives Order, nothing changes, and the member is erased. -/
def Finished [varve.Ext] : Prop := ∀ H st π id m r (b : Slice U8), CallsAre H → Laws H → Ready H st π id →
  Reached H st π m → Holds H st π m r → m.table ≠ none →
  session.Member.step (finished r) st id b ⦃ o =>
    o = (.Err (orMalformed (delivered H st π m r (Rust.nats b.val)) .Order), finished r) ⦄ ∧
  session.Member.finish (finished r) st b ⦃ o => o = (.Err .Order, finished r) ⦄ ∧
  session.Member.erased (finished r) ⦃ y => y = true ⦄

/-- A process whose signature keys cannot be made stays a new member, but that it may hold the session's signing key:
each step gives TooFew, finish gives Order, and it still holds its seed. -/
def Unjoined [varve.Ext] : Prop := ∀ (H : Calls) st (π : Process) id r s (b : Slice U8), CallsAre H → Laws H →
  Ready H st π id → phaseKeys H st π = none → Holds H st π {} r →
  session.Member.step { r with signer := s } st id b ⦃ o => o = (.Err .TooFew,
    { r with signer := ((H.phasePair (H.drawKey π.seed π.me (dig st.sid) 6 0)).map (·.1)).or s }) ⦄ ∧
  session.Member.finish { r with signer := s } st b ⦃ o => o = (.Err .Order, { r with signer := s }) ⦄ ∧
  session.Member.erased { r with signer := s } ⦃ y => y = false ⦄

/-- Under a setup with another name than the one that the member keeps, step and finish give Order and change nothing. Only the name
is tested, and the hash in it binds the plan and the keys of setups that Setup::new made, short of a collision (Binds). -/
def Other [varve.Ext] : Prop := ∀ (r : session.Member) (st : setup.Setup) id b, r.sid ≠ st.sid →
  session.Member.step r st id b = .ok (.Err .Order, r) ∧ session.Member.finish r st b = .ok (.Err .Order, r)

/-- All claims on later calls. -/
def After : Prop := ∀ [varve.Ext], Taken ∧ Dropped ∧ Finished ∧ Unjoined ∧ Other

end Refine.Seed.Session
