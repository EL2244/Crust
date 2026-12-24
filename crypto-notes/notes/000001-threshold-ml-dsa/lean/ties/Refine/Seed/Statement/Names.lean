import Refine.Seed.Statement.Session
import Refine.Seed.Statement.Parse
import Refine.Seed.Statement.Listed
/-!
# The join list names the run

A head takes its run from the bytes that arrive, so T corrupt members of another committee could certify a table that names the
run of this one. A voter therefore tests the run against the join list that is served with the table. The list is any preimage of
the run, of any form. So the test binds the run to the session's name as far as the hash of runs, and the hash that gives the name,
have no collision that an adversary finds (each q^2 / 2^385 for q classical calls of a random function, computed). The games on the
code take distinct runs as a premise, which no claim draws from this test, and no bound is claimed across committees.

Voter::new makes no test, and the games and witnesses on votes use it.
-/
namespace Refine.Seed.Session
open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Classical

/-- In turn: what the test computes; Voter::on is Voter::new after it, under a head of the setup's name and for a party that the setup
lists at its place; a run that passes under two names gives one value of the hash;
a voter gives no field under another name or run than it stores; so a field of a voter from Voter::on lies under a run to which the
list hashes; Member::joins gives the list that the member keeps exactly if it passes on the run of its frame; and a member that has dealt gives
the list of the joins that it read, on which the head of its table passes. -/
def Names [varve.Ext] : Prop := ∀ H, CallsAre H →
  (∀ c run l, count.names c run l ⦃ r => r = true ↔ H.run (dig c) (Rust.nats l.val) = dig run ⦄) ∧
  (∀ (st : setup.Setup) (me : setup.Identity) j (hd : table.Head) c l s, Log.KeysOk st.keys → hash.kem_seed me.secret = .ok s →
    table.Voter.on st me j hd c l = if hd.sid = st.sid ∧ Listed st.keys st.encapsulation.val me (H.kemKey (wide s)) j.val ∧
      H.run (dig hd.sid) (Rust.nats l.val) = dig hd.run then table.Voter.new me j hd c else .ok none) ∧
  (∀ c c' run l l', c ≠ c' → count.names c run l = .ok true → count.names c' run l' = .ok true →
    dig c ≠ dig c' ∧ H.run (dig c) (Rust.nats l.val) = H.run (dig c') (Rust.nats l'.val)) ∧
  (∀ (vt : table.Voter) (st : setup.Setup) (hd : table.Head) rw view, ¬ (st.sid = vt.sid ∧ hd.sid = vt.sid ∧ hd.run = vt.run) →
    table.Voter.field vt st hd rw view = .ok none) ∧
  (∀ K (st₀ : setup.Setup) me j (hd : table.Head) c l vt (st : setup.Setup) (hd' : table.Head) rw view y, KemsAre K →
    Log.KeysOk st₀.keys → hd.missing.length ≤ 128 → hd.helpers.length ≤ 128 → table.Voter.on st₀ me j hd c l = .ok (some vt) →
    table.Voter.field vt st hd' rw view = .ok (some y) →
    st.sid = st₀.sid ∧ H.run (dig st.sid) (Rust.nats l.val) = dig hd'.run) ∧
  (∀ r, session.Member.joins r ⦃ o => o.map (Rust.nats ·.val) = r.frame.bind fun fr =>
    if H.run (dig r.sid) (octets r.roster) = dig fr.run then some (octets r.roster) else none ⦄) ∧
  ∀ st π m r, Reached H st π m → Holds H st π m r → 2 ≤ number m.last → session.Member.joins r ⦃ o => ∃ l ∈ o,
    Rust.nats l.val = roster st m ∧ ∀ t ∈ m.table, ∀ x, TableIs H t x → count.names x.head.sid x.head.run l = .ok true ⦄

end Refine.Seed.Session
