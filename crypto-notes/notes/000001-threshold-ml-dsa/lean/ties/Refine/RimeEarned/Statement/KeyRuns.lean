import Refine.RimeEarned.Statement.FixedCalls
import Refine.RimeEarned.Statement.PiecesCalls
import Refine.RimeEarned.Statement.GroupsCalls
import Refine.RimeEarned.Statement.GroupsDealCalls
import Refine.RimeEarned.Statement.GroupsRunCalls
import Rust.RimeEarnedSession.Funs
/-! # Witnesses: runs of the translated calls on keys -/
noncomputable section
namespace Refine.RimeEarned
open Aeneas Aeneas.Std Result rime_earned rime_earned.capped
open Aeneas.Std.alloc.vec (Vec)
/-- A new process takes the signer up. -/
def TakenUp [rime_earned.Ext] (x : signer.Signer) : Prop :=
  ∃ machine label date y y', process.Process.new machine label = ok y ∧ y.take_up x date = ok (true, y')

namespace FixedSet
open rime_earned.fixed_set
/-- Party i of the group g, from its seed, sends the messages m on the replies q, with the whole key check in one part. It then
recovers from the data, and a new process takes the key up. -/
def Founds [rime_earned.Ext] (g : Group) (i : ℕ) (seed fresh : Array U8 32#usize) (d : Slice U8) (q m : ℕ → Vec U8) (data : Vec U8) : Prop :=
  ∃ (p : ℕ → keygen.Pending) (u : ℕ → keygen.KeyGen) (s : keygen.Search) (n : _) (t : _) (v : Vec _) (z : keygen.Certified) (x : _) (a : _),
    keygen.KeyGen.start seed d fresh = ok (.Ok (p 0)) ∧ (∀ k < 4, (p k).release = ok (u k, m k)) ∧
    (u 0).reply (q 0).deref = ok (.Ok (.Round (p 1))) ∧ (u 1).reply (q 1).deref = ok (.Ok (.Check s)) ∧ s.samples = ok n ∧
    s.part 0#u64 n = ok t ∧ v.val = [t] ∧ s.finish v = ok (.Ok (.Round (p 2))) ∧ (u 2).reply (q 2).deref = ok (.Ok (.Round (p 3))) ∧
    (u 3).reply (q 3).deref = ok (.Ok (.Certified z)) ∧ z.release = ok (m 4) ∧
    recover.recover seed d data.deref = ok (.Ok x) ∧ IsSigner x a ∧ a.g = g ∧ a.i = i ∧ TakenUp x
/-- Under some outside calls, the nine parties and the relay make a key at row 1. -/
def KeysRun : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧
  ∃ (d : Slice U8) (y : ℕ → keygen.Relay) (q m : ℕ → Vec (Vec U8)) (data : _) (g : Group), keygen.Relay.new d = ok (.Ok (y 0)) ∧
    (∀ k < 4, (y k).round (m k).deref = ok (.Ok (q k), y (k + 1))) ∧ (y 4).finish (m 4).deref = ok (.Ok data) ∧ g.ρ.number = 1 ∧
    (m 0).length = 9 ∧ ∀ l < 9, ∃ seed fresh, Founds g (l + 1) seed fresh d (fun k => (q k).val[l]!) (fun k => (m k).val[l]!) data
end FixedSet

namespace Pieces
open rime_earned.pieces
/-- Party i, from its seed, sends the entries m on the replies q, with the whole key check in one part. It then loads from its
store and the signatures a signer under the public key pk, and a new process takes it up. -/
def Founds [rime_earned.Ext] (i : ℕ) (seed : Array U8 64#usize) (fresh : Array U8 32#usize) (d : Slice U8) (q m : ℕ → Vec U8)
    (signatures pk : Vec U8) : Prop :=
  ∃ (p : ℕ → keygen.Pending) (u : ℕ → keygen.KeyGen) (s : keygen.Search) (n : _) (t : _) (v : Vec _) (z : keygen.Certified)
    (store : _) (x : signer.Signer), keygen.KeyGen.start seed d fresh = ok (.Ok (p 0)) ∧ (∀ k < 7, (p k).release = ok (u k, m k)) ∧
    (∀ k < 6, (u k).reply (q k).deref = ok (.Ok (.Round (p (k + 1))))) ∧ (u 6).reply (q 6).deref = ok (.Ok (.Check s)) ∧
    s.samples = ok n ∧ s.part 0#u64 n = ok t ∧ v.val = [t] ∧ s.finish v = ok (.Ok z) ∧ z.release = ok (m 7) ∧
    keygen.Certified.impl.store z = ok store ∧ load.load seed d store signatures.deref = ok (.Ok x) ∧ x.i.val = i ∧ x.g.pk = pk ∧
    TakenUp x
/-- Under some outside calls, the ten parties and the relay make a key at row 5, whose record passes CheckRecord. -/
def KeysRun : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧
  ∃ (d : Slice U8) (y : ℕ → keygen.Relay) (q : ℕ → Vec U8) (m : ℕ → Vec (Vec U8)) (p : keygen.Published) (g : group.Group),
    keygen.Relay.new d = ok (.Ok (y 0)) ∧ (∀ k < 7, (y k).round (m k).deref = ok (.Ok (q k), y (k + 1))) ∧
    (y 7).finish (m 7).deref = ok (.Ok p) ∧ pieces.record.group d p.record.deref p.first p.signatures.deref = ok (.Ok g) ∧
    g.row.number.val = 5 ∧ (m 0).length = 10 ∧
    ∀ l < 10, ∃ seed fresh, Founds (l + 1) seed fresh d q (fun k => (m k).val[l]!) p.signatures g.pk
end Pieces

namespace Groups
open rime_earned.groups
/-- Under the description d, the party of a seed asks for its parcel and takes some parcel of the key kid, or else a draw of Drawn fails on the seeds of
some store that passes the tests of a store under a record with the name kid (the seeds of this store are free, so such a
store may exist whatever Take does). Under the description
d', on other fresh bytes, it sends the message m of round 1, and on the reply q the message m' of round 2. -/
def Begins [rime_earned.Ext] (φ : Fns) (seed : Array U8 64#usize) (d d' : Slice U8) (kid : Array U8 64#usize) (m q m' : Vec U8) : Prop :=
  ∃ fresh fresh' r ask parcel host count u u', fresh ≠ fresh' ∧ deal.Receiver.start seed d fresh = ok (.Ok (r, ask)) ∧
    ((∃ t, r.take parcel host = ok (.Ok t) ∧ deal.Taken.impl.kid t = ok kid) ∨ ∃ (x : Record) (i : ℕ) (store : Fips204.Bytes),
      forDeal φ (Rust.bytes d.val) = .ok x.d ∧ x.name = Rust.bytes kid.val ∧ x.test i store = .ok () ∧ (x.held i store).drawn = none) ∧
    run.KeyGen.start seed d' count fresh' = ok (.Ok (u, m)) ∧
    u.reply q.deref = ok (.Ok (.Round u' m'))
/-- Under some outside calls, a dealer and nineteen parties enrol and describe a key at row 13 for both uses, and some records give
groups. Each party has one seed for both uses. All parties ask and take, unless a draw of Drawn fails on some store with free seeds, and they and the relay run two rounds. Nobody reads the
asks. Round 2 closes on lengths alone, since no party reads the replies q'. The parcels and records are made by hand, since Deal,
the test of Drawn at Take, the later rounds and the loads draw from cSHAKE256 itself. That its draws pass, these calls, Deal.Ends, Run.Ends, (G3) and (G4) have no witness. -/
def KeysBegin : Prop := ∃ (_ : rime_earned.Ext) (φ : Fns), Computes φ ∧
  ∃ (x : _) (dealer : _) (vk : _) (keys : Vec (Vec U8)) (d d' : Vec U8) (kid : _) (y₀ y₁ y₂ : _) (m q m' q' : Vec (Vec U8)),
    params.Row.find 13#u8 = ok (some x) ∧ describe.dealer_key dealer = ok (.Ok vk) ∧
    describe.describe x (.Deal vk) 0#u64 keys.deref = ok d ∧ describe.describe x .Runs 0#u64 keys.deref = ok d' ∧
    (∃ record g, deal.group d.deref kid record = ok (.Ok g)) ∧ (∃ kid' record cert g, public.group d'.deref kid' record cert = ok (.Ok g)) ∧
    public.Relay.new d'.deref = ok (.Ok y₀) ∧ y₀.round m.deref = ok (.Ok q, y₁) ∧ y₁.round m'.deref = ok (.Ok q', y₂) ∧ keys.length = 19 ∧
    ∀ i < 19, ∃ seed, describe.enrol seed = ok (.Ok keys.val[i]!) ∧ Begins φ seed d.deref d'.deref kid m.val[i]! q.val[i]! m'.val[i]!
end Groups
end Refine.RimeEarned
