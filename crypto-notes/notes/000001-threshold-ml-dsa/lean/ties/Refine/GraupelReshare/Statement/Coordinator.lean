import Refine.GraupelReshare.Statement.Party
/-! # The coordinator of a resharing

The security game leaves the coordinator to the adversary, so this file says what an honest one does: it hands each
entry of a message to the participant that it is for. Each claim takes any messages. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
variable {L : Line}

/-- One message has come from each participant of S, in rising order, and k sent f k. -/
def From (x : Replies) (S : Finset Number) (f : Number → Option Bytes) : Prop :=
  x.val.map (fun y => some (bytes y.val)) = S.sort.map f
/-- One reply goes to each participant of S, in rising order, and k gets f k. -/
def To (y : alloc.vec.Vec (alloc.vec.Vec U8)) (S : Finset Number) (f : Number → Bytes) : Prop :=
  y.val.map (bytes ·.val) = S.sort.map f
def olds (q : Request L) : Finset Number := {k | q.Old k}
def news (q : Request L) : Finset Number := {k | q.New k}
/-- The call gives a result under Gives for each reading v of the messages, and refuses messages that have none. -/
def Relays {σ ι : Type} (call : Result (core.result.Result σ graupel.Abort)) (Reads : ι → Prop) (Gives : ι → σ → Prop) : Prop :=
  call ⦃ out => ((∀ v, ¬ Reads v) → out = .Err .Malformed) ∧ ∀ v, Reads v → ∃ z, out = .Ok z ∧ Gives v z ⦄
/-- The tags that the participants of S sent to the others of T. -/
def Tagged (x : Replies) (S T : Finset Number) (t : Number → Number → Option Key) : Prop :=
  (∀ k, On (· ∈ T.erase k) (t k)) ∧ From x S fun k => said (.tags (t k))

namespace Setting
variable (C : Setting)
def Leads (x : graupel_reshare.Coordinator) (q : Request C.L) : Prop :=
  q.Admits ∧ dig x.task = C.F.hash (.inr (q.task C.named)) ∧ bytes x.signers.val = numbers q.signers ∧ x.old.val = #q.signers ∧
  x.new.val = C.L.n q.new ∧ x.threshold.val = C.L.t q.new ∧ x.keyed.val.map (nats ·.val) = (members q).sort.map fun k =>
    ({j | q.Keyed k j} : Finset Number).sort.map fun j => #{i ∈ members q | i < j}

def Coordinates : Prop :=
  (∀ s, @graupel_reshare.kem_public_key C.X s ⦃ v => Are v.val (C.M.ek (fixed 64 s.val)) ⦄) ∧
  (∀ x r, Seats C.ek x r → @graupel_reshare.Committee.hash C.X x ⦃ d => dig d = C.named r ⦄) ∧
  (∀ k id old new (signers : Slice U8) a b, Named C.X.toExt k id → Seats C.ek old a → Seats C.ek new b →
    signers.length ≤ 2 ^ 16 → @graupel_reshare.request C.X k old new signers ⦃ y =>
      bytes y.val = List.ofFn id ++ List.ofFn (C.named a) ++ List.ofFn (C.named b) ++ bytes signers.val ⦄) ∧
  (∀ k id old new (signers : Slice U8) a b, Named C.X.toExt k id → Seats C.ek old a → Seats C.ek new b →
    signers.length ≤ 2 ^ 16 → @graupel_reshare.Coordinator.start C.X k old new signers ⦃ out => match out with
      | .Ok (st, m) => ∃ S, bytes signers.val = numbers S ∧ C.Admitted k id ⟨a, id, S, b⟩ ∧ C.Leads st ⟨a, id, S, b⟩ ∧
          st.group = k ∧ bytes m.val = taskOf C.named ⟨a, id, S, b⟩
      | .Err e => e = .BadTask ∧ ∀ S, bytes signers.val = numbers S → ¬ C.Admitted k id ⟨a, id, S, b⟩ ⦄) ∧
  ∀ st q x, C.Leads st q →
    @graupel_reshare.Coordinator.greetings C.X st x ⦃ out =>
      let Reads (u : Number → Option Digest) (caps : Number → Number → Option Capsule) := On (· ∈ members q) u ∧
        (∀ k, On (q.Keyed k) (caps k)) ∧ From x (members q) fun k => (u k).bind fun n => said (.greeting n (caps k))
      ((∀ u caps, ¬ Reads u caps) → out = (.Err .Malformed, st)) ∧ ∀ u caps, Reads u caps → ∃ y id,
        out = (.Ok y, { st with id }) ∧ dig id = C.F.hash (.inr (.run (dig st.task) u)) ∧ To y (members q) fun k =>
          row (entries u) ++ row (entries fun j => if q.Keyed k j then caps j k else none) ⦄ ∧
    Relays (graupel_reshare.Coordinator.joined st x) (Tagged x (members q) (olds q))
      (fun t y => To y (olds q) fun k => row (entries fun j => if j ∈ members q then t j k else none)) ∧
    -- Each old signer sends its tags to all new parties, and then its points of 323,400 bytes to those from the threshold on.
    Relays (graupel_reshare.Coordinator.dealt st x)
      (fun v : Number → (Number → Option Key) × ByParty (Fin 323400 → Fin 256) =>
        From x (olds q) (fun k => some (row (entries (v k).1) ++ row (entries (v k).2))) ∧ ∀ k, On (· ∈ news q) (v k).1 ∧
          On (fun i => i.val < C.L.n q.new ∧ i ∉ Reshare.low (C.L.t q.new)) (v k).2)
      (fun v y => To y (news q) fun k => row (entries fun j => if j ∈ olds q then (v j).1 k else none) ++
        row (entries fun j => if j ∈ q.signers then (v (oldNo j)).2 k.party else none)) ∧
    @graupel_reshare.Coordinator.fresh C.X st x ⦃ out =>
      let Reads (b : ByParty Digest) := On (·.val < C.L.n q.new) b ∧ From x (news q) fun k => (b k.party).map List.ofFn
      ((∀ b, ¬ Reads b) → out = (.Err .Malformed, st)) ∧ ∀ b, Reads b → ∃ y view, out = (.Ok y, { st with view }) ∧
        dig view = C.F.hash (.inr (.view (dig st.id) b)) ∧ bytes y.val = row (entries b) ⦄ ∧
    (∀ call ∈ [graupel_reshare.Coordinator.weighed st x, graupel_reshare.Coordinator.stored st x],
      Relays call (Tagged x (news q) (news q))
        fun t y => To y (news q) fun k => row (entries fun j => if j ∈ news q then t j k else none)) ∧
    Relays (@graupel_reshare.Coordinator.lists C.X st x)
      (fun l : ByParty (Fin 840 → Fin 256) => On (·.val < C.L.n q.new) l ∧ From x (news q) fun k => (l k.party).map List.ofFn)
      fun l (y, k) => bytes y.val = row (entries l) ∧ k.threshold.val = C.L.t q.new ∧ k.parties.val = C.L.n q.new ∧
        k.public_key = st.group.public_key ∧ k.table = st.group.table ∧ ∀ v, On (·.val < C.L.n q.new) v →
          bytes y.val = listsBytes v → dig k.handle = C.F.hash (.inr (.handle (dig st.view) v))
end Setting
end Refine.GraupelReshare
