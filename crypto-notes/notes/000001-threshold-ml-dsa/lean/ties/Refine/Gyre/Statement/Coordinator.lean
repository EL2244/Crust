import Refine.Gyre.Statement.Member
/-! # The coordinator of the crate is that of `Gyre.Party`

The replies of parties are any bytes, and a book from the caller holds any values. The caller's part is named: room in memory, and the
call for gifts after the event that announces them. A book of the code also holds a name and an `f` from its caller. `new` and
both calls `merge` test the form of the book (lengths and order; `new` alone also tests the signatures of the objections among the parties that it lists) and compare both, `new` with the task's
record and the others with the book at hand, and all calls keep them. So two books with the same smaller `f` still merge, and can name
an honest party. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre

def book (b : coordinator.Book) : Party.Book := ⟨b.lied.val, b.silent.val, b.gone.val, strings b.objections⟩
def deliveries (l : alloc.vec.Vec (U32 × alloc.vec.Vec U8)) : Party.Answers := l.val.map fun a => (a.1.val, bytes a.2.val)
def EventIs : coordinator.Event → Party.Event → Prop
  | .Continue, .next | .Ready, .ready | .Declined, .declined | .Gifts, .gifts | .Failed, .failed => True
  | .Signature s n, .signature σ k => bytes s.val = σ ∧ n.val = k
  | .Exhausted n, .exhausted k => n.val = k
  | .Key s l r, .key m l' r' => SharingIs s m ∧ nats l.val = l' ∧ strings r = r'
  | _, _ => False
/-- Assemble of the interface to ML-DSA, on flat vectors. -/
def assemble (pk ct : Bytes) (z : Vec 5 Fq) (w : Vec 6 (ZMod 16)) : Option Bytes :=
  Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used pk ct (.ofFn fun i => .ofFn fun j => z (finProdFinEquiv (i, j)))
    (.ofFn fun i => .ofFn fun j => ((w (finProdFinEquiv (i, j))).val : ℤ))
/-- The log and the book leave room in memory. -/
def Room (d : Party.Lead) : Prop :=
  (d.log.map fun e => 8 + e.common.length + (e.own.map List.length).sum).sum < 2 ^ 60 ∧ d.book.objections.length < 2 ^ 30
/-- The book `c` has its form, with the record, `f` and size of `b`. -/
def Beside (b c : coordinator.Book) : Prop := c.record = b.record ∧ c.f = b.f ∧ (book c).Fits b.lied.val.length
variable [Ext] (O : Party.Oracles)
/-- The book has its form, with the name, `f` and size of the task's record. -/
def Serves (b : coordinator.Book) (m : Party.Task) : Prop :=
  bytes b.record.val = m.who.name O ∧ b.f.val = m.who.f ∧ (book b).Fits m.who.keys.length
/-- The calls on a coordinator keep `R`, and return what the specification returns with the decoder `dec`. -/
structure Leads (dec : ℕ → ℕ → List (ℕ × List Fq) → Option (List (ℕ × List Fq)))
    (R : coordinator.Coordinator → Party.Lead → Prop) : Prop where
  new : ∀ task m b (hellos : Slice (Option (alloc.vec.Vec U8))), TaskIs task m → coordinator.Coordinator.new task b hellos ⦃ r =>
    (Serves O b m → Option.Rel R r (Party.lead O m (book b) (hellos.val.map (·.map (bytes ·.val))))) ∧ (¬ Serves O b m → r = none) ⦄
  noted : ∀ c d, R c d → book c.book = d.book ∧ d.book.Fits d.task.who.keys.length ∧ c.book.f.val = d.task.who.f ∧
    coordinator.Coordinator.impl.book c = .ok c.book
  merge : ∀ c d b, R c d → coordinator.Coordinator.merge c b ⦃ ok c' =>
    (Beside c.book b → ok = true ∧ Beside c.book c'.book ∧ R c' { d with book := d.book.merge (book b) d.task.who.f }) ∧
      (¬ Beside c.book b → ok = false ∧ c' = c) ⦄
  outgoing : ∀ c d, R c d → Room d → coordinator.Coordinator.outgoing c ⦃ r => deliveries r = d.outgoing ⦄
  incoming : ∀ c d (replies : alloc.vec.Vec (U32 × Option (alloc.vec.Vec U8))), R c d → Room d →
    (∀ a ∈ replies.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40) → coordinator.Coordinator.incoming c replies ⦃ e c' =>
      let s := d.incoming O H E Ends dec assemble (replies.val.map fun a => (a.1.val, a.2.map (bytes ·.val)))
      EventIs e s.1 ∧ R c' s.2 ⦄
  sign : ∀ c d (m : Slice U8) (parties : Slice U32) (approvals : Slice (alloc.vec.Vec U8)), R c d → Room d →
    m.val.length + (approvals.val.map (·.val.length)).sum < 2 ^ 40 → conduct.Coordinator.sign c m parties approvals ⦃ ok c' =>
      let s := d.sign O (bytes m.val) (nats parties.val) (approvals.val.map (bytes ·.val))
      ok = s.1 ∧ R c' s.2 ⦄
  left : ∀ c d, R c d → conduct.Coordinator.attempts_left c ⦃ n => n.val ≤ 64 ∧ (d.mode = .running → d.locked = true →
    (d.plan = .stop → n.val = 0) ∧ ∀ k, d.plan = .ask k → 0 < n.val) ⦄
  gifts : ∀ c d, R c d → 2 * d.batch.f < d.gifts.length → conduct.Coordinator.gifts c ⦃ r => deliveries r = d.parcels ⦄
  erasure : ∀ c d (receipts : Slice (alloc.vec.Vec U8)), R c d → (receipts.val.map (·.val.length)).sum < 2 ^ 40 →
    conduct.Coordinator.erasure_proof c receipts ⦃ r => r.map (bytes ·.val) =
      if 2 * d.batch.f < d.gifts.length then some (d.erasure (receipts.val.map (bytes ·.val))) else none ⦄
  begins : ∀ task m b (hellos : Slice (Option (alloc.vec.Vec U8))), TaskIs task m →
    coordinator.Coordinator.new task b hellos ⦃ r => ∀ c ∈ r, c.book.record = b.record ∧ c.book.f = b.f ⦄
  keeps : ∀ c d, R c d → Room d →
    (∀ replies : alloc.vec.Vec (U32 × Option (alloc.vec.Vec U8)), (∀ a ∈ replies.val, ∀ b ∈ a.2, b.val.length < 2 ^ 40) →
      coordinator.Coordinator.incoming c replies ⦃ _ c' => c'.book.record = c.book.record ∧ c'.book.f = c.book.f ⦄) ∧
    ∀ (m : Slice U8) (parties : Slice U32) (approvals : Slice (alloc.vec.Vec U8)), m.val.length + (approvals.val.map (·.val.length)).sum < 2 ^ 40 →
      conduct.Coordinator.sign c m parties approvals ⦃ _ c' => c'.book.record = c.book.record ∧ c'.book.f = c.book.f ⦄
/-- **The coordinator**, with a decoder that meets `Decodes` on distinct points below 256. -/
def Coordinates : Prop := ∃ dec, (∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 →
  Party.Decodes f n l (dec f n l)) ∧ ∃ R, Leads O dec R
/-- **Books.** A merge names by the `f` of the book. It changes nothing if a book is out of form, or if record, `f` or size differ. -/
def Books : Prop := (∀ record (n f : Usize), n.val ≤ 128 → coordinator.Book.new record n f ⦃ b => b.record = record ∧ b.f = f ∧
    book b = ⟨.replicate n.val false, .replicate n.val false, .replicate n.val false, []⟩ ⦄) ∧
  ∀ b c, coordinator.Book.merge b c ⦃ ok r =>
    (Beside b b ∧ Beside b c → ok = true ∧ Beside b r ∧ book r = (book b).merge (book c) b.f.val) ∧
      (¬ (Beside b b ∧ Beside b c) → ok = false ∧ r = b) ⦄
end Refine.Gyre
