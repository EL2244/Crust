import Refine.StatelessKeygen.Statement.Values
/-!
# Each reader takes back what its writer wrote

The claim is on the specification alone. Whole adds to Fits the lengths and ranges that the crate's types give.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust

/-- The reader p takes back each value with P from the front of any string. -/
def Back {α : Type} (p : Reads α) (w : α → Bytes) (P : α → Prop) : Prop := ∀ a, P a → ∀ x, p (w a ++ x) = some (a, x)
/-- Each string has n bytes. -/
def Each (n : ℕ) (l : List Bytes) : Prop := ∀ x ∈ l, x.length = n
/-- At most n values with P. -/
def UpTo {α : Type} (n : ℕ) (P : α → Prop) (l : List α) : Prop := l.length ≤ n ∧ ∀ a ∈ l, P a
def Vector14 (v : List Fq) : Prop := v.length ≤ 2 ^ 14
def Macs (t : List Bytes) : Prop := t.length = 4 ∧ Each 32 t
def Replies (r : List (List Fq)) : Prop := r.length = 4 ∧ ∀ v ∈ r, Vector14 v

def Hello.Whole (h : Hello) : Prop := h.Fits ∧ h.draw < 256 ∧ h.keys.length = 4
def Item.Whole (x : Item) : Prop := x.Fits ∧ x.hk.length = 64
def Header.Whole (h : Header) : Prop :=
  h.Fits ∧ h.draw < 256 ∧ h.table.length = 4 ∧ Each 64 h.table ∧ h.table[h.src]! = zeros 64 ∧ Each 64 h.hashes
def Listed.Whole : Listed → Prop := UpTo 4 Header.Whole
def Forward.Whole (w : Forward) : Prop := w.Fits ∧ w.list.length = 64 ∧ w.item.Whole
def Complaint.Whole (c : Complaint) : Prop :=
  c.src < 4 ∧ c.accused < 4 ∧ c.shown.elim Header.Whole (·.length = 3309) ∧ c.item.Whole ∧ c.seed.length = 64
def Window.Whole (w : Window) : Prop := w.Fits ∧ w.parties.length = 3
def Proof.Whole (p : Proof) : Prop := p.rounds.length ≤ 50
def Deals : List (Header × Item) → Prop := UpTo 6 fun x => x.1.Whole ∧ x.2.Whole
def Step.Whole : Step → Prop
  | .start | .signProof | .marks => True
  | .hellos l => UpTo 4 Hello.Whole l
  | .list L d f w => L.Whole ∧ Deals d ∧ UpTo 4 Forward.Whole f ∧ UpTo 64 Window.Whole w
  | .forward L h => L.Whole ∧ h.Whole
  | .commit c o w => (∀ x ∈ c, x.Fits) ∧ Vector14 o ∧ UpTo 64 Window.Whole w
  | .prove o w => Vector14 o ∧ UpTo 64 Window.Whole w
  | .ends l => UpTo 4 (fun x => x.1 < 4 ∧ x.2.1.Whole ∧ x.2.2.1.length = 32 ∧ ∀ s ∈ x.2.2.2, s.length = 3309) l
  | .cubes c e => c.Fits ∧ UpTo 4 (fun x => x.1 < 4 ∧ Vector14 x.2.1 ∧ x.2.2.length = 32) e
  | .key v t | .final v t => v.1 < 4 ∧ Vector14 v.2 ∧ Macs t
  | .tags P W => P < 4 ∧ W < 4
  | .repair L d f r s c => L.Whole ∧ Deals d ∧ UpTo 4 Forward.Whole f ∧ Replies r ∧ s.Fits ∧ c.Fits
  | .pairWith h x => h.Whole ∧ x.Whole
/-- The steps of Whole stand in their order, each within 2^18 bytes. -/
def Request.Whole : Request → Prop
  | .one s => s.Whole
  | .on v s => v.length = 64 ∧ s.Whole
  | .whole l => 2 ≤ l.length ∧ l.length ≤ 7 ∧ ∀ x ∈ l.zipIdx, x.1.Whole ∧ x.1.bytes.length ≤ 2 ^ 18 ∧
    ∃ b ∈ x.1.bytes.head?, InOrder b.val x.2 l.length
def Reply.Whole : Reply → Prop
  | .hello h => h.Whole
  | .deal h l => h.Whole ∧ UpTo 3 Item.Whole l
  | .accept s p => s.length = 3309 ∧ UpTo 64 Vector14 p
  | .complaint c => c.Whole
  | .missing l => UpTo 12 (fun x => x.1 < 4 ∧ x.2 < 4) l
  | .forward w => w.Whole
  | .commit s p => (∀ x ∈ s, x.length = 3309) ∧ UpTo 64 Vector14 p
  | .proof p t => p.Whole ∧ Macs t
  | .complain l => UpTo 4 (· < 4) l
  | .proofSig s => s.length = 3309
  | .ends v t | .vector v t => Vector14 v ∧ Macs t
  | .final s g => s.length = 3309 ∧ UpTo 12 Given.Fits g
  | .given g => g.Fits
  | .marks m c l => (∀ x ∈ m, x.1.Whole ∧ x.2.Fits) ∧ (∀ x ∈ c, x.1.Whole ∧ x.2.Fits) ∧
    ∀ x ∈ l, x.1.Whole ∧ Replies x.2.1 ∧ x.2.2.Fits
def Delivery.Whole (d : Delivery) : Prop := d.finals.Fits ∧ UpTo 12 Given.Fits d.given
def Published.Whole (x : Published) : Prop := x.kd.length = 64 ∧ x.ρ.length = 32 ∧ x.t.length ≤ 1536 ∧ x.finals.Fits

/-- Party j holds bytes exactly at the places that the list needs. -/
def HeldAt (j : ℕ) (L : Listed) (b : Held) : Prop :=
  L.Whole ∧ ∀ i l, ((b i l).isSome ↔ (i, l) ∈ needed L j) ∧ ∀ y ∈ b i l, y.length = 32
/-- Sets stand at the givers' places, and two sets of one hash are equal. -/
def Last.Whole (j : ℕ) (l : Last) : Prop := Replies l.replies ∧ l.finals.Fits ∧
  (∀ W g, ∀ x ∈ l.sets W g, W ∈ others j j ∧ g ∈ others j W ∧ IsSet x.1 ∧ x.2.length = 64) ∧
  ∀ W, ∀ x ∈ l.sets W (givers j W).1, ∀ y ∈ l.sets W (givers j W).2, x.2 = y.2 → x = y
structure Disk.Whole (d : Disk) : Prop where
  head : d.rules < 2 ^ 32 ∧ d.π.length = 64 ∧ d.me < 4 ∧ d.draw < 4 ∧ d.σ.length = 64
  named : d.named.length ≤ 64 ∧ Each 64 d.named
  parts : ∀ j, ∀ x ∈ d.parts j, j ∈ others d.me d.me ∧ x.draw < 256 ∧ x.p.length = 32
  mark : ∀ m ∈ d.mark, HeldAt d.me m.1 m.2.1 ∧ m.2.2.Fits
  commits : ∀ m ∈ d.commits, HeldAt d.me m.1 m.2.1 ∧ m.2.2.Fits
  last : ∀ l ∈ d.last, l.Whole d.me

/-- **Round trips.** -/
structure RoundTrips : Prop where
  hello : Back Hello.read Hello.bytes Hello.Whole
  item : Back Item.read Item.bytes Item.Whole
  header : Back Header.read Header.bytes Header.Whole
  list : Back Listed.read Listed.bytes Listed.Whole
  forward : Back Forward.read Forward.bytes Forward.Whole
  complaint : Back Complaint.read Complaint.bytes Complaint.Whole
  certificate : Back Certificate.read Certificate.bytes Certificate.Fits
  window : Back Window.read Window.bytes Window.Whole
  proof : Back Proof.read Proof.bytes Proof.Whole
  given : Back Given.read Given.bytes Given.Fits
  step : Back Step.read Step.bytes Step.Whole
  request : ∀ r : Request, r.Whole → Request.read r.bytes = some r
  reply : Back Reply.read Reply.bytes Reply.Whole
  delivery : Back Delivery.read Delivery.bytes Delivery.Whole
  /-- A stamp comes off, and a delivery with none is read as it stands. -/
  stamps : (∀ s x, s.length = 32 → unstamped (stamped s x) = x) ∧ (∀ r : Request, unstamped r.bytes = r.bytes) ∧
    ∀ d : Delivery, d.Whole → unstamped d.bytes = d.bytes
  published : Back Published.read Published.bytes Published.Whole
  disk : ∀ (C : Calls) (d : Disk), d.Whole → C.readDisk (C.diskBytes d) = .ok d

end Refine.StatelessKeygen
