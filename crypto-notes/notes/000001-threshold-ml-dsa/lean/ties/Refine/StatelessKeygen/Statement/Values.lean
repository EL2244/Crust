import Rust.NunatakStatelessKeygen.Types
import Rust.NunatakStatelessKeygen.Models
import Refine.StatelessKeygen.Statement.Party
/-!
# The crate's values, read as values of the specification

On values with Fits and Good, each reading of a message or a disk forgets nothing but the widths of words. IsView and IsFinal leave out parts of a state that no
later step uses, such as ρ and the values of the factors in a run. Fits and Good name the sizes and ranges that readers give and states keep.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless
open Refine.Stateless (Brief IsRows IsLasting)
open Refine.Nunatak (Rule RustTag)

/-! ## Messages -/

def vals (l : List U32) : List Fq := l.map fun x => (x.val : Fq)
def Low (l : List U32) : Prop := ∀ x ∈ l, x.val < q
/-- The words l hold the first n values of f. -/
def Has (n : ℕ) (l : List U32) (f : ℕ → Fq) : Prop := Low l ∧ vals l = first n f
def vectors (l : List (alloc.vec.Vec U32)) : List (List Fq) := l.map (vals ·.val)
/-- Vectors of at most 2^14 values below q. -/
def GoodVector (v : alloc.vec.Vec U32) : Prop := Low v.val ∧ v.val.length ≤ 2 ^ 14
def elem (x : extension.Fq16) : K := K.mk fun i => ((x.val[i]!).val : Fq)
def strings {N : Usize} (l : List (Std.Array U8 N)) : List Bytes := l.map (bytes ·.val)
def tagged (l : List RustTag) : Bytes := l.flatMap fun t => t.val.flatMap (le 3 ·.val)
def toSigs (s : alloc.vec.Vec (Usize × alloc.vec.Vec U8)) : Sigs := s.val.map fun x => (x.1.val, bytes x.2.val)
def toPurpose (u : keygen.seeds.Purpose) : Purpose := ⟨bytes u.task.val, owned u.identities.val, u.rules.val⟩
def toHello (h : keygen.seeds.Hello) : Hello := ⟨h.from.val, h.draw.val, owned h.keys.val, bytes h.sig.val⟩
def toItem (x : keygen.seeds.Item) : Item := ⟨x.to.val, bytes x.key_hash.val, bytes x.ct.val, bytes x.masked.val⟩
def toHeader (h : keygen.seeds.Header) : Header :=
  ⟨h.from.val, h.draw.val, strings h.table.val, strings h.hashes.val, bytes h.sig.val⟩
def toList (l : alloc.vec.Vec keygen.seeds.Header) : Listed := l.val.map toHeader
def toDeals (l : List (keygen.seeds.Header × keygen.seeds.Item)) : List (Header × Item) :=
  l.map fun x => (toHeader x.1, toItem x.2)
def toForward (w : keygen.seeds.Forward) : Forward := ⟨w.from.val, bytes w.list.val, toItem w.item, bytes w.sig.val⟩
def toComplaint (c : keygen.seeds.Complaint) : Complaint :=
  ⟨c.by.val, c.accused.val, c.header.elim (.inr (c.forward.elim [] (bytes ·.val))) (.inl ∘ toHeader), toItem c.item,
    bytes c.seed.val⟩
def toCertificate (c : keygen.seeds.Certificate) : Certificate := ⟨toSigs c.accepts, bytes c.key.val, bytes c.sig.val⟩
def toWindow (w : engine.Window) : Window := ⟨w.segment.val, w.lo.val, w.hi.val, nats w.parties.val⟩
def toProof (p : engine.Proof) : Proof := ⟨elem p.nu, p.rounds.val.map elem⟩
def toGiven (g : keygen.wire.Given) : Given := ⟨g.from.val, g.to.val, g.about.val, g.full, bytes g.body.val⟩
def toShown (x : Usize × engine.Proof × Std.Array U8 32#usize × Option (alloc.vec.Vec U8)) : Shown :=
  (x.1.val, toProof x.2.1, bytes x.2.2.1.val, x.2.2.2.map (bytes ·.val))
def toEnds (x : Usize × alloc.vec.Vec U32 × Std.Array U8 32#usize) : ℕ × List Fq × Bytes :=
  (x.1.val, vals x.2.1.val, bytes x.2.2.val)
def toPairs (l : List (Usize × Usize)) : List (ℕ × ℕ) := l.map fun x => (x.1.val, x.2.val)
/-- A single step. At and Whole are no steps (GoodStep). -/
def toStep : keygen.wire.Request → Step
  | .Start => .start
  | .Hellos l => .hellos (l.val.map toHello)
  | .List L d f w => .list (toList L) (toDeals d.val) (f.val.map toForward) (w.val.map toWindow)
  | .Forward L h => .forward (toList L) (toHello h)
  | .Commit c o w => .commit (c.map toCertificate) (vals o.val) (w.val.map toWindow)
  | .Prove o w => .prove (vals o.val) (w.val.map toWindow)
  | .Ends l => .ends (l.val.map toShown)
  | .SignProof => .signProof
  | .Cubes c e => .cubes (toSigs c) (e.val.map toEnds)
  | .Key v t => .key (v.1.val, vals v.2.val) (strings t.val)
  | .Final v t => .final (v.1.val, vals v.2.val) (strings t.val)
  | .Tags P W => .tags P.val W.val
  | .Repair L d f r s c => .repair (toList L) (toDeals d.val) (f.val.map toForward) (vectors r.val) (toSigs s) (toSigs c)
  | .PairWith h x => .pairWith (toHeader h) (toItem x)
  | .Marks | .At .. | .Whole _ => .marks
def toRequest : keygen.wire.Request → Request
  | .At v s => .on (bytes v.val) (toStep s)
  | .Whole l => .whole (l.val.map toStep)
  | s => .one (toStep s)
def toReply : keygen.wire.Reply → Reply
  | .Hello h => .hello (toHello h)
  | .Deal d => .deal (toHeader d.header) (d.items.val.map toItem)
  | .Accept s p => .accept (bytes s.val) (vectors p.val)
  | .Complaint c => .complaint (toComplaint c)
  | .Missing l => .missing (toPairs l.val)
  | .Forward w => .forward (toForward w)
  | .Commit s p => .commit (s.map (bytes ·.val)) (vectors p.val)
  | .Proof p t => .proof (toProof p) (strings t.val)
  | .Complain l => .complain (nats l.val)
  | .ProofSig s => .proofSig (bytes s.val)
  | .Ends v t => .ends (vals v.val) (strings t.val)
  | .Vector v t => .vector (vals v.val) (strings t.val)
  | .Final s g => .final (bytes s.val) (g.val.map toGiven)
  | .Given g => .given (toGiven g)
  | .Marks m c l => .marks (m.map fun x => (toList x.1, toCertificate x.2)) (c.map fun x => (toList x.1, toSigs x.2))
      (l.map fun x => (toList x.1, vectors x.2.1.val, toSigs x.2.2))
def toDelivery (d : keygen.wire.Delivery) : Delivery := ⟨toSigs d.finals, d.given.val.map toGiven, d.last⟩
def toPublished (x : keygen.published.Published) : Published := ⟨bytes x.kd.val, bytes x.rho.val, vals x.t.val, toSigs x.finals⟩

/-! ## The sizes of Table 15 of specs/nunatak-stateless.md -/

def Sigs.Fits (s : Sigs) : Prop := s.length ≤ 4 ∧ ∀ x ∈ s, x.1 < 4 ∧ x.2.length = 3309
def Hello.Fits (h : Hello) : Prop :=
  h.src < 4 ∧ (∀ i < 4, h.keys[i]!.length = if i = h.src then 0 else 1568) ∧ h.sig.length = 3309
def Item.Fits (x : Item) : Prop := x.dest < 4 ∧ x.ct.length = 1568 ∧ x.masked.length ≤ 256
def Header.Fits (h : Header) : Prop := h.src < 4 ∧ h.hashes.length ≤ 3 ∧ h.sig.length = 3309
def Listed.Fits (L : Listed) : Prop := L.length ≤ 4 ∧ ∀ h ∈ L, h.Fits
def Forward.Fits (w : Forward) : Prop := w.src < 4 ∧ w.item.Fits ∧ w.sig.length = 3309
def Certificate.Fits (c : Certificate) : Prop := c.accepts.Fits ∧ c.key.length = 1952 ∧ c.sig.length = 3309
def Window.Fits (w : Window) : Prop := w.Sound ∧ w.round < 256 ∧ w.hi < 2 ^ 32
def Given.Fits (g : Given) : Prop := g.src < 4 ∧ g.dest < 4 ∧ g.about < 4 ∧ g.body.length ≤ 2 ^ 17
def GoodWindows (l : List engine.Window) : Prop := l.length ≤ 64 ∧ ∀ w ∈ l, (toWindow w).Fits
def GoodProof (p : engine.Proof) : Prop := Low p.nu.val ∧ p.rounds.val.length ≤ 50 ∧ ∀ x ∈ p.rounds.val, Low x.val
/-- A complaint shows a header or a signature, and not both. -/
def GoodComplaint (c : keygen.seeds.Complaint) : Prop :=
  c.by.val < 4 ∧ c.accused.val < 4 ∧ (toItem c.item).Fits ∧ match c.header, c.forward with
    | some h, none => (toHeader h).Fits
    | none, some s => s.val.length = 3309
    | _, _ => False
def GoodDeals (d : List (keygen.seeds.Header × keygen.seeds.Item)) : Prop :=
  d.length ≤ 6 ∧ ∀ x ∈ d, (toHeader x.1).Fits ∧ (toItem x.2).Fits
def GoodForwards (f : List keygen.seeds.Forward) : Prop := f.length ≤ 4 ∧ ∀ w ∈ f, (toForward w).Fits
def GoodGiven (g : List keygen.wire.Given) : Prop := g.length ≤ 12 ∧ ∀ x ∈ g, (toGiven x).Fits
def GoodReplies (r : List (alloc.vec.Vec U32)) : Prop := r.length = 4 ∧ ∀ v ∈ r, GoodVector v
def GoodPoints (p : List (alloc.vec.Vec U32)) : Prop := p.length ≤ 64 ∧ ∀ v ∈ p, GoodVector v
def GoodStep : keygen.wire.Request → Prop
  | .Start | .SignProof | .Marks => True
  | .Hellos l => l.val.length ≤ 4 ∧ ∀ h ∈ l.val, (toHello h).Fits
  | .List L d f w => (toList L).Fits ∧ GoodDeals d.val ∧ GoodForwards f.val ∧ GoodWindows w.val
  | .Forward L h => (toList L).Fits ∧ (toHello h).Fits
  | .Commit c o w => (∀ x ∈ c, (toCertificate x).Fits) ∧ GoodVector o ∧ GoodWindows w.val
  | .Prove o w => GoodVector o ∧ GoodWindows w.val
  | .Ends l => l.val.length ≤ 4 ∧ ∀ x ∈ l.val, x.1.val < 4 ∧ GoodProof x.2.1 ∧ ∀ s ∈ x.2.2.2, s.val.length = 3309
  | .Cubes c e => (toSigs c).Fits ∧ e.val.length ≤ 4 ∧ ∀ x ∈ e.val, x.1.val < 4 ∧ GoodVector x.2.1
  | .Key v _ | .Final v _ => v.1.val < 4 ∧ GoodVector v.2
  | .Tags P W => P.val < 4 ∧ W.val < 4
  | .Repair L d f r s c =>
    (toList L).Fits ∧ GoodDeals d.val ∧ GoodForwards f.val ∧ GoodReplies r.val ∧ (toSigs s).Fits ∧ (toSigs c).Fits
  | .PairWith h x => (toHeader h).Fits ∧ (toItem x).Fits
  | .At .. | .Whole _ => False
def GoodRequest : keygen.wire.Request → Prop
  | .At _ s => GoodStep s
  | .Whole l => l.val.length ≤ 7 ∧ ∀ s ∈ l.val, GoodStep s
  | s => GoodStep s
def GoodReply : keygen.wire.Reply → Prop
  | .Hello h => (toHello h).Fits
  | .Deal d => (toHeader d.header).Fits ∧ d.items.val.length ≤ 3 ∧ ∀ x ∈ d.items.val, (toItem x).Fits
  | .Accept s p => s.val.length = 3309 ∧ GoodPoints p.val
  | .Complaint c => GoodComplaint c
  | .Missing l => l.val.length ≤ 12 ∧ ∀ x ∈ l.val, x.1.val < 4 ∧ x.2.val < 4
  | .Forward w => (toForward w).Fits
  | .Commit s p => (∀ x ∈ s, x.val.length = 3309) ∧ GoodPoints p.val
  | .Proof p _ => GoodProof p
  | .Complain l => l.val.length ≤ 4 ∧ ∀ x ∈ l.val, x.val < 4
  | .ProofSig s => s.val.length = 3309
  | .Ends v _ | .Vector v _ => GoodVector v
  | .Final s g => s.val.length = 3309 ∧ GoodGiven g.val
  | .Given g => (toGiven g).Fits
  | .Marks m c l => (∀ x ∈ m, (toList x.1).Fits ∧ (toCertificate x.2).Fits) ∧ (∀ x ∈ c, (toList x.1).Fits ∧ (toSigs x.2).Fits) ∧
      ∀ x ∈ l, (toList x.1).Fits ∧ GoodReplies x.2.1.val ∧ (toSigs x.2.2).Fits

/-! ## The disk -/

def toHeld (b : keygen.seeds.Bytes) : Held := fun i l =>
  if i < 4 ∧ l < 4 ∧ (b.held.val[i]!).val[l]! then some (bytes ((b.b.val[i]!).val[l]!).val) else none
/-- A place that holds no contribution holds zeros. -/
def GoodHeld (b : keygen.seeds.Bytes) : Prop := ∀ i < 4, ∀ l < 4, bytes ((b.b.val[i]!).val[l]!).val = (toHeld b).get (i, l)
def toPart (x : keygen.seeds.Part) : Part := ⟨x.draw.val, bytes x.p.val⟩
def toParts (a : Std.Array (Option keygen.seeds.Part) 4#usize) : Parts := fun i => a.val[i]?.join.map toPart
def toKeys (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) : ℕ → Option Bytes := fun i => a.val[i]?.join.map (bytes ·.val)
abbrev RustSets := Std.Array (Std.Array (alloc.vec.Vec RustTag) 4#usize) 4#usize
abbrev RustSums := Std.Array (Std.Array (Option (Std.Array U8 64#usize)) 4#usize) 4#usize
def toSets (t : RustSets) (s : RustSums) : Sets := fun W g =>
  if W < 4 ∧ g < 4 then ((s.val[W]!).val[g]!).map fun h => (tagged ((t.val[W]!).val[g]!).val, bytes h.val) else none
/-- A set stands exactly where a hash is stored, and has 2816 tags with values below q. The hash is not tested against the set. -/
def GoodSets (t : RustSets) (s : RustSums) : Prop := ∀ W < 4, ∀ g < 4, let u := ((t.val[W]!).val[g]!).val
  if (s.val[W]!).val[g]! = none then u = [] else u.length = 2816 ∧ ∀ x ∈ u, Low x.val
def toLast (l : keygen.disk.Last) : Last := ⟨vectors l.replies.val, toSigs l.finals, toSets l.tags l.sums, l.finished⟩
def GoodLast (l : keygen.disk.Last) : Prop := GoodReplies l.replies.val ∧ (toSigs l.finals).Fits ∧ GoodSets l.tags l.sums
def toDisk (d : keygen.disk.Disk) : Disk :=
  ⟨d.rules.val, bytes d.purpose.val, d.me.val, d.draw.val, d.lost, bytes d.sigma.val, strings d.named.val, toParts d.parts,
    d.marked.map fun m => (toList m.list, toHeld m.bytes, toCertificate m.certificate),
    d.committed.map fun m => (toList m.list, toHeld m.bytes, toSigs m.commits), d.last.map toLast⟩
structure GoodDisk (d : keygen.disk.Disk) : Prop where
  me : d.me.val < 4
  named : d.named.val.length ≤ 64
  mark : ∀ m ∈ d.marked, (toList m.list).Fits ∧ GoodHeld m.bytes ∧ (toCertificate m.certificate).Fits
  commits : ∀ m ∈ d.committed, (toList m.list).Fits ∧ GoodHeld m.bytes ∧ (toSigs m.commits).Fits
  last : ∀ l ∈ d.last, GoodLast l

/-! ## A party -/

def IsRound (x : engine.Product) (R : Round) : Prop :=
  Has 5635 x.x.val R.x ∧ Has 5635 x.y.val R.y ∧ Has 5635 x.mask.val R.m ∧ Has 5635 x.zero.val R.z
/-- The seeds of the sets that hold party j. -/
def IsSeeds (j : ℕ) (a : Std.Array (Std.Array U8 32#usize) 4#usize) (k : ℕ → Bytes) : Prop :=
  ∀ l < 4, l ≠ j → bytes (a.val[l]!).val = k l
variable (E : Setting)
/-- A run holds the view v of the party p, and what follows from it. -/
structure IsView (p : Party) (r : keygen.Run) (v : View) : Prop where
  list : toList r.list = v.list ∧ v.list.Fits ∧ toHeld r.held.bytes = v.bytes ∧ GoodHeld r.held.bytes
  names : bytes r.lambda.val = E.lambda v.list ∧ bytes r.kd0.val = E.kd0 (E.lambda v.list)
  keys : IsSeeds p.disk.me r.seeds (E.seeds v) ∧ toKeys r.pair = E.pair p v
  views : bytes r.v0.val = E.U₀ v ∧ bytes r.v1.val = E.U₁ v ∧ bytes r.v2.val = v.U₂ ∧ bytes r.ctx.val = v.ctx ∧
    bytes r.v3.val = v.U₃
  rounds : List.Forall₂ IsRound r.products.val (first (if v.o₁ = none then 1 else 2) (E.rounds p.disk.me v))
  o₁ : ∀ o ∈ v.o₁, vals r.o1.val = o ∧ Low r.o1.val ∧ o.length = 5635
  values : vectors [r.o2, r.ends, r.vector, r.t_vector, r.o3] = [v.o₂, v.ends, v.cubes, v.t, v.o₃] ∧
    ∀ x ∈ [r.o2, r.ends, r.vector, r.t_vector, r.o3], GoodVector x
  windows : r.windows.val.map toWindow = v.ws ∧ GoodWindows r.windows.val
  proofs : r.proof.map toProof = v.proof ∧ r.proofs.val.map toProof = v.proofs ∧
    ∀ x ∈ r.proof.toList ++ r.proofs.val, GoodProof x
  proved : v.proof ≠ none → nats r.provers.val = provers v.ws ∧ elem r.gamma = E.challenge v.ctx ∧ Low r.gamma.val ∧
    Cover v.ws ∧ v.o₁ ≠ none ∧ v.o₂.length = 5635
  ended : v.ends ≠ [] → v.proof ≠ none ∧ v.proofs.length = (provers v.ws).length
  cubed : v.cubes ≠ [] → v.cubes.length = 5655 ∧ v.o₁ ≠ none ∧ v.o₂.length = 5635
  keyed : v.t ≠ [] → v.t.length = 1536 ∧ r.factors.isSome ∧ v.o₃.length = 5655 ∧ v.o₁ ≠ none ∧ v.o₂.length = 5635
  bound : v.cubes ≠ [] ∨ v.t ≠ [] → p.disk.commits ≠ none
/-- What a party holds of its final state f, beside the disk d. -/
structure IsFinal (d : Disk) (x : keygen.Done) (f : Final) : Prop where
  names : bytes x.kd.val = f.kd ∧ bytes x.kd0.val = f.kd0 ∧ bytes x.body.val = E.body f ∧ bytes x.cookie.val = E.cookie d.σ f.kd
  key : f.ρ.length = 32 ∧ bytes x.pk.val = publicKey f.ρ f.t ∧ IntsAre x.t0.val (low fun i => f.t[i.val]!)
  pieces : ∀ l < 4, l ≠ d.me → Has 2816 (x.pieces.val[l]!).val (f.piece l)
  seeds : IsSeeds d.me x.seeds f.seed ∧ bytes (x.seeds.val[d.me]!).val = zeros 32
  pairs : toKeys x.pair = E.signingPair d f ∧ strings x.names.val = four (E.pairName d f)
/-- Both are absent, or both stand in the relation. -/
def Both {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False
/-- **The crate's party x holds the state p** of a party of the purpose E. -/
structure Holds (x : keygen.Party) (p : Party) : Prop where
  purpose : owned x.ids.val = E.ids ∧ bytes x.purpose.val = E.π ∧ p.disk.π = E.π ∧ p.disk.rules = E.rules
  own : x.me = x.disk.me ∧ bytes x.sk.val = p.sk
  disk : toDisk x.disk = p.disk ∧ GoodDisk x.disk
  served : ∀ i < 4, strings (x.served.val[i]!).val = p.served i ∧ (p.served i).length ≤ 4
  view : Both (IsView E p) x.run p.view
  final : Both (IsFinal E p.disk) x.done p.final
  last : (p.final.isSome ↔ p.disk.last.isSome) ∧ ∀ l ∈ p.disk.last, RepliesFit l.replies ∧ l.finals.Distinct
  /-- A final state stands beside commits and names the party among the signers of its final signatures. -/
  signed : ∀ l ∈ p.disk.last, p.disk.commits ≠ none ∧ p.disk.me ∈ l.finals.map (·.1)

/-! ## The outside calls -/

/-- The outside calls return the values of C, with the lengths of FIPS 203 and 204, and the streams that are read by
rejection hold enough values below q. A stream is squeezed from one state of Keccak, so no random function in place of prf or
coin meets this law. -/
structure Laws [Outside] (C : Calls) : Prop where
  rules : oracle.RULES ⦃ v => v.val = C.rules ⦄
  viewAt : ∀ v p x, Brief p → Brief x → oracle.view_at v p x ⦃ r =>
    bytes r.val = .ofFn (C.view v.val (bytes p.val) (bytes x.val)) ⦄
  view : ∀ p x, Brief p → Brief x → oracle.view p x ⦃ r => bytes r.val = .ofFn (C.view C.rules (bytes p.val) (bytes x.val)) ⦄
  prf : ∀ k p x, Brief p → Brief x → oracle.prf k p x ⦃ s =>
    Mldsa.Gives s (C.prf (bytes k.val) (bytes p.val) (bytes x.val)) 0 ⦄
  derive : ∀ k p x, Brief p → Brief x → oracle.derive k p x ⦃ r =>
    bytes r.val = Mldsa.read (C.prf (bytes k.val) (bytes p.val) (bytes x.val)) 0 32 ⦄
  mac : ∀ k p x, Brief p → Brief x → oracle.mac k p x ⦃ r =>
    bytes r.val = .ofFn (C.mac (bytes k.val) (bytes p.val) (bytes x.val)) ⦄
  coin : ∀ h, oracle.coin_stream h ⦃ s => Mldsa.Gives s (C.coin (bytes h.val)) 0 ⦄
  lasting : ∀ k d v w, oracle.lasting k d v w ⦃ r => let y := C.lasting (bytes k.val) (bytes d.val) v.val w.val
    IsRows r.1.val y.1 ∧ IsLasting r.2.val y.2 ⦄
  uniform : ∀ s f i v, Mldsa.Gives s f i → Rule.modq.Serves f i v.val.length → nunatak.hash.uniform s v ⦃ s' w =>
    nats w.val = .ofFn (fun k : Fin v.val.length => Rule.modq.kept f i k) ∧ Mldsa.Gives s' f (Rule.modq.place f i v.val.length) ⦄
  plenty : (∀ k x, k.length = 32 → Rule.modq.Serves (C.F k "rand" x) 0 5635) ∧
    ∀ h, h.length = 64 → Rule.modq.Serves (C.coin h) 0 16
  kemKey : ∀ s, ext.kem_public s ⦃ r => bytes r.val = C.kemKey (bytes s.val) ∧ r.val.length = 1568 ⦄
  kemValid : ∀ k, ext.kem_valid k ⦃ r => r = C.kemValid (bytes k.val) ⦄
  encaps : ∀ k c, ext.encapsulate k c ⦃ r => r.map (fun y => (bytes y.1.val, bytes y.2.val)) = C.encaps (bytes k.val) (bytes c.val) ∧
    ∀ y ∈ r, y.1.val.length = 1568 ⦄
  decaps : ∀ s c, ext.decapsulate s c ⦃ r => r.map (bytes ·.val) = C.decaps (bytes s.val) (bytes c.val) ⦄
  nameOf : ∀ k, Brief k → ext.identity_hash k ⦃ r => bytes r.val = C.nameOf (bytes k.val) ⦄
  secretName : ∀ k, ext.secret_hash k ⦃ r => r.map (bytes ·.val) = C.secretName (bytes k.val) ⦄
  sign : ∀ k p d, ext.sign k p d ⦃ r =>
    r.map (bytes ·.val) = C.sign (bytes k.val) (bytes p.val) (bytes d.val) ∧ ∀ s ∈ r, s.val.length = 3309 ⦄
  verify : ∀ k d s, ext.verify k d s ⦃ r => r = C.verify (bytes k.val) (bytes d.val) (bytes s.val) ⦄

end Refine.StatelessKeygen
