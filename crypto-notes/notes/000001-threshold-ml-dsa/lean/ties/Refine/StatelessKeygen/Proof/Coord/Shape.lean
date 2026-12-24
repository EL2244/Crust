import Refine.StatelessKeygen.Statement.Coordinator
import Refine.StatelessKeygen.Proof.Base
/-! # The invariant of the coordinator

Shape B c holds the sizes and ranges that exclude a panic, with each counter and each list that grows bound by B. Once S c c'
says that a certificate is not signed again between c and c', for the set S of certificates shown in replies. -/
noncomputable section
namespace Refine.StatelessKeygen.Coord
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless keygen.coordinator

abbrev RustSigned := Std.Array (Option (alloc.vec.Vec U8)) 4#usize
abbrev RustVectors := Std.Array (Option (alloc.vec.Vec U32 × Std.Array (Std.Array U8 32#usize) 4#usize)) 4#usize
def GoodSigned (s : RustSigned) : Prop := ∀ x ∈ s.val, ∀ y ∈ x, y.val.length = 3309
def GoodVectors (v : RustVectors) : Prop := ∀ x ∈ v.val, ∀ y ∈ x, GoodVector y.1
def GoodAsk : Ask → Prop
  | .Forward j => j.val < 4
  | .Tags p w => p.val < 4 ∧ w.val < 4
  | _ => True
/-- At most four windows inside the values. -/
def Cut (l : List engine.Window) : Prop := l.length ≤ 4 ∧ ∀ w ∈ l, (toWindow w).Fits ∧ w.hi.val ≤ 5635
/-- The points of party j have the number and the lengths of the windows that hold it. -/
def Shaped (l : List engine.Window) (j : ℕ) (p : List (alloc.vec.Vec U32)) : Prop :=
  p.map (·.val.length) = (l.filter (j ∈ nats ·.parties.val)).map fun w => w.hi.val - w.lo.val
structure GoodDealt (B : ℕ) (d : Dealt) : Prop where
  hellos : ∀ x ∈ d.hellos.val, ∀ h ∈ x, (toHello h).Fits
  headers : ∀ x ∈ d.headers.val, ∀ h ∈ x, (toHeader h).Fits
  version : ∀ x ∈ d.version.val, x.val ≤ B
  items : ∀ a ∈ d.items.val, ∀ v ∈ a.val, v.val.length ≤ B ∧ ∀ x ∈ v.val, (toHeader x.1).Fits ∧ (toItem x.2).Fits
structure GoodChosen (B : ℕ) (c : Chosen) : Prop where
  list : (toList c.list).Fits
  signed : GoodSigned c.accepts ∧ GoodSigned c.commits
  certificate : ∀ x ∈ c.certificate, (toCertificate x).Fits
  endings : ∀ x ∈ c.endings.val, ∀ y ∈ x, GoodSigned y.2
  forwards : ∀ v ∈ c.forwards.val, v.val.length ≤ B ∧ ∀ w ∈ v.val, (toForward w).Fits
structure GoodCheck (c : Check) : Prop where
  proofs : ∀ x ∈ c.proofs.val, ∀ y ∈ x, GoodProof y.1
  sigs : GoodSigned c.sigs
  ends : GoodVectors c.ends
structure GoodCircuit (c : Circuit) : Prop where
  windows : ∀ v ∈ c.windows.val, Cut v.val
  points : ∀ r < 2, ∀ j < 4, ∀ p ∈ (c.points.val[r]!).val[j]!, GoodPoints p.val ∧ Shaped (c.windows.val[r]!).val j p.val
  opened : (∀ v ∈ c.opened.val, GoodVector v) ∧ GoodVector c.o3 ∧ GoodVector c.tee
  check : GoodCheck c.check
  vectors : GoodVectors c.cubes ∧ GoodVectors c.tees
  finals : GoodSigned c.finals
structure GoodEnding (B : ℕ) (e : Ending) : Prop where
  given : e.given.val.length ≤ B ∧ ∀ g ∈ e.given.val, (toGiven g).Fits
  wanted : e.wanted.val.length ≤ B ∧ ∀ x ∈ e.wanted.val, x.1.val < 4 ∧ x.2.1.val < 4 ∧ x.2.2.val < 4
  tries : ∀ x ∈ e.tries.val, x.val ≤ B
  repairing : ∀ l ∈ e.repairing, l.val < 4
  rounds : e.forward_rounds.val ≤ B
structure Shape (B : ℕ) (c : Coordinator) : Prop where
  key : c.key.val.length = 1952
  asked : ∀ x ∈ c.asked.val, ∀ a ∈ x, GoodAsk a
  replies : ∀ x ∈ c.replies.val, ∀ r ∈ x, GoodReply r
  shown : c.shown.val.length ≤ 4 ∧ ∀ h ∈ c.shown.val, (toHello h).Fits
  misses : ∀ x ∈ c.misses.val, x.val ≤ B
  fails : ∀ a ∈ c.fails.val, ∀ x ∈ a.val, x.val ≤ B
  dealt : GoodDealt B c.dealt
  chosen : GoodChosen B c.chosen
  circuit : GoodCircuit c.circuit
  ending : GoodEnding B c.ending
  counts : c.rounds.val ≤ B ∧ c.counts.lists.val ≤ B ∧ c.counts.repeats.val ≤ B ∧ c.counts.complaints.val ≤ B
  refusals : c.refusals.val.length ≤ 256

theorem Shape.mono {B B' : ℕ} {c : Coordinator} (h : Shape B c) (hB : B ≤ B') : Shape B' c where
  key := h.key
  asked := h.asked
  replies := h.replies
  shown := h.shown
  misses := fun x hx => (h.misses x hx).trans hB
  fails := fun a ha x hx => (h.fails a ha x hx).trans hB
  dealt := ⟨h.dealt.hellos, h.dealt.headers, fun x hx => (h.dealt.version x hx).trans hB,
    fun a ha v hv => ⟨(h.dealt.items a ha v hv).1.trans hB, (h.dealt.items a ha v hv).2⟩⟩
  chosen := ⟨h.chosen.list, h.chosen.signed, h.chosen.certificate, h.chosen.endings,
    fun v hv => ⟨(h.chosen.forwards v hv).1.trans hB, (h.chosen.forwards v hv).2⟩⟩
  circuit := h.circuit
  ending := ⟨⟨h.ending.given.1.trans hB, h.ending.given.2⟩, ⟨h.ending.wanted.1.trans hB, h.ending.wanted.2⟩,
    fun x hx => (h.ending.tries x hx).trans hB, h.ending.repairing, h.ending.rounds.trans hB⟩
  counts := ⟨h.counts.1.trans hB, h.counts.2.1.trans hB, h.counts.2.2.1.trans hB, h.counts.2.2.2.trans hB⟩
  refusals := h.refusals

/-- The certificates of the waiting replies lie in S. -/
def Within (S : keygen.seeds.Certificate → Prop) (c : Coordinator) : Prop := ∀ x, ShownTo c x → S x
/-- The certificate of a reply lies in S. -/
def WithinReply (S : keygen.seeds.Certificate → Prop) (r : Option keygen.wire.Reply) : Prop :=
  ∀ L x y z, r = some (.Marks (some (L, x)) y z) → S x
/-- Named parties stay named, and the identities, π, the key and the source of stamps stay. -/
def Named (c c' : Coordinator) : Prop :=
  (∀ j < 4, c.named.val[j]! = true → c'.named.val[j]! = true) ∧ c'.ids = c.ids ∧ (c'.pi, c'.key, c'.stamps) = (c.pi, c.key, c.stamps)
theorem Named.of_eq {c c' : Coordinator} (n : c'.named = c.named) (i : c'.ids = c.ids := by rfl) (p : (c'.pi, c'.key, c'.stamps) = (c.pi, c.key, c.stamps) := by rfl) :
    Named c c' := ⟨fun _ _ h => n ▸ h, i, p⟩
theorem Named.of_set {c c' : Coordinator} {i : ℕ} (n : c'.named.val = c.named.val.set i true) (d : c'.ids = c.ids)
    (p : (c'.pi, c'.key, c'.stamps) = (c.pi, c.key, c.stamps)) : Named c c' := ⟨fun j hj h => by
  have l : j < c.named.val.length := by simpa using hj
  rw [n, getElem!_pos _ j (by simpa using hj), List.getElem_set]
  split
  · rfl
  · rwa [getElem!_pos _ j l] at h, d, p⟩
theorem Named.trans {a b c : Coordinator} (h : Named a b) (g : Named b c) : Named a c :=
  ⟨fun j hj x => g.1 j hj (h.1 j hj x), g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩
def Once (S : keygen.seeds.Certificate → Prop) (c c' : Coordinator) : Prop :=
  ((Within S c → Within S c') ∧ Named c c') ∧ (Kept c → Kept c') ∧
    ∀ x ∈ c'.chosen.certificate, x ∈ c.chosen.certificate ∨ S x ∨ ¬ Kept c ∧ Kept c'
theorem Once.refl (S c) : Once S c c := ⟨⟨id, .of_eq rfl⟩, id, fun _ hx => .inl hx⟩
theorem Once.trans {S a b c} (h : Once S a b) (g : Once S b c) : Once S a c :=
  ⟨⟨fun x => g.1.1 (h.1.1 x), h.1.2.trans g.1.2⟩, fun k => g.2.1 (h.2.1 k), fun x hx =>
    (g.2.2 x hx).elim (fun y => (h.2.2 x y).imp_right (.imp_right fun z => ⟨z.1, g.2.1 z.2⟩))
      fun y => .inr (y.imp_right fun z => ⟨fun k => z.1 (h.2.1 k), z.2⟩)⟩
/-- A call that leaves the replies, the list, the certificate and the flag of Q commits alone. -/
theorem Once.of_named {S} {c c' : Coordinator} (r : c'.replies = c.replies) (x : c'.chosen.certificate = c.chosen.certificate)
    (b : c'.chosen.bound = c.chosen.bound) (l : c'.chosen.list = c.chosen.list) (n : Named c c') : Once S c c' :=
  ⟨⟨fun w y hy => w y (by simpa [ShownTo, r] using hy), n⟩, fun k => by simpa [Kept, x, b, l] using k, fun y hy => .inl (x ▸ hy)⟩
theorem Once.of_eq {S} {c c' : Coordinator} (r : c'.replies = c.replies) (x : c'.chosen.certificate = c.chosen.certificate)
    (b : c'.chosen.bound = c.chosen.bound) (l : c'.chosen.list = c.chosen.list) (n : c'.named = c.named)
    (i : c'.ids = c.ids := by rfl) (p : (c'.pi, c'.key, c'.stamps) = (c.pi, c.key, c.stamps) := by rfl) : Once S c c' :=
  .of_named r x b l (.of_eq n i p)
/-- The call leaves the notes of asked parties and the waiting replies alone. -/
def Quiet (c c' : Coordinator) : Prop := c'.asked = c.asked ∧ c'.replies = c.replies
theorem Quiet.trans {a b c : Coordinator} (h : Quiet a b) (g : Quiet b c) : Quiet a c := ⟨g.1.trans h.1, g.2.trans h.2⟩

end Refine.StatelessKeygen.Coord
